import Lean
import Lean.Replay

/-!
Standalone kernel replay for the modules reachable from PlanarTiling.
Run in the project directory after building the library. The initial
environment contains only the external imports. Audit.lean is used
as a list of declaration names, never as an import.
-/
open Lean

def sameTheorem (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo p, .thmInfo q =>
    p.name == q.name && p.type == q.type && p.levelParams == q.levelParams && p.all == q.all
  | _, _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut pending := #[`PlanarTiling]
  let mut seen : Std.HashSet Name := {}
  let mut ext : Std.HashSet Name := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut theorems := 0
  let mut skipped := 0
  let mut repeated := 0
  while !pending.isEmpty do
    let md := pending.back!
    pending := pending.pop
    if seen.contains md then continue
    seen := seen.insert md
    let file ← findOLean md
    let (data, _) ← readModuleData file
    for dep in data.imports do
      if (`PlanarTiling).isPrefixOf dep.module then
        pending := pending.push dep.module
      else
        ext := ext.insert dep.module
    for ci in data.constants do
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected project postulate {ci.name}"
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throw <| IO.userError s!"Proof placeholder in {ci.name}"
      if let some old := decls[ci.name]? then
        unless sameTheorem ci old do
          throw <| IO.userError s!"Incompatible declarations of {ci.name}"
        repeated := repeated + 1
        continue
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw <| IO.userError s!"Skipped theorem {ci.name}"
        IO.println s!"Outside the safe kernel fragment = {ci.name}"
        skipped := skipped + 1
      if let .thmInfo _ := ci then theorems := theorems + 1
      decls := decls.insert ci.name ci
  IO.println s!"Project modules reachable from PlanarTiling = {seen.size}"
  IO.println s!"Distinct project constants = {decls.size}"
  IO.println s!"Theorem declarations including generated lemmas = {theorems}"
  IO.println s!"Runtime helpers excluded by replay = {skipped}"
  IO.println "Project postulates and proof placeholders = 0"
  let deps : Array Import := ext.toArray.map fun n => { module := n }
  let base ← importModules deps {} (trustLevel := 0)
  for m in base.header.moduleNames do
    if (`PlanarTiling).isPrefixOf m then
      throw <| IO.userError s!"Project dependency in base environment {m}"
  IO.println "Base environment contains no PlanarTiling imports."
  IO.println s!"Repeated copies of theorem statements = {repeated}"
  let mut fresh := decls
  for (n, ci) in decls do
    if let some old := base.find? n then
      unless sameTheorem ci old do
        throw <| IO.userError s!"Conflict with imports for {n}"
      fresh := fresh.erase n
  IO.println s!"Statements also present in the base environment = {decls.size - fresh.size}"
  IO.println s!"Replaying {fresh.size - skipped} declarations."
  (← IO.getStdout).flush
  let rest ← base.replay fresh
  for (n, ci) in fresh do
    unless ci.isUnsafe || ci.isPartial || rest.contains n do
      throw <| IO.userError s!"Missing declaration after replay {n}"
  let mut names : Std.HashSet Name := {}
  for line in (← IO.FS.readFile "Audit.lean").splitOn "\n" do
    let text := line.trim
    if !text.startsWith "#print axioms " then continue
    let name := (text.drop "#print axioms ".length).trim.toName
    if names.contains name then throw <| IO.userError s!"Duplicate audit entry {name}"
    names := names.insert name
    let some (.thmInfo _) := decls[name]?
      | throw <| IO.userError s!"Missing project theorem {name}"
    if base.contains name || !(rest.contains name) then
      throw <| IO.userError s!"Not replayed {name}"
  if names.isEmpty then throw <| IO.userError "Empty theorem list"
  IO.println s!"Public theorems found after kernel replay = {names.size}"
  -- One traversal, sharing the visited set between all theorem roots.
  -- This includes the private and generated theorems outside Audit.lean.
  let mut roots := #[]
  for (n, ci) in decls do
    if let .thmInfo _ := ci then roots := roots.push n
  let (_, closure) := ((roots.forM CollectAxioms.collect).run rest).run {}
  for ax in closure.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
      throw <| IO.userError s!"Unexpected axiom in theorem dependencies {ax}"
  IO.println s!"Transitive axiom dependencies for {roots.size} theorems = {closure.axioms}"
  IO.println "Kernel replay passed."
