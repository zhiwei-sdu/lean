# Offline mode: use a prebuilt Mathlib and its packages. Without these
# arguments, use the project toolchain and dependency managed by Lake.
[CmdletBinding()]
param([string] $LeanBin = "", [string] $MathlibRoot = "", [string] $MathlibCache = "",
      [string] $AuditLog = "")
$ErrorActionPreference = "Stop"
function Assert-PlanarTheoremDependencies {
    param([string[]] $Lines)
    $index = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::Ordinal)
    foreach ($line in $Lines) {
        if ($line -cmatch "^'([^ ]+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)$") {
            $key = $Matches[1]
            if (-not $index.Add($key)) {throw "Duplicate theorem $key"}
            if ($Matches[2]) {
                foreach ($ax in ($Matches[2] -split ', ')) {
                    if ($ax -cnotin @('propext','Quot.sound','Classical.choice')) {
                        throw "Unexpected dependency $ax in $key"
                    }
                }
            }
        }
    }
    $requested = @(Get-Content -LiteralPath (Join-Path $PSScriptRoot "Audit.lean") -Encoding utf8 |
        Where-Object { $_ -cmatch '^#print axioms ' } | ForEach-Object { $_.Substring(14) })
    foreach ($key in $requested) {
        if (-not $index.Contains($key)) {throw "Missing audit $key"}
    }
    if ($index.Count -eq 0 -or $index.Count -ne $requested.Count) {throw "Audit count mismatch"}
    Write-Output "Verified axiom dependencies for $($index.Count) named theorems."
}

if ($AuditLog) {
    Assert-PlanarTheoremDependencies -Lines (Get-Content -LiteralPath $AuditLog -Encoding utf8)
    return
}
$oldSearchPath = $env:LEAN_PATH
$oldPath = $env:PATH
Push-Location -LiteralPath $PSScriptRoot
try {
    if (-not $MathlibRoot) {
        lake build
        if ($LASTEXITCODE) {throw "Lake build failed"}
        lake env lean -DwarningAsError=true MainAudit.lean
        if ($LASTEXITCODE) {throw "Main theorem inspection failed"}
        lake env lean -DwarningAsError=true Audit.lean | Tee-Object -Variable auditLines
        if ($LASTEXITCODE) {throw "Audit failed"}
        Assert-PlanarTheoremDependencies -Lines $auditLines
        lake env lean -DwarningAsError=true --run Replay.lean
        if ($LASTEXITCODE) {throw "Kernel replay failed"}
        return
    }
    if (-not $LeanBin) {throw "Specify the Lean 4.24.0 bin directory with -LeanBin"}
    $lean = (Resolve-Path -LiteralPath (Join-Path $LeanBin "lean.exe")).Path
    $env:PATH = "$LeanBin;$env:PATH"
    $version = & $lean --version
    if ($LASTEXITCODE -or $version -notmatch "version 4\.24\.0,") {throw "Expected Lean 4.24.0"}
    Write-Output $version
    $rev = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
    $MathlibRoot = (Resolve-Path -LiteralPath $MathlibRoot).Path
    if (Test-Path -LiteralPath (Join-Path $MathlibRoot ".git")) {
        $head = git -C $MathlibRoot rev-parse HEAD
        if ($LASTEXITCODE -or $head -ne $rev) {throw "Mathlib revision mismatch"}
        Write-Output "Mathlib $head"
    }
    $build = Join-Path $PSScriptRoot (".build/" + [guid]::NewGuid().ToString("N"))
    New-Item -Path (Join-Path $build "PlanarTiling") -ItemType Directory -Force | Out-Null
    $libs = @($build, (Join-Path $MathlibRoot ".lake/build/lib/lean"))
    foreach($pkg in Get-ChildItem -LiteralPath (Join-Path $MathlibRoot ".lake/packages") -Directory) {
        $libs += Join-Path $pkg.FullName ".lake/build/lib/lean"
    }
    if (Test-Path -LiteralPath (Join-Path $MathlibRoot ".lake/packages/mathlib")) {
        $libs += Join-Path $MathlibRoot ".lake/packages/mathlib/.lake/build/lib/lean"
    }
    $env:LEAN_PATH = $libs -join ";"
    $stages = @(
        ,@("Separation","Plane","IntegerLevel")
        ,@("CornerAlgebra","Local","Dilate")
        ,@("Operator","Complexity","Stability")
        ,@("Frobenius","Fundamental","Patterns")
        ,@("Differences","Saturation","Indexed")
        ,@("Extreme","Rationalize","Masks")
        ,@("Relations","Rates","Obstruction")
        ,@("Substitute","Pointwise","Rank")
        ,@("Recombine","VerticalStrips","Geometry")
        ,@("Ownership","Mixed","Area")
        ,@("Localize","Balance","Rectangles")
        ,@("Signed","StarCorners","Floors")
        ,@("Convolution","Quotient","Reading")
        ,@("Products","TwoLattices","Vertical")
        ,@("Directional","Centers","Digits")
        ,@("Progressions","Coverage","Slots")
        ,@("Shortest","Rows","Tickets")
        ,@("Independent","Delone","Pairs")
        ,@("CompareLattices","ReadOne","ReadZero")
        ,@("ClearSteps","Columns","Matched")
        ,@("Occupied","Partial","Weights")
        ,@("Dichotomy","Example","Moments")
        ,@("Patches","Graph","Backward")
        ,@("Recurrence","Labels","Radical")
        ,@("CopiesOfFactors","Cut","PhaseCircle")
        ,@("MinimalFactors","SeparateConfig","RowOperator")
        ,@("PatchHull","PhaseHull","RowSeries")
        ,@("AnchorClasses","PhaseStabilizer","RowGap")
        ,@("Targets","PhaseShear","Mean")
        ,@("Gaps","MassTransfer","PhaseDensity")
        ,@("Seams","FlatLabels","PhaseSample")
        ,@("VerticalVector","RowReps","PhasePeriod")
        ,@("OrbitKernel","ShiftDeterminant","PhaseSplit")
        ,@("FiberSum","MeanShift","ShiftSystem")
        ,@("RowMasks","MeanZeros","SequenceDiff")
        ,@("RowBridge","FiniteTests","QuietSequence")
        ,@("RepeatedRows","SmallSteps","StripCount")
        ,@("DirectionMean","SmallSystem","BallDifference")
        ,@("RealProduct","DistinctRows","CrossWindow")
        ,@("MeanDecomposition","SmallProduct","BallProduct")
        ,@("IntegerLaw","Assembly","MatchStrips")
        ,@("AlignedProduct","ClosedProduct","LimitRay")
        ,@("Offsets","RateClasses","Board")
        ,@("LocalSeparation","IntegerModel","BoardRows")
        ,@("LocalRadical","SingleRate","Pattern")
        ,@("PlaneEquiv","DeleteParallel","ProjectedRows")
        ,@("ChangePresentation","SimpleRays","MeasurableLoss")
        ,@("PhasePartners","LabelLoss","TransverseCoordinates")
        ,@("Cell","Changes","SaturatedRow")
        ,@("ConstantBall","ParameterBox","Copies")
        ,@("Fold","QuietLattice","WindowGlue")
        ,@("FirstVertices","MixedOffsets","CountRect")
        ,@("PhaseElimination","MixedLoss","TypicalBase")
        ,@("LocalFilters","CountCols","Edges")
        ,@("CommonStep","FrequentValue","ParameterRange")
        ,@("LabelLimit","PureColor","Step")
        ,@("Filling","LineSeparation","CommonParameters")
        ,@("SliceLabels","Circle","ExtremeMean")
        ,@("RidgeSum","Accumulation","Arcs")
        ,@("StripIndex","FillingLimit","RayChart")
        ,@("TemplateCount","Repeat","FillingDirections")
        ,@("ChartSlices","Sharp","SinglePeriod")
        ,@("Sampling","NullCoordinates","LatticeReduction")
        ,@("RowSampling","DominantRay","ReturnHeight")
        ,@("StepMultiples","IsolatedJump","OneSlice")
        ,@("TransverseStep","TwoColors","SliceTotal")
        ,@("BoardPeriod","LocalDirection","TwoLabels")
        ,@("ExactBoard","TwoMove","CutPeriod")
        ,@("LatticeTarget","LocalPartition","IntervalGroups")
        ,@("StripPeriods","StraightWindows","OuterColumn")
        ,@("PeriodicRegion","CrossFlat","ActiveColors")
        ,@("VerticalWindow","LongLines","SiteLimit")
        ,@("StripLabels","GlobalRays","OuterPeriod")
        ,@("StripSections","Mobile","ExactAlignment")
        ,@("FoldHeight","Profile","Tracks")
        ,@("NoFLC","ShortEdges","StripCross")
        ,@("ActiveProfile","TrackWindow","StarGraph")
        ,@("StripFamily","ProjectMotion","TrackCovers")
        ,@("GraphPeriods","StripAssembly","MobileLine")
        ,@("TrackClasses","StableStrip","ProductClosure")
        ,@("ColorCoverage","BorelTile","LocalDifferences")
        ,@("ColorWindow","PencilRank","PrimeResidue")
        ,@("Displacement","PencilLayer","ReduceScalars")
        ,@("Attainable","PencilStep","RowWitness")
        ,@("AnchoredMotion","PencilClosure","DilatedRelations")
        ,@("LineTests","FlatQuotient","RowTransfer")
        ,@("Radial","FlatSpectrum","SequenceBound")
        ,@("SlidingColors","PencilRecords","TestSpaces")
        ,@("CrossEdge","RecordElimination","SequenceProduct")
        ,@("SplitDirections","SlopeControl","FiniteEncoding")
        ,@("ForceSplit","SlopePencil","TestShifts")
        ,@("VerticalLines","SlopeElimination","ControlTests")
        ,@("SplitColumns","ComplexSeparation","TestOrder")
        ,@("RotateSplit","AllOrders","TestError")
        ,@("Footprint","TruncatedExponential","CompactMasks")
        ,@("ColumnTags","PairEstimate","CancelJet")
        ,@("Coherent","CompactGeometry","DistributionIdentity")
        ,@("ProjectionGraph","RecoverSlot","DominantCoordinate")
        ,@("ColorBlocks","CompactArea","DualDirection")
        ,@("BlockTargets","ComparableSeparation","RescaleCoefficients")
        ,@("LongComponents","CompactBoxes","LinePairing")
        ,@("TwoComponents","ClusterScale","CompactRectangles")
        ,@("DenseComponents","JetTaylor","NearestPair")
        ,@("FirstLive","CompactColumns","PairTaylor")
        ,@("WindowSum","ScalePartition","CompactWindow")
        ,@("WindowUnique","FullTemplates","DistributionModel")
        ,@("RepeatWindow","ComplexWindow","CompactCounts")
        ,@("LinePeriods","ComplexUnique","ColumnTrace")
        ,@("ColumnSteps","WindowDimension","MovingPairing")
        ,@("ExtremeColumn","MinimalWindows","CompactOrbit")
        ,@("BoundarySlice","TwinWindows","ColumnWindow")
        ,@("ColumnResidues","CosetContainment","SeparatingTests")
        ,@("PackedLength","PowerMode","CompactEndpoints")
        ,@("ReflectSection","WrappedMode","BoundedSpectrum")
        ,@("ReflectionConflict","CommonRelation","ColumnJumps")
        ,@("IsolatedColumns","MovingOffsets","CompactAverage")
        ,@("ColumnLength","ModeRigidity","FlatSignals")
        ,@("CommonColumn","CompactCorners","TraceBalance")
        ,@("CountComponents","VerticalAtoms","HaarCancellation")
        ,@("ProjectionShift","SingleCluster","CoordinateRing")
        ,@("ComponentPeriod","CompactMoment","TableInterface")
        ,@("ComponentPartition","LiftTableVertical","TraceAbscissa")
        ,@("CopyColumn","SegmentPartition","CarrierLabels")
        ,@("LoneLayer","SmallTaylor","ClusterTaylor")
        ,@("ColumnMotion","DescentDegree","ProjectSubmodule")
        ,@("StableProjection","DifferentialAction","CompactVertical")
        ,@("StableComplexity","MinimalColumns","LiftTableHorizontal")
        ,@("GridAssembly","RecurrentColumns","TableCells")
        ,@("ProjectionTasks","UncutTiling","SegmentMeasure")
        ,@("ProjectedFamily","LabelMoments","DirectionalProduct")
        ,@("MarkedCovers","ArbitraryScales","TangentDerivation")
        ,@("LimitMarks","SeparatingCoordinates","MaximalKernel")
        ,@("MaximalMarks","PolynomialIdentity","CompactLabels")
        ,@("SeparateMarks","LiftTableCover","TableColumns")
        ,@("MovingTrace","TableDigits","TorusConvolution")
        ,@("TraceOperator","ContinuousLabels","JordanPieces")
        ,@("TraceColumn","ModelSeparation","RealDirections")
        ,@("MatchingTraces","FaithfulDomain","AdmissibleSymbols")
        ,@("LocalImages","CompactExtreme","FinitePartitions")
        ,@("TraceTest","TableZero","TableOne")
        ,@("MarkedComplexity","DirectionalTest","LiftTablePeriods")
        ,@("DirectionFactors","MarkedProduct","LiftSegments")
        ,@("SingleProduct","LabelFibres","ComplexConvolution")
        ,@("ProjectionPeriod","CoordinateModel","GeneratedDistributions")
        ,@("MassBound","CompactNoFull","FiniteRows")
        ,@("IntervalMass","TableLemma","LiftTablePresentation")
        ,@("LineDensity","CommonSublattice","LocalVertices")
        ,@("PeriodicMass","OneIrrationalCut","ExtendCarrier")
        ,@("MassSum","SignedCarriers","GeneralSeparation")
        ,@("MassColumns","GeneralFixedRegion","PaperWitness")
        ,@("PositiveRates","Averages","Orbit")
        ,@("BoundedRates","StarRates","PeriodicAE")
        ,@("SimpleLength","AffineVertices","CarrierSeparation")
        ,@("ClippedLength","TemplateConvolution","TwoDistributions")
        ,@("WindowMean","HomotheticSeparation","SeparationPolynomial")
        ,@("WeightedSections","MatchingBijection","TorsionClasses")
        ,@("RateEquation","PaperFixedRegion","GeneralPaper")
        ,@("LineDifferences")
        ,@("PeriodRelation")
        ,@("NormalizeSteps")
        ,@("SparseOrbit")
        ,@("FinalValues")
        ,@("TameLimits")
        ,@("PeriodicDecomposition")
        ,@("FiniteDensities")
        ,@("DetectionInterval")
        ,@("HorizontalImages")
        ,@("ColumnProduct")
        ,@("RateProduct")
        ,@("PositiveExpansion")
        ,@("EssentialPeriods")
        ,@("IrrationalConst")
        ,@("ConvolutionValues")
        ,@("SeparateRates")
        ,@("RationalWeights")
        ,@("RationalPeriods")
        ,@("PeriodicProjection")
        ,@("MainTheorems")
        ,@("UnitFrame")
        ,@("GroupedCosets")
        ,@("CoordinateForms")
        ,@("ProjectionFLC","ClassMinimum","Paper")
        ,@("GridSpectrum","LateralCount","PaperLayers","Paper420")
        ,@("RefineGrid","LateralSum","EssentialKernel")
        ,@("IndicatorComb","LateralGraph","PaperDecomposition")
        ,@("CosetContribution","ObliqueCover")
        ,@("CountComb","FootCongruence")
        ,@("ModeAverage","ProjectedSteps")
        ,@("SeparateCosets","MeasurableColumns")
        ,@("NullCosets","SystemClosure","VerticalSplitting")
        ,@("RepeatedStep","SystemMarks")
        ,@("AlongOrbit","SystemPeriod","RecoverGrid")
        ,@("OrbitMass","VagueTests")
        ,@("ZeroMeanNorm","VagueLimit")
        ,@("MeanDetection","VagueSystems")
        ,@("RecoverSupport","VagueMatching")
        ,@("UnitMass","DiagonalMatch")
        ,@("PositiveAtoms","VagueDisplacement")
        ,@("AtomicIntegral","VagueOrbit")
        ,@("PolarWeights","VagueCompact")
        ,@("LocalVariation","VagueMinimal","IntegralCosets")
        ,@("MeasureRecovery")
        ,@("Root")
        ,@("Audit")
    )
    # Some offline installations only cache a subset of Mathlib.
    # Resolve missing imports from the pinned sources. Keep all outputs local.
    $mathBase = Join-Path $MathlibRoot ".lake/build/lib/lean"
    if ($MathlibCache) {
        $mathBase = (Resolve-Path -LiteralPath $MathlibCache).Path
        $libs[1] = $mathBase
        $env:LEAN_PATH = $libs -join ";"
    }
    $visited = [System.Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $pending = [System.Collections.Generic.List[string]]::new()
    function Resolve-PlanarMathlibSource {
        param([string] $SourcePath)
        foreach ($line in [IO.File]::ReadLines($SourcePath)) {
            if ($line -notmatch '^\s*(?:public\s+)?import\s+(Mathlib\.[\p{L}0-9_.'']+)') {continue}
            $module = $Matches[1]
            if (!$visited.Add($module)) {continue}
            $relative = $module.Replace(".", "/")
            if (Test-Path -LiteralPath (Join-Path $mathBase "$relative.olean")) {continue}
            $source = Join-Path $MathlibRoot "$relative.lean"
            if (!(Test-Path -LiteralPath $source)) {throw "Missing dependency source $source"}
            Resolve-PlanarMathlibSource $source
            $pending.Add($relative)
        }
    }
    foreach ($stage in $stages) {
        foreach ($name in $stage) {
            $source = if ($name -eq "Root") {"PlanarTiling"} elseif ($name -eq "Audit") {"Audit"} else {"PlanarTiling/$name"}
            Resolve-PlanarMathlibSource (Join-Path $PSScriptRoot "$source.lean")
        }
    }
    if ($pending.Count) {
        $supp = Join-Path $build "Supp"
        Write-Output "Completing the Mathlib cache locally for $($pending.Count) missing modules."
        $baseFolder = Join-Path $mathBase "Mathlib"
        foreach ($f in Get-ChildItem -LiteralPath $baseFolder -File -Recurse -Filter "*.olean") {
            $dest = Join-Path $supp ($f.FullName.Substring($mathBase.Length+1))
            [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($dest))
            [IO.File]::Copy($f.FullName, $dest)
        }
        $libs[1] = $supp
        $env:LEAN_PATH = $libs -join ";"
        foreach ($relative in $pending) {
            $out = Join-Path $supp "$relative.olean"
            [void][IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($out))
            $src = Join-Path $MathlibRoot "$relative.lean"
            & $lean "-DautoImplicit=false" "-DmaxSynthPendingDepth=3" "-Dpp.unicode.fun=true" -R $MathlibRoot -o $out $src
            if ($LASTEXITCODE -or !(Test-Path -LiteralPath $out)) {throw "Cannot build Mathlib dependency $relative"}
            Write-Output "Dependency compiled $relative"
        }
    }
    foreach ($stage in $stages) {
        $runs = foreach ($m in $stage) {
            $mod = if ($m -eq "Root") {"PlanarTiling"} elseif ($m -eq "Audit") {"Audit"} else {"PlanarTiling/$m"}
            $out = Join-Path $build "$m.out"
            $err = Join-Path $build "$m.err"
            $olean = Join-Path $build "$mod.olean"
            $arguments = @("-DwarningAsError=true","-o",('"' + $olean + '"'),("$mod.lean"))
            $proc = Start-Process -FilePath $lean -ArgumentList $arguments -PassThru -WindowStyle Hidden -WorkingDirectory $PSScriptRoot -RedirectStandardOutput $out -RedirectStandardError $err
            [pscustomobject]@{Name=$mod; Process=$proc; Out=$out; Err=$err; Olean=$olean}
        }
        $fail = $false
        foreach($r in $runs) {
            $r.Process.WaitForExit()
            $log = [System.IO.File]::ReadAllText($r.Out) + [System.IO.File]::ReadAllText($r.Err)
            if ($log) {Write-Output $log}
            if ($r.Process.ExitCode -ne 0 -or !(Test-Path -LiteralPath $r.Olean)) {
                Write-Output "FAILED $($r.Name)"
                $fail = $true
            } else {
                if ($r.Name -eq "Audit") {Assert-PlanarTheoremDependencies -Lines ($log -split "\r?\n")}
                Write-Output "OK $($r.Name)"
            }
        }
        if ($fail) {throw "Lean rejected a module"}
    }
    & $lean "-DwarningAsError=true" --run Replay.lean
    if ($LASTEXITCODE) {throw "Kernel replay failed"}
} finally {
    $env:LEAN_PATH = $oldSearchPath
    $env:PATH = $oldPath
    Pop-Location
}
