# 平面周期铺砌猜想的 Lean 4 形式化

本仓库对应 Heng Li 和 Zhiwei Zhang 的 *The periodic tiling conjecture in ℝ²*。两条主定理都可以从 [Paper.lean](../PlanarTiling/Paper.lean) 进入。全部 22 条编号结论与源文件的对应关系见[英文核对表](RESULTS.md)。

本次核对范围包括 22 条编号结论和正文指定的 420 矩形反例。附录 A 末尾 *Larger examples* 中任意奇数 $s$ 对应的 $420s$ 个矩形扩展没有单独形式化。不同证明路线的对应关系见核对表。

## 定理 1 的三个问题

**证明的是哪一个集合？** [CompactGeometry.lean](../PlanarTiling/CompactGeometry.lean) 中的 `CompactMasks.paperTile` 使用新稿参数 $k=11025$、$N=66150$、$D=22050$。它把最右端的一个竖直截面切开，再把最左端同高的两个矩形合并。[CompactRectangles.lean](../PlanarTiling/CompactRectangles.lean) 给出以 `Fin 420` 为指标的非退化矩形族，并证明其并集就是该集合。面积为 $1/105$。这里的 420 是给出的表示大小，没有断言最小性。

**至少有一种铺法吗？** [PaperWitness.lean](../PlanarTiling/PaperWitness.lean) 中的 `Paper.lemma21` 从同一个有限三元组集得到两张表。每个允许输出逐行有唯一分解，禁止输出没有分解，首位数字与行无关。这个条件保证选取一行时不会因为选出的列改变而破坏已确定的行。`Paper.pointwise420` 随后对平面上每一点证明存在唯一的覆盖中心，连半开矩形的边界也包括在内。`Paper.cover420` 得到论文所要求的几乎处处铺砌。

**换一种铺法，能不能变成双周期？** [CompactNoFull.lean](../PlanarTiling/CompactNoFull.lean) 的 `CompactMasks.no_full` 从任意 `Covers paperTile Λ` 出发，排除 `Full Λ`。它没有假定 $Λ$ 来自表格。先在双周期假设下证明有竖直周期，再证明每个竖直周期 $h$ 都满足 $Dh=14z$，其中 $z$ 为整数。通过两次分离角点，最后一列会强制出现一个竖直周期，满足 $Dh=k+1$ 或 $Dh=-k$。这两个数都不是 14 的倍数，产生矛盾。

这条路线直接排除了双周期铺法。命题 3.2 在 Lean 中由双周期前提的矛盾推出。原稿对两个极端侧边同时出现的处理没有被逐行翻译。旧库的 `starTile` 是另一个拼块，仍保留在源代码中。正式定理 1 使用 `paperTile`。

[Paper420.lean](../PlanarTiling/Paper420.lean) 还证明了一个最小值结论。对这个拼块的所有可用有限格陪集并表示的铺法，格的公度类数最少是 2。构造给出上界。若只有一个公度类，所有格就有一个公共满秩子格，这与排除满秩周期的定理矛盾。

## 定理 2 的量词

给定任意有界、勒贝格可测且正面积的拼块，只要它有某种可数平移铺法，就能另选一组中心 $Γ$。同一组 $Γ$ 同时具有非零周期和论文的格陪集分解。不同格共有一个竖直周期和一个正水平步长，剪切量可以不同。各部分互不相交，同一个格内的代表元模格互异。

原平移集可以被更换。定理 1 排除的是两个线性无关的周期，定理 2 保证至少一个非零周期。二者相容。

第 7.1 引理的一般入口为 [`Paper.lemma71`](../PlanarTiling/GeneralPaper.lean)。覆盖函数 $G$ 允许大于 1，只需几乎处处周期。原来的二值目标版本也保留在项目中。

## 自己复验

安装 elan 和 Git 后，依次运行下列命令。首次构建需要下载依赖。

```sh
git clone https://github.com/zhiwei-sdu/lean.git
cd "lean/The periodic tiling conjecture in ℝ²"
lake exe cache get
lake build
lake env lean -DwarningAsError=true MainAudit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

第一份核验输出展示定理类型和公理依赖。第二份从不含本项目的基础环境开始，用 Lean 内核重新检查项目声明。还可以运行 `lake env lean -DwarningAsError=true Audit.lean` 按名称查看每条定理的公理依赖。

安装 Node.js 后可额外运行 `node scripts/check-partitions.cjs`，或加 `--alternate` 检查另一套允许的编号。Lean 的证明不读取这些枚举结果。

## 验证记录

[本地核验记录](VERIFICATION.md)列出 Lean 和 Mathlib 版本及内核重放结果。此次重放覆盖 545 个模块和 4,692 个定理声明，含自动生成项。[GitHub Actions](https://github.com/zhiwei-sdu/lean/actions) 展示远程构建的实际状态。
