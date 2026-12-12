# 整数距离图平方染色的分段结果与反例

**原候选式失效，最早可能失效的商为 3。** 除一类余数外，已经证明对所有参数成立的精确公式。剩余分支有新的上下界、精确反例、无限子族和有限判定程序，尚缺统一闭式。第 23 轮留下的 $m=3,4,5$ 共 63 项均已核验。

[英文定理表](README.md) · [证明导读](PROOF.md) · [逐项查新](PRIORITY.md) · [Lean 定理原文](verification/statements.txt)

## 原题与结果

对任意整数 $2\le m<a$，在整条整数轴上，将绝对差为 $1,\ldots,m,a$ 的两点连边。要求原图中一步或两步可达的不同顶点异色。以 $\chi$ 记最少颜色数。原题出自 [Benmedjdoub、Sopena 和 Bouchemakh 论文第 6 节第二个图族](https://arxiv.org/pdf/1602.09111#page=12)。HAL 镜像标注 2016 年 2 月 28 日提交，arXiv 记录为 2016 年 2 月 29 日。首次对公众可见的具体时刻未确认。

记 $L=2m+1$，$K=L+2$，$n=a+m+1=qK+r$，$0\le r<K$。下表定义 $F$，令 $U=\lceil F\rceil$。

| 余数 | $F$ | 已证结论 |
|---|---|---|
| $0$ 或 $K-1$ | $K$ | $\chi=K$，原论文已有 |
| $1\le r\le K-5$ | $n/q$ | $\chi=U$ |
| $r=K-4$ | $n/q$ | $\chi\le U$，可能严格偏大 |
| $r=K-3$ | $(2n-L)/(2q)$ | $\chi=U$ |
| $r=K-2$ | $(3n-2L-1)/(3q)$ | $\chi=U$ |

在 $r\ne K-4$ 的全部情形，对每个顶点分配 $b$ 个互异标签、平方图相邻顶点的标签集不相交，调色板大小 $k$ 可行当且仅当 $bF\le k$。证明见 [Formula.lean](Solution/Formula.lean)。下界允许所有非周期着色。

即使 $r=K-4$，只要 $m\le5$、$q\le2$、$q\ge L-2$ 或 $4q(U-1)<4n-L$ 中任一成立，也有 $\chi=U$。当 $n>(L-2)K-4$，第一行恰用 $K$ 色，其余恰用 $K+1$ 色。等号处 $m=3,4,5$ 依次对应 $a=37,68,107$，恰需 11、13、15 色。[Tail.lean](Solution/Tail.lean) 和 [Results.lean](Solution/Results.lean) 给出这些定理。

## 反例有多大

| 参数 $(m,a)$ | 商 | 候选值 | 精确值 |
|---|---:|---:|---:|
| $(24,175)$ | 3 | 67 | 66 |
| $(15,145)$ | 4 | 41 | 40 |
| $(70s+15,630s+145)$，$s$ 是任意非负整数 | 4 | $175s+41$ | $172s+40$ |

第二行是第三行的起点。最小性指商 $q$，未断言这里的 $m$ 或 $a$ 最小。更一般地，对每个固定的 $q\ge3$ 和任意自然数 $b$，均有该商下的合法参数使 $\chi+b<U$。见 [First.lean](Solution/First.lean)、[Results.lean](Solution/Results.lean) 和 [Cover.lean](Solution/Cover.lean)。

**修正余数分支。** 当 $r=L-2,\ q\ge2$，令 $A=2n-L$，$B=3n-2L-1$，$P=(3q-1)A-B-1$，$N=(3q-2)(2q-1)$。本轮证明

$$
\left\lceil\frac{4n-L}{4q}\right\rceil\le\chi\le
\min\left(U,2\left\lceil\frac{P}{2N}\right\rceil+2\right).
$$

用 $Ai+Bj\bmod P$ 的矩形点集，取 $0\le i<3q-2$、$0\le j<2q-1$。它在每段长度 $P$ 的区间内有 $N$ 个独立点。平移此矩形可用 $P$ 个标签完成 $N$ 重着色。其比值严格小于 $n/q$ 当且仅当 $(q-2)(L-4)>4$。见 [General.lean](Solution/General.lean)、[Comparison.lean](Solution/Comparison.lean) 和 [Border.lean](Solution/Border.lean)。

**临界点的障碍。** 在 $n=(L-2)K-4$，从 $m=6$ 起，这个矩形的密度严格超过 $1/(K+1)$。例如 $(6,154)$ 有周期 8504 的独立集，每周期恰有 532 点。试图证明所有独立集密度至多 $1/16$ 会遇到这个反例。把整条整数轴划分为 16 个独立集仍是另一项要求，临界点的一般普通色数尚未解决。

## 63 个缺口与形式化范围

[Table.lean](Solution/Table.lean) 明列 63 组三元组，证明 $m=3,4,5$ 的遗漏数分别为 10、20、33，参数对互异，且清单与旧分支遗漏完全对应。独立运行的 [CompareOld.lean](verification/CompareOld.lean) 对照了旧程序本身。[Results.lean](Solution/Results.lean) 中的 `all_gaps` 无条件证明表内每项，`small` 覆盖这几种 $m$ 的所有 $a>m$，包括旧稿特别标出的 $\chi(3,28)=11$。

证明先取有限区间内每种颜色的出现点，加上足够空白再周期延拓。若调色板过小，必能找到从零开始、每个前缀跨度均不超过对应限值的独立点列。证书沿禁距的两侧分支，逐条累加间距不等式，直到与前缀上界矛盾。[Checker.lean](Solution/Checker.lean) 验证常数路径，[Line.lean](Solution/Line.lean) 同时验证常数项和一次项，故一棵证明树可覆盖无穷多个参数。脚本只生成数据。

[主定理](Solution.lean) `answer_exact` 为所有合法输入给出精确算法。无法直接定值的分支使用 [Finite.lean](Solution/Finite.lean) 中的有限搜索。以 $H$ 记所有合法长度 $2a$ 的 $k$ 色字的数量，则检查长度 $2a+H$ 是否有合法字就足够。该搜索可能极其昂贵。一般有限可判定性早有文献，这里没有把它当作全题闭式解。

## 复核和贡献边界

使用 Lean 4.36.0 和随附的 Std、Lake，没有外部 Lean 依赖。在仓库根目录运行 `python verify.py`。若还要重建证书和记录，加上 `--regenerate --record`，另需 Node.js。通过记录包括 [构建](verification/build.txt)、[生成结果比对](verification/generation.txt)、[声明和公理](verification/statements.txt)、[全库审计](verification/axioms.txt) 与 [全新内核重放](verification/replay.txt)。

本次审计覆盖 59 个模块和 12,364 个声明，其中有 12,238 个定理声明，包含自动生成的辅助证明。逐项列出了 137 条公开定理的类型与公理依赖。仅出现 `propext`、`Classical.choice`、`Quot.sound`。审计另列出编译器生成的 8 个递归执行辅助项，证书归约全部由 Lean 内核检查。

第 19 轮处理第 6 节另一图族。第 23 轮已经有初段、较晚稳定区间、$m=2$ 分类和多重着色窗口结果。双区间定理结合旧上界可以直接覆盖本表中的至少四项。另一个余数分支的上界有更强禁距集上的构造先例。详见 [PRIORITY.md](PRIORITY.md)。本工作未经同行评审，不主张数学结论、方法或形式化的全球首创。
