# 独立输入的计数熵与等号条件

本目录证明了局部取整不等式、等号的充要条件和全部全局最大者的刻画。可直接读 SidonEntropy.lean 的 Direct 命名空间中的四条定理。

## 结论

在任意有限非空字母表上，让 d ≥ 2 个人各自独立抽取一个符号。每人有自己的概率向量，允许零概率。观察者只看各符号出现的次数。设 P 为这个计数向量的概率分布，μ 为所有人的概率向量之和。对每一项 μᵢ 向上取整得 ℓᵢ，记 s = ∑ℓᵢ，qᵢ = ℓᵢ/s。

只检查每项计数都落在 μᵢ 向下取整和向上取整之间、且总数等于 d 的结果。即使把范围缩到这么小，其中最大的概率仍不低于所有人都用 q 时的全局最大概率。后者为

$$
C=\frac{d!}{s^d}\prod_i\frac{\ell_i^{\ell_i}}{\ell_i!},\qquad 0^0=1.
$$

两者相等当且仅当每个人一开始都用 q。因为无穷阶熵等于最大概率取负的以 2 为底的对数，只要有一人偏离这个 q，全体改用 q 就严格提升无穷阶熵。这里 q 由当前输入决定，不保证它已是全局最佳共同分布。

例如两人各自在两个符号上使用 (0.8,0.2) 和 (0.2,0.8)。期望计数为 (1,1)，局部只需检查各出现一次的概率 0.68。取整得到的共同分布为 (0.5,0.5)，最大概率降为 0.5。此时若再改用共同分布 (2/3,1/3)，最大概率还能降到 4/9。

## 定理入口

| Lean 名称 | 内容 |
| --- | --- |
| Direct.roundedMaximum | 局部取整比较、共同分布的精确峰值和等号双向刻画 |
| Direct.strictRounding | 至少一人偏离 q 时，改用 q 严格提升无穷阶熵 |
| Direct.noHeterogeneousTie | 两人的分布只要不同，就存在严格更好的共同分布 |
| Direct.allMaximizers | 在所有独立输入中达到最小峰值，当且仅当所有人采用同一个最优共同分布 |
| Direct.globalFormula、Direct.balancedBest、Direct.uniqueDenominator | 最佳共同分布的整数优化、分子平衡及在相应条件下的整数总量唯一性 |


## 有限阶与相变

- Direct.finiteSameMeanWithZeros 先固定阶数和期望计数，再选一个对这一整类输入都有效的共同分布。原输入允许有零概率符号。
- Direct.finiteAttained、Direct.finiteBestFull 和 Direct.allFiniteMaximizers 给出有限阶大于一时的取到性、全支撑以及用共同分布刻画全部最优解的充要条件。Direct.quantitativeInterior 还验证了命题 3 的全部定量不等式，包括二项式计数和比特单位换算。
- Direct.collisionBits 在任意有限非空字母表和正整数人数下，直接给出二阶 Rényi 熵的最大值比较和等号充要条件。Direct.collisionConvex 用平方和给出离散凸性。
- Direct.thirdBits 验证第 3 阶的全局上界与等号充要条件。Direct.tiltedCenter 验证所有有限阶大于一的驻点条件，Cube.binomialSign 和 Cube.strictPair 给出第 3 阶排除非均匀解的严格不等式。
- Direct.uniformNeighborhood 给出定理 8 的完整结论。固定正整数人数和中心阶数 2 或 3 后，先取正半径，再对区间内的阶数、非空有限字母表和独立输入取全称量词。等号当且仅当每个输入都均匀。证明允许半径随人数和中心阶数变化，未给出具体数值。
- Window.binomialWindow 处理二项式不等式的两个端点，Window.commonWindow 对所有可能落在一对符号上的正样本数取有限交。Window.pairSign 排除不相等的符号概率，Direct.windowBits 把结论写成以比特为单位的熵不等式。
- Direct.bestOrbit 给出无穷阶所有最优共同分布之间的符号置换。Direct.logPeakGap 对所有大于一的实数阶给出对数峰值误差上界。Direct.orbitLocalization 允许先给定任意正距离，再给出对全部高阶最优共同分布同时有效的阶数阈值。
- High.rising 和 High.cone 从无穷阶最优解孤立这一事实推出方向下界。High.localRegime 联合使用驻点方程和幂和比较，证明充分大阶数时每个小球内至多有一个最优解。High.eventualOrbit 给出定理 9 的唯一性、概率分组和最大坐标误差不超过 L/α 的结论。
- Expansion.expansion 证明定理 9 的两条渐近展开。向量 y 在坐标和为零的空间中唯一最小化 phi，且满足 grad = 0。theta 是减去坐标均值的对数概率，first 的第 i 项为 pᵢ 乘以 yᵢ 与 y 的 p 加权均值之差。一个与阶数、坐标无关的正常数同时控制两条展开的二阶余项。
- Example45.optimum 验证四人五符号时无穷阶的最优共同分布可取 (2,1,1,1,1)/6，最大计数概率为 1/27。Example45.heavyExpansion 从四个重计数为 1 的众数和六个重计数为 2 的众数推出重符号概率的首项系数为 −2 ln(3)/9。
- FourFive.firstLossBoundary 和 FourFive.uniformThroughFirstLoss 给出临界点的边界性质。FourFive.pairSlopePositive 和 FourFive.isolatedFair 通过对两个符号的驻点条件分组，排除均匀分布附近的非均匀全局最优解。FourFive.discontinuousLoss 证明临界点有相距正距离的并列最优解，允许所有独立输入参加比较。FourFive.atLeastSix 用五次循环移位（含恒等置换）构造五个不同的偏置解，连同均匀解，得到至少六组最优输入。全部偏置解的分类需要下文列出的额外前提。
- FourFive.witnessCrossing 验证固定有理分布与均匀分布的交点。FourFive.globalUpper 给出全局临界阶数的上界。
- FourFive.gapIntegers 和 FourFive.gradientIntegers 核验端点的整数不等式。FourFive.witnessLogGap 和 FourFive.residualBounds 把这些界落实到实数幂和与重符号的加权计数。FourFive.neverOptimal 和 FourFive.strictlyEarlier 排除有理见证分布在区间内最优的可能，并证明真正的临界阶数严格小于见证交点。
- FourFive.gradientBound 核验对称梯度公式右边的标量上界。FourFive.excludeAtLeft 仍要求提供梯度几何关系和二次支撑不等式，FourFive.crossingSeparation 仍有前提。
- Cell.localized 要求提供符合条件的证书树。Transition.locate 先对任意最优分布排序，再调用该规则。

## 定理 B.1 的核验范围

- 无条件通过的 Transition.cutoff 用四符号精确峰值下界 2/27 排除了任一坐标不超过 1/32 的全局最优共同分布，适用于所有阶数至少为 4 的情形。Transition.broadGradient 通过另一对向外舍入的二进制端点，证明整个窗口内有理见证的重符号梯度分量绝对值至多为 1/50000。
- LowFive.uniqueLists 处理四人五符号的 [3,4.45]。选概率最小的符号与其他符号作比较，利用剩余三个概率的下界补足可能为负的二次项。LowFive.firstLossLower 无条件给出首次失优阶数严格大于 4.45。论文任意有限字母表、上界 285/64 的加强版仍使用原区间证书。
- Replay.Lower.shape 和 Replay.Window.shape 直接计算两棵树的规模与各类叶子数量。Replay.lowerFits 和 Replay.windowFits 核验全部邻域叶子。Replay.assemble 把整数几何运算接回实数单纯形。根目录 audit.py 会从 Lean 定义反向展开共享子树，逐符号比对原始分区文件。
- Support45.quadratic 在偏置对称线上直接证明以有理见证为基点的二次支撑。证明利用重符号计数只能取整数，推得方差下界。Collar.uniform 和 Collar.biased 利用两个倾斜计数分布的对数比和有限二次型，分别证明两邻域的严格切线不等式。上述结果均已无条件通过。
- Replay.fromPrices 仅要求 Replay.Weighted。该命题要求在下区间的 36,112 个加权叶子和临界窗口的 1,228 个加权叶子分别给出一组合法权重，并证明每个叶子的五个顶点、两个阶数端点的严格不等式。Python 区间程序已检查这些不等式。Lean 尚未构造这个命题的证明。
- 给定这一前提，所得结论包括严格全局区间、临界点恰好六组最优输入、两侧分类及计数形式的相等与驻点方程在窗口内的唯一性。证明涵盖所有独立输入。依赖报告只检查基础公理，显式命题参数仍须单独证明。定理 B.1 中所有大于一的有限阶的严格局部极值及论文分组方程与计数式的逐项翻译也不在这一组声明的核验范围内。

- Replay.fromIntegers 将上述核心结论归结到 PriceBounds.Remaining。该命题只涉及自然数和布尔判据。PriceBounds.paidPrice 将五个顶点、两个阶数端点的整数比较转为同一组归一化权重给出的实数不等式。PriceBounds.bills_sound 按树递归证明编号、空间二分及阶数二分的对应关系。每个叶子的整数比较都从根节点重建，不接受外部提供的顶点或阶数端点。
- 内核已直接验证下区间第 34,425 个和临界窗口第 783 个加权叶子。Lean 从 0 开始编号，对应 34424 和 782。剩余 36,111 加 1,227，共 37,338 个加权叶子。所有权重编码已保存在 transition/price_codes.txt。运行 python -B transition/price_codes.py 可从仓库根目录在 Python 中核验全部编码。该程序不启动 Lean。

- 独立分块文件 transition/Prefix.lean 再核验了两棵树各自前 32 个加权叶子。与主证明内的两个样本合计覆盖 66 个，仍有 37,274 个需内核重放。
- 正文定理 10 的比例极限已有[独立 Lean 证明](../growth/README.md)，不依赖附录 B 的树或加权叶子。

## 核查

在本目录用 PowerShell 运行以下命令，传入本机的 Lean WASM 检查器路径。需要 Node.js 和 Mathlib，运行时由读者另行配置。

    ./verify.ps1 -Checker /path/to/check.mjs

脚本先核对本目录五个文件的 SHA-256，再以严格模式运行单文件检查，并逐行比对保存的 176 条公理依赖报告。报告数是所选声明的数量。所用公理限于 propext、Classical.choice 和 Quot.sound，其中部分整数检查仅依赖 propext。

Proof.md 提供英文导读。形式化处理计数向量，不能由和还原计数时需要另行建模。
