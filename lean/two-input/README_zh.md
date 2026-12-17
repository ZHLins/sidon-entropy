# Sidon 集和的最大熵

这里的四份 Lean 文件处理两人独立抽样的情形。允许两人采用不同的分布，也允许抽到相同符号。Sidon 条件使每个和唯一对应一个无序对。

## 从哪个定理读起

| 文件 | 入口 | 结论 |
| --- | --- | --- |
| Shannon.lean | Sidon.gu58_real | 原猜想的上界、均匀时的数值、取等必要条件。自然对数单位，除以 ln 2 得比特。 |
| RenyiSidon.lean | Sidon.renyi_sidon | n≥3，任意有限实数阶 α>0 且 α≠1，实际输出 Rényi 熵在双均匀处唯一最大。 |
| BinaryAll.lean | Binary.binaryClassification | 二元的三项输出概率。唯一非平凡阈值 β∈(3,4)，包括临界点在内的低阶唯一双均匀，超过阈值后恰有两组最优解。α=1 单独见 Shannon.lean。 |
| BinaryAll.lean | Binary.biasStrict | 对大于 1 的非平凡驻点，最优较大原子随阶数严格增加。 |
| Endpoints.lean | Sidon.minEntropy_sidon、Sidon.sharp | n≥3，某个输出概率至少为 2/n²，全部不超过它当且仅当双方均匀。 |
| Endpoints.lean | Sidon.minEntropy_binary | 三个二元输出概率全都不超过 4/9，当且仅当两人同取 1/3 或同取 2/3，此时最大原子等于 4/9。 |
| Endpoints.lean | Sidon.fullSupport | 零阶用支持大小表示。所有可能的和均有正概率，当且仅当双方都满支撑。 |

IsSidon 要求两对输入之和相同恰好对应无序对相同，含对角。独立性通过联合概率 pᵢqⱼ 表示。Shannon 使用无重复列表，u 是正的常数且总和为 1。其余一般字母表定理使用有限类型。二元定理直接以 p、q 和三个概率写出，符号重命名及驻点的双曲函数换元在英文说明中交代。无穷阶采用最大原子这一等价目标。零阶和无穷阶没有为扩展实数另定义统一的熵函数。

## 复核

在本目录运行以下命令。第一条核对源文件、哈希、公理依赖报告及 11 个多项式恒等式。第二条通过外部 Lean 与 Mathlib 检查器重跑全部证明。

    python verify.py --files-only
    python verify.py --checker /path/to/check.mjs

各文件应单独检查。部分证明采用了与正文不同的论证，详见 [Proof notes](Proof_notes.md)。多输入结果的证明见[计数向量目录](../counts/README_zh.md)。
