# Sidon 集和的最大熵 · Lean 4.36 复核包

## 结论和分量

Gu 文中的猜想 5.8 允许两个独立输入各自选择分布。对 n 个符号，允许重复的 Sidon 条件确保输出只丢掉先后次序。Shannon 熵的最大值为 2 log₂ n − 1 + 1/n 比特，只有双方都均匀时达到。Shannon.lean 已用 Mathlib 的实数和自然对数完成证明，两个对数性质都从库中取得。旧版保留的抽象对数假设在最终定理中已消去。

对这道猜想，我的定位是信息论与加法组合交叉处的一个具体极值问题。单看一阶，短证明已有独立价值。论文更有分量之处在于完整区分二元和至少三元的最优分布，并在允许两个分布不同的条件下给出所有等号情形。二元临界方程本身已有文献先例。正式评价仍取决于同等结果的排查、可读性和同行审阅。Lean 的作用是核实陈述与证明的逻辑关系，不能决定研究优先权或期刊录用。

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

## 怎样复跑

解压后在有 Python 3.10 以上、Node 和指定离线检查器的环境中运行以下命令。无需联网或 GPU。

```powershell
python verify.py --files-only
python verify.py --only Shannon
python verify.py
```

第一条核对 SHA-256、源文件、已有公理报告，并重新生成高阶证明的 11 个精确多项式展开。它不会启动 Lean。第二条额外检查原猜想。第三条按顺序完整检查四份证明。若检查器放在其他位置，用 --checker 指定 check.mjs 的路径。单文件命令如下。

```powershell
node "$HOME/Documents/Codex/wasm-lean-mathlib/check.mjs" --strict RenyiSidon.lean -D warningAsError=true
```

四份文件独立运行，部分定义同名，不能直接拼接。检查使用 4.36 严格模式，将警告提升为错误。每份 .log 为相应源文件的公理报告。所有列出的结论只依赖 propext、Classical.choice 和 Quot.sound。SHA-256 用于检测包内文件变化，不是数字签名。Runtime.txt 说明本次所用外部环境，压缩包不含运行时和 Mathlib 库。

## 适用范围

本包是 11 页修订稿的配套证明，保留了早期版本。主要结论采用了独立推导，例如对 n≥3 直接按行估计，再用整数多项式覆盖连续高阶。英文 Proof_notes.md 给出这条路径。原稿中三元曲率的各个中间步骤并未逐句翻译。

尚无对应 Lean 声明的内容包括一阶定量稳定性完整公式、二元偏置两端的极限、β 的小数精度、单符号情形的单列定理、第五节多输入 Gamma 矩比较和反例。该包不声称整篇论文均已形式化。代码与说明由 OpenAI 的 Codex 助手编写和运行，须由作者核对数学陈述与论文的对应关系。本地检查不等同于独立同行评议。

## 投稿前的文字校准

[Gu 第 5.8 和 5.9 条](https://arxiv.org/pdf/1809.07364#page=24) 分别给出原猜想和同分布的部分结果。[Gu 第 5.10 条](https://arxiv.org/pdf/1809.07364#page=25) 已用二元字母表说明超过 β 后均匀分布会失去最优性。[Hillion 与 Johnson 引理 4.3](https://arxiv.org/pdf/1503.01570#page=7) 也出现同一临界方程。[Wang 的预印本](https://arxiv.org/abs/2609.27433) 讨论联合凹性。表述贡献时可突出三个问题。超过阈值后谁最优，等号是否还有别的情形，为什么多一个符号就足以消除这种偏置。
