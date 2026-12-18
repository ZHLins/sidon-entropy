# Rényi Entropy of Unordered Samples and Sums on Sidon Sets

**Helin Zhao** · Beijing Starixs Technology Co., Ltd.  
[zhaohelin@starixs.com](mailto:zhaohelin@starixs.com) · [ORCID iD 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722)

[Manuscript](paper/Sidon.pdf) · [LaTeX](paper/Sidon.tex) · [中文导读](Guide_zh.md) · [Lean](lean) · [Transition certificates](transition)

This is a research manuscript. It has not been peer reviewed.

## What the paper establishes

Independent senders each choose a symbol. The receiver sees the number of occurrences of each symbol. At any fixed positive Rényi order, including infinity, every maximizing tuple uses identical input laws. Which law is best depends on the order.

| Location | Result |
| --- | --- |
| Theorem 1 | For two draws the count observation is equivalent to the sum on a Sidon set. Uniformity is uniquely optimal at all positive orders on at least three symbols. On two symbols, two biased solutions emerge above an order near 3.65986. |
| Theorems 2–7 | Fixed-mean bounds, joint-decoding capacity, local criteria, optimality at infinity, common-law reduction above order one and binary majorization. |
| Proposition 3 and Theorem 8 | A quantitative lower bound on each optimal input probability. Uniformity is uniquely optimal at orders two and three, for all sample and alphabet sizes. The same holds on open intervals about both orders whose radii depend only on sample size and center. |
| Theorem 9 | For fixed sizes, all optimizers at sufficiently large finite orders are permutations of a single law with the same probability multiplicities as the min-entropy optimizer. |
| Theorem 10, Figure 1 and Corollary 5 | A two-candidate rounding rule for the optimal denominator. When sample and alphabet sizes grow proportionally and the order diverges, the entropy per symbol has an explicit limit. The cost of uniform sampling is positive exactly on the rising segments in Figure 1. At limiting density one it is about 0.08607 bits per symbol. A sufficient condition also gives linear loss at large fixed orders. |
| Appendix A | The binary bias, the three-symbol tangent inequality, binary majorization and the cubic binomial estimate. |
| Theorem B.1 and Corollary B.2 | For four draws on five symbols the first loss of global uniform optimality after order three occurs near 13.620646648612645640749969763. Six maximizing tuples coexist at the transition. Section B.8 gives the global bracket of width $2^{-96}$ and distinguishes the optimal biased law from a nearby rational competitor. |

The Shannon maximum in Gu's Conjecture 5.8 also appears in the classical union-channel literature. See Section 1.1 for attribution. For more than two draws, the results on counts apply to a sum when the sum determines the multiset.

## Reading the paper

For the general count problem, start with the common-law principle on page 1 and its proof in Corollary 4 on page 16. Theorem 5 on page 14 reduces the problem at infinity to one integer. Pages 19–20 keep both dimensions fixed and vary the order. Pages 21–23 let both dimensions grow and explain Figure 1.

The main text ends on page 23. Appendix A (pages 24–27) gives auxiliary proofs. Appendix B (pages 28–34) contains the four-draw example and the computer-assisted arguments. Appendix C on page 35 explains verification coverage.

## Reproducing the checks

Run the following at the repository root in a regular Python environment. These commands require only the standard library. The first audits saved files and reports. The second recomputes all four certificate checks in Appendix B. The third rechecks the weighted leaves using integer bounds. Do not disable assertions.

```sh
python audit.py
python transition/run.py
python transition/verify_prices.py
```

The paper uses both mathematical proofs and certificate computations. The [certificate guide](transition/README.md) explains the hypotheses of each check. In particular, a fixed comparison alone gives no global lower bound on the transition order.

### Lean

The nine standalone files use Lean and Mathlib with concrete imports. [Two-input notes](lean/two-input/Proof_notes.md) and [count-vector notes](lean/counts/Proof.md) explain their scope. For a fresh replay with an external Node-based Lean WASM checker, use PowerShell with the path to its check.mjs driver.

```powershell
python lean/two-input/verify.py --checker /path/to/check.mjs
./lean/counts/verify.ps1 -Checker /path/to/check.mjs
./lean/growth/verify.ps1 -Checker /path/to/check.mjs
node /path/to/check.mjs transition/PriceChecks.lean --strict -D warningAsError=true
node /path/to/check.mjs transition/HardCases.lean --strict -D warningAsError=true
node /path/to/check.mjs transition/Prefix.lean --strict -D warningAsError=true
```

The runtime is not included. Each source is independent. The 275 saved declaration reports are 12 for the two-input files, 176 for the count file, 3 for the integer bounds, 2 for sample calculations, 8 for the compact block proof and 74 for proportional growth. The last file repeats 47 reports from the count file and adds 27 from the Growth namespace. Some declarations are intermediate or conditional. Proposition 3 and Theorem 8, including the neighborhoods valid for every finite alphabet, have direct Lean proofs. See Direct.uniformNeighborhood for the quantifier order and the equality criterion.

For Theorem 9, Direct.logPeakGap gives an explicit upper bound on the log peak error. Direct.orbitLocalization proves that all high-order optima approach the orbit of any chosen min-entropy optimizer. High.eventualOrbit proves eventual uniqueness up to permutation, exact preservation of the probability level sets after alignment and an inverse-order error bound in the maximum norm. Expansion.expansion proves both first-order coefficients and bounds the two remainders by a common constant times the inverse square of the order. Example45.heavyExpansion verifies the coefficient $-2\log(3)/9$ for the heavy probability in the four-draw, five-symbol case. These statements give existence of an order threshold and an error constant. Neither is evaluated numerically.

For Theorem B.1, FourFive.discontinuousLoss proves that a distinct full-support law ties with uniformity at the first loss and that nearby nonuniform optimizers stay a positive distance from uniformity. FourFive.atLeastSix constructs five different biased laws by cyclic shifts, giving at least six optimal tuples including the uniform one. These statements allow all independent inputs. FourFive.witnessLogGap and FourFive.residualBounds verify the real-valued witness estimates. FourFive.strictlyEarlier proves that the true transition precedes the fixed witness crossing.

For the five-letter instance, LowFive.uniqueLists proves uniform uniqueness from 3 through 4.45, giving the strict global lower bound 4.45 on the first loss. Transition.cutoff proves the coordinate cutoff. Support45.quadratic and Collar.uniform and Collar.biased prove the support and both strict tangent inequalities. The two concrete Lean trees have 78,828 nodes. The kernel verifies their structure and all 2,075 neighborhood leaves. The audit reconstructs both preorder streams and compares them with the published partitions.

Replay.fromPrices gives the sharp bracket, the classification of all six maximizing tuples and the adjacent regimes subject to Replay.Weighted. This remaining hypothesis contains the inequalities at the 37,340 weighted leaves. Both the directed decimal and integer replays check them in Python. PriceChecks.lean proves the general rounding and weighted comparison lemmas. HardCases.lean checks integer equalities for the smallest-margin sample in each tree. In the main proof, Replay.fromIntegers reduces the real hypothesis to 37,338 remaining integer witnesses. PriceBounds.toWeighted incorporates two full tests anchored to actual tree ranks. Run `python -B transition/price_codes.py` for the external replay of all 37,340 stored codes. Prefix.lean checks 64 additional leaves in a separate compact file and proves a reduction to 37,274 remaining ranks. The standalone checks repeat three arithmetic reports and two tree shapes from the count file. See [the proof guide](lean/counts/Proof.md#23-five-letter-lower-interval) for the scope and arguments.

The [Lean proof of Theorem 10](lean/growth/README.md) covers the rounding rule, the two regimes, the limiting rates and the loss under uniform sampling, including a rigorous enclosure at density one. The extra fixed-order bound gives a sufficient condition for linear loss. Run `python -B numerics/check_growth.py` for a separate exact rational comparison across 5,040 finite dimension pairs and numerical illustrations of the proportional limit. See [the saved results](numerics/growth_checks.txt).

### Optional numerical diagnostics

Run the scripts under numerics separately. They sample finite cases. The first two below need only Python. The others use mpmath, NumPy and SciPy.

```sh
python numerics/verify_core.py
python numerics/verify_rounding.py
python numerics/verify_extensions.py
python numerics/verify_finite.py
```

For a PDF, compile Sidon.tex in paper with a full LaTeX installation. Run pdflatex twice or use Tectonic. The bibliography is in the source.

## Disclosure

OpenAI Codex (GPT-6) assisted with mathematical development, literature searches, writing, numerical tests, proof certificates and Lean formalization. Machine checks cover selected claims. No determination of priority or external review is implied.

A separate numerical check of the explicit coefficient enumerates all 625 words and solves for a stationary point on the symmetric branch. Run `python numerics/check_series.py` with the standard library and compare [the saved output](numerics/series_check.txt). This calculation is independent of the Lean proof and makes no claim of global optimality at the sampled orders.
