# Replaying the computer-assisted part of Theorem B.1

Run `python transition/run.py` from the repository root with Python 3.10 or later. The runner stops if any program fails. All four checks use the standard library. Assertions must remain enabled. The program `audit.py` in the repository root only checks archived evidence.

## Dependency map

1. **Section B.4** uses `verify_lower.py` to enclose the coefficients and binomial derivatives. It covers 19 order intervals for the penalty, 9,902 rectangles for three trials and 3,648 for four trials. Together with the paper's polynomial inequality, averaging proves uniform uniqueness from order 3 through 285/64 for four draws on any finite alphabet.
2. **Sections B.5–B.7** use `verify_global.py`. It verifies the two Hessian bounds, the biased-region gradient bound, the endpoint sign and both subdivision trees. The lower tree starts at 4.45 and ends at 13.62064664. The window ends at 13.62064665. Rational geometry and outward interval evaluations certify each terminal region. Float estimates only propose integer weights. See the [Python decimal reference](https://docs.python.org/3/library/decimal.html) for the rounding rules of exp and ln.
3. **Section B.8** uses `check_witness.py` for the two signs and `check_bracket.py` for the gap and the first moment. Integer square roots enclose powers after all 625 ordered words have been grouped. The latter program uses monotonicity of the normalized summands at the two dyadic endpoints to bound the heavy-count residual over the full interval.
4. The manuscript proves how strict convexity, the gradient estimate and the exclusions turn those inequalities into a global bracket. The same moment bound proves that the two crossing orders are distinct. See Corollary B.2.

## Partition format

Each ASCII file stores a full binary tree in preorder. The unit of subdivision is a product of an ordered simplex with an order interval. A digit from 0 through 9 bisects the indexed simplex edge in lexicographic order on pairs of the five vertex indices. The first child replaces the first indexed vertex by the midpoint, the second child the other vertex. A denotes an order bisection, lower child first. L denotes a leaf in the uniform region, B one in the biased region and W a leaf requiring a weighted lower bound. Both streams must end immediately after their root tree.

| Tree | Nodes | Weighted leaves | Uniform leaves | Biased leaves |
| --- | ---: | ---: | ---: | ---: |
| lower | 76,319 | 36,112 | 2,048 | 0 |
| window | 2,509 | 1,228 | 4 | 23 |

The Lean kernel checks the two concrete tree structures and the geometry of all uniform and biased leaves. The root audit independently reconstructs the two preorder streams. The five-letter low-order result, the strict supporting tangents and the quadratic support bound also have independent Lean proofs. The main proof checks two concrete weighted leaves and proves a general transfer for all leaves. See [the proof guide](../lean/counts/Proof.md#23-five-letter-lower-interval). The archived output is in [checks.txt](checks.txt).

## Integer replay of the weighted leaves

Run `python transition/verify_prices.py` from the repository root. This optional replay uses the same partition files as the directed decimal verifier but separate acceptance arithmetic. Floating point proposes positive-total vectors of nonnegative integers. Neither a logarithm nor an exponential returned by a floating-point library enters the acceptance comparison. Different proposals can change the reported margin.

Let $R=2^{64}$ and $S=2^{112}$. For a positive rational argument write $x/y=2^k u$ with $1\le u<2$. Start from $\lfloor Su\rfloor$. At each step square, divide by $S$ rounding down, and halve rounding down if the result reaches $2S$. The extracted binary digits give a lower bound for $R\log_2(x/y)$. Negating the lower bound for the reciprocal gives an upper bound. The iteration preserves the lower-bound direction even if earlier rounding changes a digit.

For a denominator $d$ in the uniform mass formula, round $a$ down to $k/R$. Since $1/d\le1$, this increases the power. Start from $S$ and read the 64 fractional bits of $k/R$ from least significant to most significant. For bit $b$, replace $v$ by
$$
1+\lfloor\sqrt{\lfloor vS/d^b\rfloor}\rfloor .
$$
Finally divide by $d$ to the whole-number exponent and round up. The resulting bound on the uniform sum is passed through the upper logarithm enclosure. All remaining products and comparisons are integer operations.

For integer weights $w_z$ summing to $W$, each comparison clears $W$, the order denominator and the binary scale. The lower bound for $W\log W-\sum_z w_z\log w_z$ is added to the order times a lower bound for the weighted log masses. The latter uses $\log(M_q(z)/m)=\log(625/\prod_i z_i!)+\sum_i z_i\log q_i$. The worst vertex suffices for both positive endpoint orders. The upper bound on $W\log(\mathcal Q_a(u)/m^a)$ is subtracted. The stored report gives the smallest certified margin in units of $2^{-64}$ after normalization by $W$ and the order denominator. This is a bound on the log ratio at the tested weighted cells. It is not a bound on the precision of the transition order.

PriceChecks.lean proves the logarithm digit bound under an explicit normalization identity, the power bound under an explicit dyadic rounding inequality, and the scaled weighted test for a finite sum. The comparison of logarithm bounds uses the positive common multiplier $R/\log 2$. The separate Lean file does not execute the Python loops or supply the numeric inputs at all leaves. In particular it does not close Replay.Weighted.

## Replaying selected integer comparisons in the kernel

HardCases.lean contains two concrete tests with the smallest normalized margins in the saved run. These are weighted leaf 34,425 in the lower interval and weighted leaf 783 in the window. Each index starts at one and counts only W leaves in preorder. For each cell the test computes the minimum of the two endpoint gaps after taking the worst of five vertex slopes. Natural subtraction truncates at zero. The strictly positive equality proved in each case rules out truncation in either endpoint gap. The tests use decide +kernel with the explicit weights, counts, vertices and denominators embedded in the arithmetic expressions.

Run the following commands in the repository root. The first reconstructs both test bodies from the partitions and compares with the saved source, using its arithmetic preamble. The second creates a new Lean file for a range of consecutive weighted leaves. Choose an unused output path. The last two commands check the saved and generated equalities.

    python -B transition/generate_cases.py
    python -B transition/generate_cases.py --range window 1 2 --output Pair.lean
    node /path/to/check.mjs transition/HardCases.lean --strict -D warningAsError=true
    node /path/to/check.mjs Pair.lean --strict -D warningAsError=true

A change to floating-point proposals may change the selected weights or sample. The kernel equality tests use the stored integers only. Selection of the minimum-margin leaves, their correspondence to the partition, and the translation of this arithmetic into the real Price predicate remain external. These tests prove no instance of Replay.Weighted by themselves.

## Packed witnesses for the main Lean proof

Run the following from the repository root to check all stored codes and to generate a new Lean file containing one extra test for the first weighted leaf of the window.

    python -B transition/price_codes.py
    python -B transition/price_codes.py --emit window 1 1 WindowFirst.lean
    node /path/to/check.mjs WindowFirst.lean --strict -D warningAsError=true

For a new proposal file at an unused path run `python -B transition/price_codes.py --create NewCodes.txt`. This optional step uses floating point to propose weights. The default verification reads stored integers and makes all acceptance decisions with integer operations. Different proposals may change a margin. The saved results are in [code_checks.txt](code_checks.txt).

Each code holds 70 unsigned 50-bit weights, written as 438 bytes in little-endian order. The records are concatenated in lower-tree and then window-tree weighted preorder, compressed with zlib and encoded in base64. Each tree starts its own rank sequence. The CLI takes a one-based inclusive range. The Lean declarations use zero-based ranks. The generated file contains the whole original count proof followed by explicit kernel tests on the requested range. Successful standalone tests must still be assembled to prove the universal statement.

The main proof directly verifies lower rank 34,425 and window rank 783 with the real tree and real price semantics. The other 37,338 weighted leaves are parameters of the final implication. See [Section 26](../lean/counts/Proof.md#26-from-integer-witnesses-to-real-weighted-prices) for the arithmetic and the difference from the earlier isolated test cases.

## Consecutive ranges

For a block of ranks use the following commands. Output paths must be unused.

    python -B transition/blocks.py both 1 32 Prefix.lean --compact
    node /path/to/check.mjs Prefix.lean --strict -D warningAsError=true

The included Prefix.lean was generated this way. Compact mode copies the computational declarations, concrete trees and Remaining proposition from the count source. It omits the real arithmetic and global proofs. The root audit reconstructs the file from the archived count proof and codebook. The result reducePrefix supplies the first 32 weights in each tree, leaving 36,079 lower and 1,195 window ranks after also excluding the two interior ranks covered by the main file. The two files have been checked separately. To put this reduction and the real theorem into one Lean environment, run the generator without --compact, then check its output.

The endpoints supplied to blocks.py are inclusive and start at one. The predicate Covers uses zero-based half-open ranges. The generator makes blocks of at most eight leaves, proves each by kernel evaluation and joins adjacent blocks. A successful partial range proves nothing about leaves beyond that range. The remaining 37,274 comparisons of whole leaves are currently external. Each involves ten vertex and order combinations.
