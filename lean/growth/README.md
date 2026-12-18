# Theorem 10 and the loss under uniform sampling

[Proportional.lean](Proportional.lean) is a standalone proof. Its first 3,736 lines reproduce the beginning of [SidonEntropy.lean](../counts/SidonEntropy.lean) so the single-file checker can use the count distribution and the equality theorem directly. The new arguments start at `namespace Growth`. The proof uses no output from the finite examples or the subdivision trees in Appendix B.

## Reading the proof

The list of probability vectors may contain different laws. The output records symbol counts. Minimizing the largest output probability maximizes min-entropy. The proof uses `Direct.allMaximizers` to identify all optimal lists at infinity. It then studies the denominator of the balanced integer representation from `Direct.balancedBest`.

| Declarations in Growth | Interpretation |
| --- | --- |
| `flatBand`, `slopedBand`, `strictMin` | The slopes of the linear interpolant B locate the unique minimum of F. The plateau index in Lean is one less than the integer height. |
| `toGrid`, `adjacent`, `integerRule` | The exact log score reduces the discrete problem to the grid. Every optimal common law has a balanced representation with one of the two adjacent totals. Uniqueness uses `Direct.uniqueDenominator`. |
| `uniformTuples`, `biasedTuples` | The uniform list is uniquely optimal on closed plateaus. Inside a rising segment the two consecutive integer weights both occur eventually, and the proportion at the higher level converges to the fractional part of the center. These are statements at infinity. |
| `factorialLimit`, `gridLimit` | Supporting lines of B and its Lipschitz bound give the needed limit of log(b(h))/h without the full Stirling formula. |
| `perBounds`, `optimalLimit`, `uniformLimit` | The supremum per symbol ranges over all independent inputs. The two entropy bounds apply also to sequences mixing finite orders and infinity. At integer densities the uniform formula agrees from both sides. |
| `gainLimit`, `classification` | The limiting gap vanishes exactly on the closed plateaus and is positive exactly on the open rising segments. Rounding can still give a uniform optimum at a particular finite size on a rising segment. |
| `densityOne`, `decimal` | At limiting density one the loss is (ln 2 − 1 − ln(ln 2))/ln 2 bits per symbol, strictly between 0.086071332 and 0.086071333. The numerical bounds follow from the tangent inequality for exp and 40 successive squarings with downward integer rounding. |
| `fixedLoss` | For fixed order a > 1 with positive gap and a > rate/gap, every strict lower approximation to rate − a/(a−1) times the uniform limiting min-entropy rate is an eventual lower bound on the loss per symbol. The exact limiting optimum at a fixed finite order remains open in general. |

Here `none` means infinity and `some a` denotes a finite order. The condition `High` requires every finite order in the tail to exceed any prescribed bound eventually. The sequences H and N have positive integer terms, N tends to infinity, and H/N tends to a positive real number. One can discard a finite initial segment to arrange positivity.

## Replaying the file

Use Node and a Lean 4.36 WASM checker with Mathlib. From the repository root in PowerShell run

```powershell
./lean/growth/verify.ps1 -Checker /path/to/check.mjs
```

The script compares the strict run with [the saved report](Proportional.log). Of 74 selected reports, 47 reproduce the shared prefix and 27 belong to Growth. These counts include lemmas. The root audit checks the shared source, file hashes and archived reports without invoking Lean.
