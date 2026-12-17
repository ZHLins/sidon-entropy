# Rényi Entropy of Unordered Samples and Sums on Sidon Sets

**Helin Zhao** · Beijing Starixs Technology Co., Ltd., Beijing, China  
[zhaohelin@starixs.com](mailto:zhaohelin@starixs.com) · [ORCID iD 0009-0009-9979-1722](https://orcid.org/0009-0009-9979-1722)

[Manuscript (PDF)](paper/Sidon.pdf) · [LaTeX source](paper/Sidon.tex) · [中文导读](Guide_zh.md) · [Lean proofs](lean) · [Numerical checks](numerics)

Research manuscript. The results have not been peer reviewed.

## Question and results

Each sender independently picks a symbol from a finite alphabet. The receiver sees how often each symbol occurred. Can different input laws give the receiver more entropy than any common law?

The manuscript shows that at each fixed positive Rényi order, including infinity, all maximizing tuples use identical input laws. The common law need not be uniform. For four draws on five symbols the smallest achievable peak probability is $1/27$, obtained when all four senders use the same permutation of $(2,1,1,1,1)/6$. Uniform inputs give $24/625$.

- **Two senders.** On a Sidon set the sum identifies the unordered pair. Theorem 1 classifies the optimal laws at every order. For a binary alphabet, two biased solutions emerge above the threshold near 3.65986.
- **Any number of senders.** Theorems 4 and 5 give a localized rounding inequality, its equality cases, and an integer optimization for min-entropy. Theorem 6 compares count laws at a fixed finite order above one.
- **Scope.** For more than two senders the observation is a count vector. Results transfer to sums when the sum determines the multiset. The common comparison law may depend on the order.

## Checking the results

The [two-input notes](lean/two-input/Proof_notes.md) and the [count-vector proof](lean/counts/Proof.md) describe the formalizations. The files use Lean and Mathlib. Each source is checked separately. Saved dependency reports are included. The proofs cover selected statements, with alternative arguments in places. See “Scope of the formal verification” in the manuscript for the results covered.

Run the following from the repository root with Python. Install NumPy, SciPy and mpmath for the numerical experiments. The rounding test and the two-input file audit only require the standard library.

```sh
python lean/two-input/verify.py --files-only
python numerics/verify_core.py
python numerics/verify_extensions.py
python numerics/verify_rounding.py
python numerics/verify_finite.py
```

For a fresh Lean replay, the supplied wrappers use Node.js and an external Lean WASM checker with Mathlib. The checker and toolchain are not bundled. With that checker available, run the following in PowerShell, replacing the example path.

```powershell
python lean/two-input/verify.py --checker /path/to/check.mjs
./lean/counts/verify.ps1 -Checker /path/to/check.mjs
```

Compile `Sidon.tex` from within `paper/` with a full TeX distribution. Run `pdflatex Sidon.tex` twice to resolve references. The bibliography is included in the source.

## Disclosure

OpenAI Codex (GPT-6) assisted with mathematical development, literature searches, writing, numerical tests and Lean proofs. The formalization is part of this project. It does not constitute an independent peer review or a priority determination.

