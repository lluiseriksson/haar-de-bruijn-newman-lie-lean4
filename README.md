# De Bruijn-Newman constants of Haar trace laws

Companion repository for the paper *De Bruijn-Newman constants of Haar trace laws: a center obstruction, positive constants, and the Bessel family* (`paper/main.pdf`, 7 pages).

For a compactly supported law μ on ℝ, let F_t(z) = ∫ exp(t x² + z x) dμ(x), and let Λ(μ) be the infimum of the t for which every zero of F_t is purely imaginary (the Lee-Yang property). The paper studies Λ for the law of Re Tr U under Haar measure on the classical compact groups, and for the Bessel family (1 − x²)^(ν − 1/2).

## Results

Proved in the paper:

- **Center obstruction.** Lee-Yang at t = 0 forces −I ∈ G, so it fails for SU(N) and SO(N) with N odd. For SO(2n+1) it fails for every t, so Λ(SO(2n+1)) = +∞.
- **Factorization.** M_U(2n)(z) = M_SO(2n+1)(z/2) · M_SO(2n+1)(−z/2). This is a special case of an identity of Baik and Rains; the paper gives an elementary proof by centrosymmetric block diagonalization. It shows Lee-Yang also fails for U(2n).
- **Exact rational Laguerre certificates.** Lee-Yang at t = 0 fails for U(2), U(3), U(4), SU(4), Sp(2), SO(4), O(2), O(4), with Λ(U(2)) > 3/4 and Λ(O(2)) > 1/5.
- **SU(2).** −0.576633425 < Λ(SU(2)) ≤ 0.
- **Truncated Gaussian (ν = 1/2).** Every collision lies on πℤ, and Λ(1/2) = −a*, where Re erf(√a* + iπ/√a*) = 0.

Numerical only (not proved):

- Λ(SU(2)) = −0.57663340120894153368… (50-digit computation).
- ν ↦ Λ(ν) is not monotone; the paper conjectures Λ(ν) ~ −ν/8.
- An argument-principle count indicates that, among the groups tested, Lee-Yang at t = 0 holds only in the Bessel cases U(1), SO(2), SU(2).
- There is no rigorous strictly negative upper bound for Λ(SU(2)) or Λ(1/2).

## Layout

| Path | Contents |
|---|---|
| `paper/` | `main.tex` and the compiled `main.pdf` |
| `lean/` | Lean 4 formalization of the algebraic cores (`DBNLieProved.lean`), the axiom audit (`AuditAxioms.lean`), and the logs of both |
| `verify/` | `verify_zero_float.py` (exact rational checks) with its engine `dbn_exact.py`; multiprecision and double precision numerics (`numerics_mp50.py`, `dbn_mp.py`, `groups_fp64.py`) |
| `tests/` | pytest suite |
| `SHA256SUMS` | SHA-256 of every tracked file except itself |

## Reproduce

Python 3.12. The exact verifier uses only the standard library; the tests also need `mpmath`.

```sh
python -m pip install -r requirements.txt
sha256sum -c SHA256SUMS
python verify/verify_zero_float.py      # 48/48 PASS, exit code 0
python -m pytest -W error -q tests      # 15 passed
```

`verify_zero_float.py` works in `fractions.Fraction` throughout. Its item Z0 parses the verifier and its engine and checks that they contain no float literals, no `float()` calls and no float-library imports.

Lean (toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`):

```sh
cd lean
lake exe cache get
lake build DBNLieProved
lake env lean AuditAxioms.lean
```

This builds 22 theorems with no `sorry`. Every one depends only on `propext`, `Classical.choice` and `Quot.sound` (see `lean/AuditAxioms.log`).

The continuous-integration workflow (`.github/workflows/verify.yml`) runs the checksum check, the exact verifier and the test suite. It does not build the Lean project.

`numerics_mp50.py` and `groups_fp64.py` additionally need `numpy` and `scipy`. They produce the non-rigorous numerical values quoted in the paper and are not run in CI.

## What the Lean file does and does not cover

The Lean file formalizes the algebraic steps: the Laguerre inequality argument, the centrosymmetric determinant splitting and its Toeplitz form, the sign-conjugation and Weyl-kernel identities, and the Morse-Bott Hessian computation. The Weyl integration formula, the Morse-Bott lemma and the odd-size splitting used for U(3) are classical or cited inputs and are not formalized.

## Versions

- `v1.0.0` holds the manuscript exactly as it was reviewed (`paper/main.pdf`, SHA-256 `eff91ac26ac86115bd4a924fb27d7f7ae1f7f73d8e2bfdef07c1f7b558f4659c`). Its author line is an internal working label.
- `v1.0.1` replaces that author line with the author's name, affiliation and contact address, and rebuilds the PDF. Nothing else in the manuscript changed: the extracted text of the two PDFs differs in that one line only. The Lean, verifier and test files are byte-identical in both tags.

## License

Code and Lean proofs: MIT (see `LICENSE`). Manuscript (`paper/`): CC-BY-4.0.
