import Mathlib

/-!
# DBNLieProved: ORO #1 (de Bruijn-Newman constants of Haar trace laws). Lean 4.36.0, 0 sorry.

STAGED ONLY (Rule #10 Gemini gate). Companion to `ORO1_DBN_LIE_REPORT.md`.

What is proved here (the algebraic / finite cores of the report):
* §1 `laguerre_step`, `laguerre_real_rooted`: for every real-rooted polynomial
  `P = c * ∏ (X - a_i)` the Laguerre expression `P'(x)^2 - P(x) P''(x)` is `≥ 0` at every real `x`.
  Consequently (`not_real_rooted_of_laguerre_neg`) a single point with `P'^2 - P P'' < 0`
  certifies a non-real zero.  This is the logic of every certificate Z4-Z6 in
  `verify/verify_zero_float.py` (the passage from polynomials to the Laguerre-Polya class is the
  classical Laguerre-Polya theorem, not formalized here).
* §2 `symmetric_mean`, `symmetric_odd_moment`: a finite law invariant under the reflection
  `x ↦ 2c - x` has mean `c`; a law symmetric about `0` has vanishing odd moments.
  `center_obstruction`: mean `0`, maximum `N`, symmetric about the midpoint of its support
  `[m, N]` forces `m = -N` (the "center obstruction" for SU(odd), SO(odd)).
* §3 `half_collision`: for the truncated Gaussian (`nu = 1/2`), the integration-by-parts relation
  `2 t H_y = y H - 2 e^t sin y` forces every double real zero onto `y ∈ π ℤ`.
* §4 `dbn_scaling`: the de Bruijn-Newman threshold of `cX` is that of `X` divided by `c^2`
  (exponent identity), and `su2_from_bessel`: the certified SU(2) bound.
* §5 `even_pair_product`: zeros in `± i y` pairs give an even product (Hadamard step behind
  "Lee-Yang ⇒ symmetric law").

* §6 (V2, Proposition 3) `det_centrosymmetric_blocks`: `det [[P,H],[H,P]] = det(P+H) det(P-H)`
  over any commutative ring; `toeplitz_det_factor`: for a symmetric sequence `a(-m) = a(m)`, the
  `2n x 2n` Toeplitz determinant `det[a(j-k)]` factors as
  `det[a(j-k) + a(j+k+1)]_n * det[a(j-k) - a(j+k+1)]_n` (via the pairing `(n-1-j, n+j)`);
  `det_sign_conj` (sign conjugation, used for `I_m(-x) = (-1)^m I_m(x)`), `weyl_kernel_SO_odd`
  and `half_sin_step` (the trigonometric identities behind the SO(2n+1) Weyl/Andreief step).
* §7 (V2, Theorem 2) `morse_bott_hessian`: at `U0 = diag(1,-1,...,-1)` and
  `X = [[0, B], [-B^T, A]]`, `A^T = -A`: `Tr(U0 X) = 0`, the block formula for `X^2`, and
  `Tr(U0 X^2) = sum A_ij^2`; `frob_pos` (positive definiteness on `A != 0`);
  `morse_bott_tangent` (the null directions are the tangent space of `{2vv^T - I}`).

What is NOT proved here: the Laguerre-Polya theorem itself, de Bruijn's monotonicity theorem,
the Hadamard factorization, Bessel-function facts, the Weyl integration formula and the Morse-Bott lemma (the analytic
inputs of Proposition 3 and Theorem 2), and all floating-point numerics.
-/

open Polynomial BigOperators

namespace DBNLie

/-! ## §1 Laguerre inequality for real-rooted polynomials -/

/-- The one-root step: if `p = (x - a) q` then `p'^2 - p p'' = q^2 + (x-a)^2 (q'^2 - q q'')`. -/
theorem laguerre_step (x a q q1 q2 : ℝ) :
    (q + (x - a) * q1) ^ 2 - ((x - a) * q) * (2 * q1 + (x - a) * q2)
      = q ^ 2 + (x - a) ^ 2 * (q1 ^ 2 - q * q2) := by
  ring

/-- Product of linear factors over a list of real roots. -/
noncomputable def rootPoly : List ℝ → ℝ[X]
  | [] => 1
  | a :: l => (X - C a) * rootPoly l

/-- Laguerre's inequality for monic real-rooted polynomials. -/
theorem laguerre_real_rooted (l : List ℝ) (x : ℝ) :
    0 ≤ ((rootPoly l).derivative.eval x) ^ 2
        - (rootPoly l).eval x * (rootPoly l).derivative.derivative.eval x := by
  induction l with
  | nil => simp [rootPoly]
  | cons a l ih =>
    have hd : (rootPoly (a :: l)).derivative = rootPoly l + (X - C a) * (rootPoly l).derivative := by
      simp [rootPoly, derivative_mul]
    have hdd : (rootPoly (a :: l)).derivative.derivative
        = 2 * (rootPoly l).derivative + (X - C a) * (rootPoly l).derivative.derivative := by
      rw [hd]; simp [derivative_mul]; ring
    rw [hdd, hd]
    simp only [rootPoly, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_ofNat]
    have key := laguerre_step x a ((rootPoly l).eval x) ((rootPoly l).derivative.eval x)
      ((rootPoly l).derivative.derivative.eval x)
    rw [key]
    have h1 := sq_nonneg ((rootPoly l).eval x)
    have h2 := sq_nonneg (x - a)
    nlinarith [mul_nonneg h2 ih]

/-- Laguerre's inequality for real-rooted polynomials with a constant factor. -/
theorem laguerre_real_rooted_smul (c : ℝ) (l : List ℝ) (x : ℝ) :
    0 ≤ ((C c * rootPoly l).derivative.eval x) ^ 2
        - (C c * rootPoly l).eval x * (C c * rootPoly l).derivative.derivative.eval x := by
  have h := laguerre_real_rooted l x
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
  nlinarith [mul_nonneg (sq_nonneg c) h]

/-- **Certificate logic.** A point where the Laguerre expression is negative shows that the
polynomial is not of the form `c ∏ (X - a_i)` with real `a_i`, i.e. it has a non-real zero. -/
theorem not_real_rooted_of_laguerre_neg (P : ℝ[X]) (x : ℝ)
    (hneg : (P.derivative.eval x) ^ 2 - P.eval x * P.derivative.derivative.eval x < 0) :
    ¬ ∃ (c : ℝ) (l : List ℝ), P = C c * rootPoly l := by
  rintro ⟨c, l, rfl⟩
  exact absurd (laguerre_real_rooted_smul c l x) (not_le.mpr hneg)

/-! ## §2 Symmetric laws and the center obstruction -/

/-- A finite law (values `v`, weights `w`, total mass `1`) invariant under an involution that
reflects values about `c` has mean `c`. -/
theorem symmetric_mean {ι : Type*} [Fintype ι] (v w : ι → ℝ) (σ : ι ≃ ι) (c : ℝ)
    (hv : ∀ i, v (σ i) = 2 * c - v i) (hw : ∀ i, w (σ i) = w i) (hmass : ∑ i, w i = 1) :
    ∑ i, w i * v i = c := by
  have h1 : ∑ i, w i * v i = ∑ i, w (σ i) * v (σ i) := (Equiv.sum_comp σ (fun i => w i * v i)).symm
  have h2 : ∑ i, w (σ i) * v (σ i) = 2 * c - ∑ i, w i * v i := by
    simp only [hv, hw, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass]
    ring
  linarith

/-- A finite law symmetric about `0` has vanishing odd moments. -/
theorem symmetric_odd_moment {ι : Type*} [Fintype ι] (v w : ι → ℝ) (σ : ι ≃ ι)
    (hv : ∀ i, v (σ i) = - v i) (hw : ∀ i, w (σ i) = w i) (k : ℕ) :
    ∑ i, w i * v i ^ (2 * k + 1) = 0 := by
  have h1 : ∑ i, w i * v i ^ (2 * k + 1) = ∑ i, w (σ i) * v (σ i) ^ (2 * k + 1) :=
    (Equiv.sum_comp σ (fun i => w i * v i ^ (2 * k + 1))).symm
  have h2 : ∑ i, w (σ i) * v (σ i) ^ (2 * k + 1) = - ∑ i, w i * v i ^ (2 * k + 1) := by
    simp only [hv, hw, Odd.neg_pow (odd_two_mul_add_one k), mul_neg, Finset.sum_neg_distrib]
  linarith

/-- **Center obstruction (algebraic core).** If the law of `Re Tr U` has mean `0`, its support
is `[m, N]`, and it is symmetric about some point (necessarily the midpoint `(m+N)/2`), then
`m = -N`; for `U ∈ G ⊂ U(N)` this means `-I ∈ G`. -/
theorem center_obstruction (m N c mean : ℝ) (hmid : 2 * c = m + N) (hsym : mean = c)
    (hmean : mean = 0) : m = -N := by
  linarith

/-- Contrapositive used for SU(3): a nonzero third moment rules out symmetry about `0`. -/
theorem third_moment_obstruction {ι : Type*} [Fintype ι] (v w : ι → ℝ)
    (h3 : ∑ i, w i * v i ^ 3 ≠ 0) :
    ¬ ∃ σ : ι ≃ ι, (∀ i, v (σ i) = - v i) ∧ (∀ i, w (σ i) = w i) := by
  rintro ⟨σ, hv, hw⟩
  exact h3 (by simpa using symmetric_odd_moment v w σ hv hw 1)

/-! ## §3 Truncated Gaussian: collisions only at `y ∈ π ℤ` -/

theorem half_collision (t y H Hy : ℝ)
    (hrel : 2 * t * Hy = y * H - 2 * Real.exp t * Real.sin y) (h0 : H = 0) (h1 : Hy = 0) :
    ∃ k : ℤ, (k : ℝ) * Real.pi = y := by
  have hs : Real.exp t * Real.sin y = 0 := by
    subst h0; subst h1; linarith
  have hsin : Real.sin y = 0 := by
    rcases mul_eq_zero.mp hs with h | h
    · exact absurd h (Real.exp_pos t).ne'
    · exact h
  exact Real.sin_eq_zero_iff.mp hsin

/-! ## §4 Scaling and the certified SU(2) bound -/

/-- `e^{t (c x)^2} = e^{(c^2 t) x^2}`: the tilt of `cX` at `t` is the tilt of `X` at `c^2 t`,
hence `Λ(cX) = Λ(X) / c^2`. -/
theorem dbn_scaling (t c x : ℝ) : Real.exp (t * (c * x) ^ 2) = Real.exp ((c ^ 2 * t) * x ^ 2) := by
  congr 1; ring

/-- `Tr U = 2 × (semicircle on [-1,1])` for `U ∈ SU(2)`, so `Λ(SU(2)) = Λ(ν = 1)/4`; the certified
bound `Λ(1) > -23065337/10^7` (item Z5) gives `Λ(SU(2)) > -0.576633425`. -/
theorem su2_from_bessel (lam1 : ℝ) (h : -23065337 / 10 ^ 7 < lam1) :
    (-576633425 / 10 ^ 9 : ℝ) < lam1 / 4 := by
  norm_num at h ⊢; linarith

/-- Upper side: `Λ(ν) ≤ 0` because `J_ν(y)/y^ν` has only real zeros (classical, ν > -1); together
with the certificate this pins `Λ(SU(2))` to an interval of length `< 0.577`. -/
theorem su2_interval (lam : ℝ) (hlo : (-576633425 / 10 ^ 9 : ℝ) < lam) (hhi : lam ≤ 0) :
    |lam| < 577 / 1000 := by
  rw [abs_lt]; constructor <;> linarith

/-! ## §5 Hadamard step: `± i y` zero pairs give an even product -/

theorem even_pair_product (ys : List ℝ) (z : ℂ) :
    (ys.map (fun y => (1 + z ^ 2 / (y : ℂ) ^ 2))).prod
      = (ys.map (fun y => (1 + (-z) ^ 2 / (y : ℂ) ^ 2))).prod := by
  congr 1; apply List.map_congr_left; intro y _; ring

open Matrix

/-! ## §6 Centrosymmetric block diagonalisation (Proposition 3) -/

/-- Block form: `det [[P, H], [H, P]] = det (P + H) * det (P - H)` over any commutative ring. -/
theorem det_centrosymmetric_blocks {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (P H : Matrix n n R) :
    (fromBlocks P H H P).det = (P + H).det * (P - H).det := by
  have hL : (fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (-1 : Matrix n n R) 1).det = 1 := by
    rw [det_fromBlocks_zero₁₂]; simp
  have hR : (fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (1 : Matrix n n R) 1).det = 1 := by
    rw [det_fromBlocks_zero₁₂]; simp
  have key : fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (-1 : Matrix n n R) 1
      * fromBlocks P H H P * fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (1 : Matrix n n R) 1
      = fromBlocks (P + H) H 0 (P - H) := by
    simp only [fromBlocks_multiply]
    congr 1 <;> simp; abel
  have := congrArg Matrix.det key
  rw [det_mul, det_mul, hL, hR, det_fromBlocks_zero₂₁] at this
  simpa using this

/-- The pairing `(+, j) ↦ n + j`, `(-, j) ↦ n - 1 - j` of `Fin n ⊕ Fin n` with `Fin (n + n)`. -/
def centroEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv)

/-- **Toeplitz factorization.** For a symmetric sequence `a (-m) = a m`, the `2n × 2n` symmetric
Toeplitz determinant `det [a (j - k)]` equals
`det [a (j - k) + a (j + k + 1)]_{n×n} * det [a (j - k) - a (j + k + 1)]_{n×n}`. -/
theorem toeplitz_det_factor {R : Type*} [CommRing R] (a : ℤ → R) (ha : ∀ m, a (-m) = a m) (n : ℕ) :
    (Matrix.of fun j k : Fin (n + n) => a ((j : ℤ) - k)).det
      = (Matrix.of fun j k : Fin n => a ((j : ℤ) - k) + a ((j : ℤ) + k + 1)).det
        * (Matrix.of fun j k : Fin n => a ((j : ℤ) - k) - a ((j : ℤ) + k + 1)).det := by
  rw [← det_reindex_self (centroEquiv n).symm]
  have hblk : reindex (centroEquiv n).symm (centroEquiv n).symm
      (Matrix.of fun j k : Fin (n + n) => a ((j : ℤ) - k))
      = fromBlocks (Matrix.of fun j k : Fin n => a ((j : ℤ) - k))
          (Matrix.of fun j k : Fin n => a ((j : ℤ) + k + 1))
          (Matrix.of fun j k : Fin n => a ((j : ℤ) + k + 1))
          (Matrix.of fun j k : Fin n => a ((j : ℤ) - k)) := by
    ext (j | j) (k | k) <;>
      simp [centroEquiv, fromBlocks, Fin.val_rev]
    · congr 1; ring
    · rw [← ha]; congr 1; ring
    · rw [← ha]; congr 1; ring
  rw [hblk, det_centrosymmetric_blocks]
  congr 2

/-- Sign conjugation by `diag((-1)^j)` does not change a determinant (used for
`I_m(-x) = (-1)^m I_m(x)`, which turns `det[I_{j-k}(-x) - I_{j+k+1}(-x)]` into
`det[I_{j-k}(x) + I_{j+k+1}(x)]`). -/
theorem det_sign_conj {R : Type*} [CommRing R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (Matrix.of fun j k : Fin n => (-1 : R) ^ (j : ℕ) * M j k * (-1 : R) ^ (k : ℕ)).det = M.det := by
  have h : (Matrix.of fun j k : Fin n => (-1 : R) ^ (j : ℕ) * M j k * (-1 : R) ^ (k : ℕ))
      = diagonal (fun j : Fin n => (-1 : R) ^ (j : ℕ)) * M * diagonal (fun j : Fin n => (-1 : R) ^ (j : ℕ)) := by
    ext j k; simp [diagonal_mul, mul_diagonal]
  rw [h, det_mul, det_mul, det_diagonal]
  have h2 : (∏ j : Fin n, (-1 : R) ^ (j : ℕ)) * (∏ j : Fin n, (-1 : R) ^ (j : ℕ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun j _ => by rw [← pow_add, ← two_mul, pow_mul]; simp)
  calc (∏ j : Fin n, (-1 : R) ^ (j : ℕ)) * M.det * (∏ j : Fin n, (-1 : R) ^ (j : ℕ))
      = ((∏ j : Fin n, (-1 : R) ^ (j : ℕ)) * (∏ j : Fin n, (-1 : R) ^ (j : ℕ))) * M.det := by ring
    _ = M.det := by rw [h2, one_mul]

/-- The Weyl-denominator kernel for `SO(2n+1)`:
`2 sin((j+1/2)θ) sin((k+1/2)θ) = cos((j-k)θ) - cos((j+k+1)θ)`; integrating an even class function
against it produces the Toeplitz-minus-Hankel entries `f_{j-k} - f_{j+k+1}`. -/
theorem weyl_kernel_SO_odd (j k θ : ℝ) :
    2 * Real.sin ((j + 1 / 2) * θ) * Real.sin ((k + 1 / 2) * θ)
      = Real.cos ((j - k) * θ) - Real.cos ((j + k + 1) * θ) := by
  rw [Real.cos_sub_cos, show ((j - k) * θ + (j + k + 1) * θ) / 2 = (j + 1 / 2) * θ by ring,
    show ((j - k) * θ - (j + k + 1) * θ) / 2 = -((k + 1 / 2) * θ) by ring, Real.sin_neg]
  ring

/-- `sin((k+1/2)θ) = sin(θ/2) (1 + 2 Σ_{m=1}^k cos(mθ))` (one telescoping step), which shows that the
Weyl denominator `det[sin((k+1/2)θ_j)]` is `∏ sin(θ_j/2)` times a Vandermonde in `cos θ_j`. -/
theorem half_sin_step (k θ : ℝ) :
    Real.sin ((k + 1 + 1 / 2) * θ) - Real.sin ((k + 1 / 2) * θ)
      = 2 * Real.sin (θ / 2) * Real.cos ((k + 1) * θ) := by
  rw [Real.sin_sub_sin, show ((k + 1 + 1 / 2) * θ - (k + 1 / 2) * θ) / 2 = θ / 2 by ring,
    show ((k + 1 + 1 / 2) * θ + (k + 1 / 2) * θ) / 2 = (k + 1) * θ by ring]

/-! ## §7 Morse-Bott Hessian at the minimum set of `Tr` on `SO(2n+1)` (Theorem 2) -/

/-- Trace of a block matrix. -/
theorem trace_fromBlocks' {R : Type*} [AddCommMonoid R] {l m : Type*} [Fintype l] [Fintype m]
    (P : Matrix l l R) (Q : Matrix l m R) (S : Matrix m l R) (T : Matrix m m R) :
    trace (fromBlocks P Q S T) = trace P + trace T := by
  simp [trace, Fintype.sum_sum_type]

/-- Frobenius norm squared is positive for a nonzero real matrix. -/
theorem frob_pos {m : Type*} [Fintype m] (A : Matrix m m ℝ) (h : A ≠ 0) :
    0 < ∑ i, ∑ j, A i j ^ 2 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hc; push Not at hc; exact h (Matrix.ext hc)
  apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  exact ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨j, Finset.mem_univ _, by positivity⟩⟩

/-- **Morse-Bott Hessian.** At `U₀ = diag(1, -1, …, -1) = 2 e₁e₁ᵀ - I`, write
`X = [[0, B], [-Bᵀ, A]] ∈ so(1 + m)` (so `B = -uᵀ`, `Aᵀ = -A`). Then
(i) `Tr(U₀ X) = 0` (critical point),
(ii) `X² = [[-B Bᵀ, B A], [-A Bᵀ, -Bᵀ B + A²]]`,
(iii) `Tr(U₀ X²) = Σ A_ij² = ‖A‖_F²`: the `u`-directions are null and the `A`-directions are
positive definite. -/
theorem morse_bott_hessian {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix (Fin 1) m ℝ) (A : Matrix m m ℝ) (hA : Aᵀ = -A) :
    trace (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (-1 : Matrix m m ℝ)
        * fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) B (-Bᵀ) A) = 0
    ∧ fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) B (-Bᵀ) A * fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) B (-Bᵀ) A
        = fromBlocks (-(B * Bᵀ)) (B * A) (-(A * Bᵀ)) (-(Bᵀ * B) + A * A)
    ∧ trace (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (-1 : Matrix m m ℝ)
        * (fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) B (-Bᵀ) A
          * fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) B (-Bᵀ) A)) = ∑ i, ∑ j, A i j ^ 2 := by
  have htrA : trace A = 0 := by
    have h1 : trace Aᵀ = trace A := trace_transpose A
    rw [hA, trace_neg] at h1; linarith
  have hsq : fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) B (-Bᵀ) A
      * fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) B (-Bᵀ) A
        = fromBlocks (-(B * Bᵀ)) (B * A) (-(A * Bᵀ)) (-(Bᵀ * B) + A * A) := by
    rw [fromBlocks_multiply]; simp
  refine ⟨?_, hsq, ?_⟩
  · rw [fromBlocks_multiply]; simp [trace_fromBlocks', htrA]
  · rw [hsq, fromBlocks_multiply]
    simp only [trace_fromBlocks']
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, trace_neg,
      trace_add, neg_add_rev, neg_neg]
    have hc : trace (Bᵀ * B) = trace (B * Bᵀ) := trace_mul_comm _ _
    have hAA : trace (A * A) = -∑ i, ∑ j, A i j ^ 2 := by
      have : A * A = -(A * Aᵀ) := by rw [hA]; simp
      rw [this, trace_neg]
      simp only [trace, diag, sq]
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hc, hAA]; ring

/-- **Tangent directions.** Along `v(s) = e₁ + s w`, `d/ds (2 v vᵀ) = 2(e₁ wᵀ + w e₁ᵀ)`, and this
equals `U₀ X_w` with `X_w = [[0, 2wᵀ], [-2w, 0]]`, i.e. `A = 0`: the null directions of the Hessian
are exactly the tangent space of the critical manifold `{2vvᵀ - I} ≅ ℝP^{2n}`. -/
theorem morse_bott_tangent {m : Type*} [Fintype m] [DecidableEq m] (w : Matrix m (Fin 1) ℝ) :
    fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (-1 : Matrix m m ℝ)
        * fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (2 • wᵀ) (-(2 • w)) (0 : Matrix m m ℝ)
      = fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (2 • wᵀ) (2 • w) (0 : Matrix m m ℝ) := by
  rw [fromBlocks_multiply]; simp

end DBNLie
