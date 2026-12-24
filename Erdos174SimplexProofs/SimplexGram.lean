/-
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Gram Matrix Positive-Definiteness and Regular Expansion of Simplices

This module establishes the Euclidean linear-algebra engine needed for Karamanlis's embedding
(Lemma 3.8 / Frankl–Rödl's regular-expansion lemma):

1. Any affinely independent subset `A ⊆ ℝ^n` is finite.
2. Translating an affinely independent family `y : Fin (m + 1) → ℝ^n` by `y 0` yields a linearly
   independent family `u : Fin m → ℝ^n` whose `m × m` Gram matrix `G_{ij} = ⟪u i, u j⟫` is
   strictly positive definite (`Matrix.PosDef`).
3. Subtracting a sufficiently small positive multiple of `I_m + J_m` preserves positive
   semidefiniteness, and spectral factorization `G' = U D Uᵀ` yields points `x : Fin (m + 1) → ℝ^m`
   and `α > 0` such that `dist (y i) (y j) ^ 2 = dist (x i) (x j) ^ 2 + α ^ 2` for all `i ≠ j`.

## Main results

* `finite_of_affineIndependent`: `AffineIndependent ℝ (Subtype.val : A → ℝ^n) → A.Finite`.
* `gramMatrix_posDef`: Gram matrix of a linearly independent family in `ℝ^n` is `Matrix.PosDef`.
* `exists_regular_expansion`: every non-degenerate `(m + 1)`-point simplex is a regular expansion
  of a finite point configuration in `ℝ^m`.
-/

@[expose] public section

namespace Erdos174SimplexProofs

/--
Every affinely independent subset of `EuclideanSpace ℝ (Fin n)` is finite.

- **Intuition**: `EuclideanSpace ℝ (Fin n)` is finite-dimensional, so any subspace (in particular
  `vectorSpan ℝ (Set.range Subtype.val)`) is finite-dimensional; `finiteDimensional_iff_setFinite`
  then immediately gives `A.Finite`.
- **Necessity**: fails in infinite-dimensional Hilbert space (e.g. an infinite orthonormal basis
  is affinely independent and infinite).
-/
lemma finite_of_affineIndependent {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : AffineIndependent ℝ (Subtype.val : A → EuclideanSpace ℝ (Fin n))) :
    A.Finite :=
  (finiteDimensional_iff_setFinite ℝ hA).mp inferInstance

/-- The `m × m` Gram matrix of an indexed family `u : Fin m → ℝ^n`. -/
noncomputable def gramMatrix {n m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (u i) (u j)

/--
The Gram matrix of a linearly independent family `u : Fin m → ℝ^n` is strictly positive definite.

- **Intuition**: for any vector `w : Fin m → ℝ`, the quadratic form evaluates to
  `w ⬝ᵥ (gramMatrix u *ᵥ w) = ‖∑ i, w i • u i‖ ^ 2`. When `w ≠ 0`, linear independence forces
  `∑ i, w i • u i ≠ 0`, hence the norm squared is strictly positive.
- **Necessity**: without `LinearIndependent ℝ u`, a nontrivial linear relation `∑ w_i u_i = 0`
  gives `w ≠ 0` with `w ⬝ᵥ (G *ᵥ w) = 0`, violating `PosDef` (only `PosSemidef` holds).
-/
lemma gramMatrix_posDef {n m : ℕ} {u : Fin m → EuclideanSpace ℝ (Fin n)}
    (hu : LinearIndependent ℝ u) : (gramMatrix u).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, gramMatrix, real_inner_comm]
  · intro w hw
    have hquad : star w ⬝ᵥ (gramMatrix u).mulVec w =
        ‖∑ i : Fin m, w i • u i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, star_trivial,
        Matrix.mulVec, dotProduct, gramMatrix, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    have hne : (∑ i : Fin m, w i • u i) ≠ 0 := by
      intro hzero
      apply hw
      ext i
      exact Fintype.linearIndependent_iff.mp hu w hzero i
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/--
A strictly positive definite `m × m` real matrix admits a uniform positive quadratic lower bound:
there exists `c > 0` such that `c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (G *ᵥ w)` for all `w : Fin m → ℝ`.

- **Intuition**: by `Matrix.IsHermitian.spectral_theorem`, `G` is orthogonally diagonalisable
  with strictly positive eigenvalues (`Matrix.PosDef.eigenvalues_pos`). Taking `c` to be the
  minimum eigenvalue (or `1` when `m = 0`) bounds `w ⬝ᵥ (G *ᵥ w) ≥ c * (w ⬝ᵥ w)`.
- **Necessity**: fails if `G` is only positive semidefinite (e.g. `G = 0` has `w ⬝ᵥ G *ᵥ w = 0`
  for all `w`, admitting no `c > 0` when `m ≥ 1`).
-/
lemma exists_pos_quadratic_lower_bound {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ w : Fin m → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ G.mulVec w := by
  cases m with
  | zero =>
    exact ⟨1, zero_lt_one, fun w ↦ by simp⟩
  | succ m =>
    have hH : G.IsHermitian := hG.isHermitian
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    have hc : 0 < c :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hG.eigenvalues_pos i
    refine ⟨c, hc, fun w ↦ ?_⟩
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hH.eigenvectorUnitary
    have hUstar : star U = U.transpose := by
      ext i j
      simp
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hspec : G = U * Matrix.diagonal hH.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    let v : Fin (m + 1) → ℝ := (star U).mulVec w
    have hv_vecMul : v = Matrix.vecMul w U := by
      simp only [v, hUstar, Matrix.mulVec_transpose]
    have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
      calc v ⬝ᵥ v
          = Matrix.vecMul w U ⬝ᵥ (star U).mulVec w :=
            congrArg (· ⬝ᵥ (star U).mulVec w) hv_vecMul
        _ = w ⬝ᵥ U.mulVec ((star U).mulVec w) := (Matrix.dotProduct_mulVec w U _).symm
        _ = w ⬝ᵥ (U * star U).mulVec w := by rw [Matrix.mulVec_mulVec]
        _ = w ⬝ᵥ w := by rw [hUU, Matrix.one_mulVec]
    have hquad : w ⬝ᵥ G.mulVec w = ∑ i : Fin (m + 1), hH.eigenvalues i * (v i * v i) := by
      have h1 : w ⬝ᵥ G.mulVec w = v ⬝ᵥ (Matrix.diagonal hH.eigenvalues).mulVec v := by
        calc w ⬝ᵥ G.mulVec w
            = w ⬝ᵥ (U * Matrix.diagonal hH.eigenvalues * star U).mulVec w :=
              congrArg (fun M : Matrix _ _ ℝ ↦ w ⬝ᵥ M.mulVec w) hspec
          _ = w ⬝ᵥ U.mulVec ((Matrix.diagonal hH.eigenvalues).mulVec v) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = Matrix.vecMul w U ⬝ᵥ (Matrix.diagonal hH.eigenvalues).mulVec v :=
              Matrix.dotProduct_mulVec w U _
          _ = v ⬝ᵥ (Matrix.diagonal hH.eigenvalues).mulVec v := by rw [← hv_vecMul]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [← hvv, hquad]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hci : c ≤ hH.eigenvalues i := Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right hci (mul_self_nonneg (v i))

/--
Every positive semidefinite `m × m` real matrix is the Gram matrix of `m` vectors in `ℝ^m`.

- **Intuition**: by `Matrix.IsHermitian.spectral_theorem`, `G = U * diagonal λ * Uᵀ` with
  `λ k ≥ 0` (`Matrix.PosSemidef.eigenvalues_nonneg`). Defining `x i` with `k`-th coordinate
  `√(λ k) * U i k` yields `⟪x i, x j⟫ = ∑ k, λ k * U i k * U j k = G i j`.
- **Necessity**: without `G.PosSemidef`, some eigenvalue is negative and `G` cannot be realized
  as `⟪x i, x j⟫` in any real Euclidean space (e.g. `G = -1` for `m = 1`).
-/
lemma exists_euclidean_realization_of_posSemidef {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosSemidef) :
    ∃ x : Fin m → EuclideanSpace ℝ (Fin m), ∀ i j : Fin m, inner ℝ (x i) (x j) = G i j := by
  have hH : G.IsHermitian := hG.isHermitian
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  have hspec : G = U * Matrix.diagonal hH.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  let x : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun i ↦ WithLp.toLp 2 fun k ↦ Real.sqrt (hH.eigenvalues k) * U i k
  refine ⟨x, fun i j ↦ ?_⟩
  rw [hspec, PiLp.inner_apply, Matrix.mul_apply]
  simp only [x, RCLike.inner_apply, conj_trivial, Matrix.mul_diagonal,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k) = hH.eigenvalues k :=
    Real.mul_self_sqrt (hG.eigenvalues_nonneg k)
  calc
    (Real.sqrt (hH.eigenvalues k) * U j k) * (Real.sqrt (hH.eigenvalues k) * U i k)
        = U i k * (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) * U j k := by ring
    _ = U i k * hH.eigenvalues k * U j k := by rw [hsq]

/--
**Regular Expansion Lemma (Karamanlis Lemma 3.8 / Frankl–Rödl)**: every affinely independent
`(m + 1)`-tuple `y : Fin (m + 1) → ℝ^n` is a regular expansion of some configuration
`x : Fin (m + 1) → ℝ^m`, i.e., there exists `α > 0` such that
`dist (y i) (y j) ^ 2 = dist (x i) (x j) ^ 2 + α ^ 2` for all `i ≠ j`.

- **Intuition**: set `u i = y i.succ - y 0`; by `affineIndependent_iff_linearIndependent_vsub`,
  `u` is linearly independent so its Gram matrix `G` is strictly positive definite with quadratic
  lower bound `c > 0`. Choosing `α > 0` with `α ^ 2 * (m + 1) ≤ 2 * c`, the perturbed matrix
  `G' = G - (α^2 / 2) • (I + J)` remains positive semidefinite (since `wᵀ(I + J)w ≤ (m + 1)‖w‖²`).
  Realizing `G'` via `x_1, …, x_m ∈ ℝ^m` and setting `x_0 = 0` yields by polarisation
  `‖x_i - x_j‖² = ‖y_i - y_j‖² - α²` for every `i ≠ j`.
- **Necessity**: fails for degenerate (affinely dependent) point sets — for instance, three
  collinear points `0, 1, 2 ∈ ℝ` satisfy `d(0, 1) + d(1, 2) = d(0, 2)`, and subtracting any
  `α² > 0` from all three squared distances violates the triangle inequality
  (`√(1 - α²) + √(1 - α²) < √(4 - α²)` for all `0 < α ≤ 1`).
-/
theorem exists_regular_expansion {n m : ℕ} {y : Fin (m + 1) → EuclideanSpace ℝ (Fin n)}
    (hy : AffineIndependent ℝ y) :
    ∃ (α : ℝ) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin m)),
      0 < α ∧ ∀ i j : Fin (m + 1), i ≠ j →
        dist (y i) (y j) ^ 2 = dist (x i) (x j) ^ 2 + α ^ 2 := by
  let u : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ y i.succ - y 0
  have hu : LinearIndependent ℝ u := by
    have hlin : LinearIndependent ℝ (fun p : {i : Fin (m + 1) // i ≠ 0} ↦ y p.1 - y 0) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ y (0 : Fin (m + 1))).mp hy
    let emb : Fin m → {i : Fin (m + 1) // i ≠ 0} := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
    have hemb : Function.Injective emb := fun i j hij ↦
      Fin.succ_injective _ (congrArg Subtype.val hij)
    exact hlin.comp emb hemb
  let G : Matrix (Fin m) (Fin m) ℝ := gramMatrix u
  have hG : G.PosDef := gramMatrix_posDef hu
  obtain ⟨c, hc, hbound⟩ := exists_pos_quadratic_lower_bound hG
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let α : ℝ := Real.sqrt (c / ((m : ℝ) + 1))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hc hm1)
  have hα_sq : α ^ 2 = c / ((m : ℝ) + 1) := Real.sq_sqrt (div_nonneg hc.le hm1.le)
  let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let G' : Matrix (Fin m) (Fin m) ℝ := G - (α ^ 2 / 2) • ((1 : Matrix (Fin m) (Fin m) ℝ) + J)
  have hG'_psd : G'.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      simp [G', J, G, gramMatrix, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm,
        real_inner_comm]
    · intro w
      have hcs : (∑ i : Fin m, w i) ^ 2 ≤ (m : ℝ) * (w ⬝ᵥ w) := by
        simpa [dotProduct, sq] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := w)
      have hquadJ : w ⬝ᵥ J.mulVec w = (∑ i : Fin m, w i) ^ 2 := by
        simp [J, Matrix.mulVec, dotProduct, sq, Finset.sum_mul]
      have hquad' : star w ⬝ᵥ G'.mulVec w =
          w ⬝ᵥ G.mulVec w - (α ^ 2 / 2) * (w ⬝ᵥ w + (∑ i : Fin m, w i) ^ 2) := by
        simp only [G', star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul, hquadJ]
      rw [hquad']
      have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
      have h1 : w ⬝ᵥ w + (∑ i : Fin m, w i) ^ 2 ≤ ((m : ℝ) + 1) * (w ⬝ᵥ w) := by linarith
      have h2 : (α ^ 2 / 2) * (w ⬝ᵥ w + (∑ i : Fin m, w i) ^ 2) ≤ c * (w ⬝ᵥ w) := by
        calc (α ^ 2 / 2) * (w ⬝ᵥ w + (∑ i : Fin m, w i) ^ 2)
            ≤ (α ^ 2 / 2) * (((m : ℝ) + 1) * (w ⬝ᵥ w)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (c / 2) * (w ⬝ᵥ w) := by
              rw [hα_sq]
              field_simp [hm1.ne']
          _ ≤ c * (w ⬝ᵥ w) := by nlinarith
      linarith [hbound w]
  obtain ⟨x₀, hx₀⟩ := exists_euclidean_realization_of_posSemidef hG'_psd
  let x : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := Fin.cases 0 x₀
  refine ⟨α, x, hα_pos, fun i j ↦ ?_⟩
  have hG'diag : ∀ k : Fin m, G' k k = G k k - α ^ 2 := fun k ↦ by
    simp only [G', J, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.of_apply, smul_eq_mul]
    ring
  have hG'off : ∀ k l : Fin m, k ≠ l → G' k l = G k l - α ^ 2 / 2 := fun k l hkl ↦ by
    simp only [G', J, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply_ne hkl, Matrix.of_apply, smul_eq_mul, zero_add, mul_one]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
  · exact (hij rfl).elim
  · simp only [x, Fin.cases_zero, Fin.cases_succ, dist_eq_norm, zero_sub, norm_neg,
      ← real_inner_self_eq_norm_sq]
    have hy0 : y 0 - y j'.succ = -(u j') := by simp [u]
    rw [hy0, inner_neg_left, inner_neg_right, neg_neg, hx₀ j' j', hG'diag j']
    simp [G, gramMatrix]
  · simp only [x, Fin.cases_zero, Fin.cases_succ, dist_eq_norm, sub_zero,
      ← real_inner_self_eq_norm_sq]
    have hy0 : y i'.succ - y 0 = u i' := rfl
    rw [hy0, hx₀ i' i', hG'diag i']
    simp [G, gramMatrix]
  · have hne : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
    simp only [x, Fin.cases_succ, dist_eq_norm]
    have hyij : y i'.succ - y j'.succ = u i' - u j' := by simp [u]
    rw [hyij, norm_sub_sq_real (u i') (u j'), norm_sub_sq_real (x₀ i') (x₀ j')]
    simp only [← real_inner_self_eq_norm_sq, hx₀, hG'diag, hG'off _ _ hne, G, gramMatrix,
      Matrix.of_apply]
    ring

end Erdos174SimplexProofs
