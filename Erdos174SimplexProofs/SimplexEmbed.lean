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

public import Erdos174SimplexProofs.SimplexGram
public import Erdos174SimplexProofs.RegularPolygonRamsey

/-!
# Isometric Embedding of Non-Degenerate Simplices into $2^t$-Regular Polygonal Tori

This module implements Karamanlis (2022), *Simplices and Regular Polygonal Tori in Euclidean
Ramsey Theory* (`arXiv:2105.07689`), specialised to power-of-two polygons (`m = 2 ^ (3 * q)`):

1. **Collapsed Regular Simplex Embedding (Lemmas 3.1–3.2 unified)**: for any `t ≥ 1`, any
   `f : Fin N → Fin N`, and any `side ≥ 0`, the squared-distance matrix
   `if f i = f j then 0 else side²` embeds into a `2^t`-regular polygonal torus of `N` factors.
2. **Almost-Regular Distance Matrix Embedding (Lemma 3.2 & Prop. 3.3)**: any symmetric zero-diagonal
   matrix `d2` satisfying `∑_{a < b} (M - d2 a b) < M` (where `M = max d2`) embeds into a
   `2^t`-regular polygonal torus.
3. **1D and `k`-D Arc `δ`-Approximation (Lemma 3.5 & Prop. 3.6)**: any finite indexed family
   `x : Fin N → ℝ^k` admits a `δ`-approximate embedding into `(regPoly (2 ^ (3 * q)) r)^k` for
   sufficiently large `q`.
4. **Main Embedding Theorem (Prop. 3.9 / Theorem 1.2)**: combining `exists_regular_expansion` with
   the `δ`-approximation and almost-regular decomposition embeds every affinely independent family
   `y : Fin (m + 1) → ℝ^n` isometrically into some `regPolyTorus (2 ^ t) radii`.
-/

@[expose] public section

namespace Erdos174SimplexProofs

/--
Elementary trigonometric squared-sine approximation: `|sin x ^ 2 - x ^ 2| ≤ x ^ 4 / 3`.

- **Intuition**: from Mathlib's `Real.abs_sub_sin_le` (`|x - sin x| ≤ |x|^3 / 6`) and
  `Real.abs_sin_le_abs` (`|sin x| ≤ |x|`), factoring `|sin² x - x²| = |x - sin x| · |x + sin x|`
  yields `(|x|^3 / 6) · (2 |x|) = x^4 / 3`.
- **Necessity**: holds unconditionally for all `x : ℝ`.
-/
lemma abs_sin_sq_sub_sq_le (x : ℝ) : |Real.sin x ^ 2 - x ^ 2| ≤ x ^ 4 / 3 := by
  have h1 : |x - Real.sin x| ≤ |x| ^ 3 / 6 := Real.abs_sub_sin_le x
  have h2 : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
  have h3 : |x + Real.sin x| ≤ 2 * |x| := by
    calc |x + Real.sin x| ≤ |x| + |Real.sin x| := abs_add_le x (Real.sin x)
      _ ≤ |x| + |x| := by linarith
      _ = 2 * |x| := by ring
  have hfac : |Real.sin x ^ 2 - x ^ 2| = |x - Real.sin x| * |x + Real.sin x| := by
    rw [← abs_mul]
    have heq : Real.sin x ^ 2 - x ^ 2 = -((x - Real.sin x) * (x + Real.sin x)) := by ring
    rw [heq, abs_neg]
  rw [hfac]
  calc |x - Real.sin x| * |x + Real.sin x|
      ≤ (|x| ^ 3 / 6) * (2 * |x|) :=
        mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
    _ = |x| ^ 4 / 3 := by ring
    _ = x ^ 4 / 3 := by
        have h4 : |x| ^ 4 = x ^ 4 := by
          calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
            _ = (x ^ 2) ^ 2 := by rw [sq_abs]
            _ = x ^ 4 := by ring
        rw [h4]

/--
Unified embedding of a (possibly collapsed) regular simplex into `N` copies of a regular
`2^t`-gon (`1 ≤ t`, `0 ≤ side`).

- **Intuition**: pick `r ≥ 0` so adjacent vertices `0, 1` of `regPoly (2^t) r` are at distance
  `side / √2`, and send vertex `i` to the word placing `0` at coordinate `f i` and `1` elsewhere.
  Two indices with `f i = f j` map to the same point (distance `0`), while `f i ≠ f j` differ at
  exactly two coordinates (`f i` and `f j`), giving squared distance `2 · (side/√2)² = side²`.
- **Necessity**: `1 ≤ t` ensures `2 ^ t ≥ 2` so `0` and `1` are distinct vertices of `Fin (2 ^ t)`
  and `sin (π / 2^t) > 0`; `0 ≤ side` ensures `0 ≤ r`.
-/
lemma exists_collapsed_regularSimplex_torus {N t : ℕ} (ht : 1 ≤ t) (f : Fin N → Fin N)
    {side : ℝ} (hside : 0 ≤ side) :
    ∃ (r : Fin N → ℝ) (code : Fin N → Fin N → Fin (2 ^ t)),
      (∀ s, 0 ≤ r s) ∧
      ∀ i j : Fin N,
        dist (regPolyTorus (2 ^ t) r (code i)) (regPolyTorus (2 ^ t) r (code j)) ^ 2 =
          if f i = f j then 0 else side ^ 2 := by
  have h2le : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  let v0 : Fin (2 ^ t) := ⟨0, by omega⟩
  let v1 : Fin (2 ^ t) := ⟨1, by omega⟩
  let ang : ℝ := Real.pi / ((2 ^ t : ℕ) : ℝ)
  have h2le_real : (2 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast h2le
  have hang_pos : 0 < ang := div_pos Real.pi_pos (by linarith)
  have hang_le : ang ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2le_real
  have hsin_pos : 0 < Real.sin ang :=
    Real.sin_pos_of_pos_of_lt_pi hang_pos (by linarith [Real.pi_pos])
  let r₀ : ℝ := side / (2 * Real.sqrt 2 * Real.sin ang)
  have hr₀ : 0 ≤ r₀ := by positivity
  have hchord : dist (regPoly (2 ^ t) r₀ v0) (regPoly (2 ^ t) r₀ v1) ^ 2 = side ^ 2 / 2 := by
    rw [dist_sq_regPoly]
    have harg : Real.pi * ((v0 : ℝ) - (v1 : ℝ)) / ((2 ^ t : ℕ) : ℝ) = -ang := by
      simp only [v0, v1, ang, Nat.cast_zero, Nat.cast_one]
      ring
    rw [harg, Real.sin_neg, neg_sq]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsin_ne : Real.sin ang ≠ 0 := hsin_pos.ne'
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
    simp only [r₀]
    field_simp [hsin_ne, hsqrt2_ne]
    nlinarith [hsq2]
  have hchord' : dist (regPoly (2 ^ t) r₀ v1) (regPoly (2 ^ t) r₀ v0) ^ 2 = side ^ 2 / 2 := by
    rw [dist_comm]
    exact hchord
  let r : Fin N → ℝ := fun _ ↦ r₀
  let code : Fin N → Fin N → Fin (2 ^ t) := fun i s ↦ if s = f i then v0 else v1
  refine ⟨r, code, fun _ ↦ hr₀, fun i j ↦ ?_⟩
  rw [dist_sq_regPolyTorus]
  by_cases hfg : f i = f j
  · simp [code, hfg]
  · simp only [hfg, ite_false]
    have hfj_mem : f j ∈ Finset.univ.erase (f i) :=
      Finset.mem_erase.mpr ⟨Ne.symm hfg, Finset.mem_univ (f j)⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f i)),
      ← Finset.add_sum_erase _ _ hfj_mem]
    have hrest :
        ∑ s ∈ (Finset.univ.erase (f i)).erase (f j),
          dist (regPoly (2 ^ t) (r s) (code i s)) (regPoly (2 ^ t) (r s) (code j s)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsj : s ≠ f j := (Finset.mem_erase.mp hs).1
      have hsi : s ≠ f i := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      simp [code, hsi, hsj]
    rw [hrest, add_zero]
    have h1 : dist (regPoly (2 ^ t) (r (f i)) (code i (f i)))
        (regPoly (2 ^ t) (r (f i)) (code j (f i))) ^ 2 = side ^ 2 / 2 := by
      simp only [r, code, ite_true, hfg, ite_false, hchord]
    have h2 : dist (regPoly (2 ^ t) (r (f j)) (code i (f j)))
        (regPoly (2 ^ t) (r (f j)) (code j (f j))) ^ 2 = side ^ 2 / 2 := by
      simp only [r, code, Ne.symm hfg, ite_false, ite_true, hchord']
    rw [h1, h2]
    ring

/--
Concatenation of two `m`-regular polygonal tori adds their squared distances.

- **Intuition**: appending radius vectors `r₁, r₂` and codewords `code₁ i, code₂ i` splits the
  sum in `dist_sq_regPolyTorus` via `Fin.sum_univ_add`.
- **Necessity**: both tori must share the same polygon order `m`.
-/
lemma dist_sq_regPolyTorus_append {m L₁ L₂ : ℕ} (r₁ : Fin L₁ → ℝ) (r₂ : Fin L₂ → ℝ)
    (w₁ w₁' : Fin L₁ → Fin m) (w₂ w₂' : Fin L₂ → Fin m) :
    dist (regPolyTorus m (Fin.append r₁ r₂) (Fin.append w₁ w₂))
        (regPolyTorus m (Fin.append r₁ r₂) (Fin.append w₁' w₂')) ^ 2 =
      dist (regPolyTorus m r₁ w₁) (regPolyTorus m r₁ w₁') ^ 2 +
      dist (regPolyTorus m r₂ w₂) (regPolyTorus m r₂ w₂') ^ 2 := by
  simp only [dist_sq_regPolyTorus, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Fin.append_right]

/--
**Almost-Regular Distance Matrix Embedding (Karamanlis Lemma 3.2 & Prop. 3.3)**:
if `d2 : Fin N → Fin N → ℝ` is symmetric, zero on the diagonal, bounded above by `M` off the
diagonal, and satisfies `∑_{a < b} (M - d2 a b) < M`, then `d2` is realised exactly as the
squared-distance matrix of a subset of a `2^t`-regular polygonal torus (for any `1 ≤ t`).

- **Intuition**: take one full regular simplex of squared side `b² = M - ∑_{a < b} (M - d2 a b)`
  (via `f = id`) and, for each ordered pair `a < b`, one collapsed regular simplex of squared side
  `b_{ab}² = M - d2 a b` identifying only `a` and `b` (`f = fun i ↦ if i = b then a else i`).
  For any `i ≠ j`, every pair except `{i, j}` contributes `M - d2 a b`, so the total squared
  distance telescopes to `b² + ∑_{a < b} (M - d2 a b) - (M - d2 i j) = d2 i j`.
- **Necessity of hypotheses**:
  - Without `∑_{a < b} (M - d2 a b) < M`, `b²` becomes negative and the decomposition fails
    (e.g. a degenerate metric violating the triangle inequality).
  - Symmetry and `d2 i i = 0` are necessary for any Euclidean squared-distance matrix.
-/
theorem exists_almostRegular_torus_embed {N t : ℕ} (ht : 1 ≤ t)
    (d2 : Fin N → Fin N → ℝ) (hsym : ∀ i j, d2 i j = d2 j i) (hdiag : ∀ i, d2 i i = 0)
    (M : ℝ) (hle : ∀ i j, i ≠ j → d2 i j ≤ M)
    (hsum : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      (M - d2 p.1 p.2) < M) :
    ∃ (L : ℕ) (r : Fin L → ℝ) (code : Fin N → Fin L → Fin (2 ^ t)),
      (∀ s, 0 ≤ r s) ∧
      ∀ i j : Fin N,
        dist (regPolyTorus (2 ^ t) r (code i)) (regPolyTorus (2 ^ t) r (code j)) ^ 2 = d2 i j := by
  classical
  let P : Finset (Fin N × Fin N) := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  have hpairs : ∀ S : Finset (Fin N × Fin N), S ⊆ P →
      ∃ (L : ℕ) (r : Fin L → ℝ) (code : Fin N → Fin L → Fin (2 ^ t)),
        (∀ s, 0 ≤ r s) ∧
        ∀ i j : Fin N,
          dist (regPolyTorus (2 ^ t) r (code i)) (regPolyTorus (2 ^ t) r (code j)) ^ 2 =
            if i = j then 0
            else ∑ p ∈ S,
              if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then 0 else M - d2 p.1 p.2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, Fin.elim0, fun _ ↦ Fin.elim0, fun s ↦ Fin.elim0 s, fun i j ↦ ?_⟩
      rw [dist_sq_regPolyTorus]
      simp
    | @insert p S hpS ih =>
      intro hsub
      have hpP : p ∈ P := hsub (Finset.mem_insert_self p S)
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hpP).2
      have hpne : p.1 ≠ p.2 := ne_of_lt hplt
      have hSsub : S ⊆ P := fun q hq ↦ hsub (Finset.mem_insert_of_mem hq)
      obtain ⟨L₁, r₁, code₁, hr₁, hdist₁⟩ := ih hSsub
      have hdiff_nonneg : 0 ≤ M - d2 p.1 p.2 := sub_nonneg.mpr (hle p.1 p.2 hpne)
      let f : Fin N → Fin N := fun i ↦ if i = p.2 then p.1 else i
      obtain ⟨r₂, code₂, hr₂, hdist₂⟩ :=
        exists_collapsed_regularSimplex_torus ht f (Real.sqrt_nonneg (M - d2 p.1 p.2))
      refine ⟨L₁ + N, Fin.append r₁ r₂, fun i ↦ Fin.append (code₁ i) (code₂ i), ?_, ?_⟩
      · intro s
        exact Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hr₁ i)
          (fun j ↦ by simpa [Fin.append_right] using hr₂ j) s
      · intro i j
        rw [dist_sq_regPolyTorus_append, hdist₁ i j, hdist₂ i j, Real.sq_sqrt hdiff_nonneg]
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ite_false, Finset.sum_insert hpS]
          have hfiff : f i = f j ↔ (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) := by
            simp only [f]
            by_cases hi : i = p.2 <;> by_cases hj : j = p.2
            · exact (hij (hi.trans hj.symm)).elim
            · simp [hi, hj, eq_comm, hpne]
            · simp [hi, hj]
            · simp [hi, hj, hij]
          by_cases hmatch : (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1)
          · have hfeq : f i = f j := hfiff.mpr hmatch
            simp [hmatch, hfeq]
          · have hfne : f i ≠ f j := fun h ↦ hmatch (hfiff.mp h)
            simp [hmatch, hfne, add_comm]
  obtain ⟨L₁, r₁, code₁, hr₁, hdist₁⟩ := hpairs P (Finset.Subset.refl P)
  have hb_nonneg : 0 ≤ M - ∑ p ∈ P, (M - d2 p.1 p.2) := sub_nonneg.mpr hsum.le
  obtain ⟨r₀, code₀, hr₀, hdist₀⟩ :=
    exists_collapsed_regularSimplex_torus ht (id : Fin N → Fin N)
      (Real.sqrt_nonneg (M - ∑ p ∈ P, (M - d2 p.1 p.2)))
  refine ⟨N + L₁, Fin.append r₀ r₁, fun i ↦ Fin.append (code₀ i) (code₁ i), ?_, ?_⟩
  · intro s
    exact Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hr₀ i)
      (fun j ↦ by simpa [Fin.append_right] using hr₁ j) s
  · intro i j
    rw [dist_sq_regPolyTorus_append, hdist₀ i j, hdist₁ i j, Real.sq_sqrt hb_nonneg]
    by_cases hij : i = j
    · subst hij
      simp [hdiag]
    · simp only [id, hij, ite_false]
      let p₀ : Fin N × Fin N := if i < j then (i, j) else (j, i)
      have hp₀_mem : p₀ ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hlt : i < j
        · simp [p₀, hlt]
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
          simp [p₀, hlt, hgt]
      have hp₀_d2 : d2 p₀.1 p₀.2 = d2 i j := by
        by_cases hlt : i < j
        · simp [p₀, hlt]
        · simp [p₀, hlt, hsym]
      have hmatch_iff : ∀ p ∈ P,
          ((i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1)) ↔ p = p₀ := by
        intro p hp
        have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        by_cases hlt : i < j
        · simp only [p₀, hlt, ite_true, Prod.ext_iff]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨rfl, rfl⟩
            · exact (lt_asymm hlt hplt).elim
          · rintro ⟨rfl, rfl⟩
            exact Or.inl ⟨rfl, rfl⟩
        · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
          simp only [p₀, hlt, ite_false, Prod.ext_iff]
          constructor
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact (lt_asymm hgt hplt).elim
            · exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩
            exact Or.inr ⟨rfl, rfl⟩
      have hsum_eq :
          (∑ p ∈ P,
              if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then 0 else M - d2 p.1 p.2) =
            (∑ p ∈ P, (M - d2 p.1 p.2)) - (M - d2 p₀.1 p₀.2) := by
        rw [← Finset.add_sum_erase _ _ hp₀_mem,
          ← Finset.add_sum_erase P (fun p ↦ M - d2 p.1 p.2) hp₀_mem]
        have h0 :
            (if (i = p₀.1 ∧ j = p₀.2) ∨ (i = p₀.2 ∧ j = p₀.1) then (0 : ℝ)
              else M - d2 p₀.1 p₀.2) = 0 := by
          simp only [(hmatch_iff p₀ hp₀_mem).mpr rfl, ite_true]
        have herase :
            ∑ p ∈ P.erase p₀,
              (if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) then (0 : ℝ) else M - d2 p.1 p.2) =
            ∑ p ∈ P.erase p₀, (M - d2 p.1 p.2) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
          have hpP : p ∈ P := (Finset.mem_erase.mp hp).2
          have hnot : ¬((i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1)) :=
            fun h ↦ hpne ((hmatch_iff p hpP).mp h)
          simp only [hnot, ite_false]
        rw [h0, zero_add, herase]
        ring
      rw [hsum_eq, hp₀_d2]
      ring

/--
**1D Arc `δ`-Approximation (Karamanlis Lemma 3.5, power-of-two version)**:
given any finite real family `x : Fin N → ℝ` and `δ > 0`, for every sufficiently large `q : ℕ`,
there exist a radius `r ≥ 0` and indices `idx : Fin N → Fin (2 ^ (3 * q))` such that
`|dist (regPoly (2^(3*q)) r (idx i)) (regPoly (2^(3*q)) r (idx j)) ^ 2 - (x i - x j) ^ 2| < δ`
for all `i, j`.

- **Intuition**: shift `x` into `[0, B]` (`B ≥ 1`), snap each coordinate to a grid of step
  `B / 2^{2q}` inside `[0, B]`, and wrap the grid onto a regular `2^{3q}`-gon of radius
  `r = B · 2^q / (2π)`. Both the discretisation error (`≤ 2 B² / 2^{2q}`) and the arc-to-chord
  error (`≤ π² B² / (3 · 2^{2q})`, via `abs_sin_sq_sub_sq_le`) tend to `0` as `q → ∞`.
- **Necessity**: `0 < δ` is required because `regPoly` has finitely many vertices and cannot
  realize arbitrary irrational ratios of distances on a line segment exactly.
-/
lemma exists_oneDim_arc_approx {N : ℕ} (x : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q₀ : ℕ), ∀ q : ℕ, q₀ ≤ q →
      ∃ (r : ℝ) (idx : Fin N → Fin (2 ^ (3 * q))),
        0 ≤ r ∧ ∀ i j : Fin N,
          |dist (regPoly (2 ^ (3 * q)) r (idx i)) (regPoly (2 ^ (3 * q)) r (idx j)) ^ 2 -
            (x i - x j) ^ 2| < δ := by
  cases N with
  | zero =>
    exact ⟨1, fun _ _ ↦ ⟨0, Fin.elim0, le_rfl, fun i ↦ Fin.elim0 i⟩⟩
  | succ N =>
    let xmin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
    let xmax : ℝ := Finset.univ.sup' Finset.univ_nonempty x
    let B : ℝ := max 1 (xmax - xmin)
    have hB1 : (1 : ℝ) ≤ B := le_max_left _ _
    have hBpos : 0 < B := by linarith
    let u : Fin (N + 1) → ℝ := fun i ↦ x i - xmin
    have hu_nonneg : ∀ i, 0 ≤ u i := fun i ↦
      sub_nonneg.mpr (Finset.inf'_le x (Finset.mem_univ i))
    have hu_le : ∀ i, u i ≤ B := fun i ↦ by
      have h1 : x i ≤ xmax := Finset.le_sup' x (Finset.mem_univ i)
      have h2 : xmax - xmin ≤ B := le_max_right _ _
      linarith
    let C : ℝ := 2 * B ^ 2 + Real.pi ^ 2 * B ^ 2 / 3
    have hCpos : 0 < C := by positivity
    let q₀ : ℕ := max 1 (Nat.ceil (C / δ) + 1)
    refine ⟨q₀, fun q hq ↦ ?_⟩
    have hq1 : 1 ≤ q := le_trans (le_max_left _ _) hq
    have hqC : C / δ < (q : ℝ) := by
      have h1 : Nat.ceil (C / δ) + 1 ≤ q := le_trans (le_max_right _ _) hq
      have h2 : C / δ ≤ (Nat.ceil (C / δ) : ℝ) := Nat.le_ceil (C / δ)
      have h3 : (Nat.ceil (C / δ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
      linarith
    have hpow_lt : 2 ^ (2 * q) < 2 ^ (3 * q) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    let j_nat : Fin (N + 1) → ℕ := fun i ↦ Nat.floor (u i * ((2 ^ (2 * q) : ℕ) : ℝ) / B)
    have hj_le : ∀ i, j_nat i ≤ 2 ^ (2 * q) := by
      intro i
      refine Nat.floor_le_of_le ?_
      have hnum : u i * ((2 ^ (2 * q) : ℕ) : ℝ) ≤ B * ((2 ^ (2 * q) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (hu_le i) (by positivity)
      rw [div_le_iff₀ hBpos]
      linarith
    have hj_lt : ∀ i, j_nat i < 2 ^ (3 * q) := fun i ↦ lt_of_le_of_lt (hj_le i) hpow_lt
    let idx : Fin (N + 1) → Fin (2 ^ (3 * q)) := fun i ↦ ⟨j_nat i, hj_lt i⟩
    let r : ℝ := B * ((2 ^ q : ℕ) : ℝ) / (2 * Real.pi)
    have hr : 0 ≤ r := by positivity
    refine ⟨r, idx, hr, fun i j ↦ ?_⟩
    have h2q_pos : (0 : ℝ) < ((2 ^ (2 * q) : ℕ) : ℝ) := by positivity
    let y : Fin (N + 1) → ℝ := fun k ↦ (j_nat k : ℝ) * B / ((2 ^ (2 * q) : ℕ) : ℝ)
    have hy_nonneg : ∀ k, 0 ≤ y k := fun k ↦ by positivity
    have hy_le_u : ∀ k, y k ≤ u k := by
      intro k
      have hfl : (j_nat k : ℝ) ≤ u k * ((2 ^ (2 * q) : ℕ) : ℝ) / B :=
        Nat.floor_le (div_nonneg (mul_nonneg (hu_nonneg k) (by positivity)) hBpos.le)
      rw [show y k = (j_nat k : ℝ) * B / ((2 ^ (2 * q) : ℕ) : ℝ) from rfl,
        div_le_iff₀ h2q_pos]
      have hfl' := (le_div_iff₀ hBpos).mp hfl
      linarith
    have hy_le_B : ∀ k, y k ≤ B := fun k ↦ le_trans (hy_le_u k) (hu_le k)
    have hu_sub_y : ∀ k, u k - y k < B / ((2 ^ (2 * q) : ℕ) : ℝ) := by
      intro k
      have hfl : u k * ((2 ^ (2 * q) : ℕ) : ℝ) / B < (j_nat k : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hfl' : u k * ((2 ^ (2 * q) : ℕ) : ℝ) < ((j_nat k : ℝ) + 1) * B :=
        (div_lt_iff₀ hBpos).mp hfl
      rw [show y k = (j_nat k : ℝ) * B / ((2 ^ (2 * q) : ℕ) : ℝ) from rfl]
      have hdiff : u k - (j_nat k : ℝ) * B / ((2 ^ (2 * q) : ℕ) : ℝ) =
          (u k * ((2 ^ (2 * q) : ℕ) : ℝ) - (j_nat k : ℝ) * B) / ((2 ^ (2 * q) : ℕ) : ℝ) := by
        field_simp [h2q_pos.ne']
      rw [hdiff]
      exact div_lt_div_of_pos_right (by linarith) h2q_pos
    -- Bound 1: discretisation error |(y i - y j)^2 - (u i - u j)^2| ≤ 2 B^2 / 2^(2q)
    have herr1 : |(y i - y j) ^ 2 - (u i - u j) ^ 2| ≤
        2 * B ^ 2 / ((2 ^ (2 * q) : ℕ) : ℝ) := by
      have hdiff_abs : |(y i - y j) - (u i - u j)| ≤ B / ((2 ^ (2 * q) : ℕ) : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [hy_le_u i, hy_le_u j, hu_sub_y i, hu_sub_y j]
      have hsum_abs : |(y i - y j) + (u i - u j)| ≤ 2 * B := by
        rw [abs_le]
        constructor <;> linarith [hy_nonneg i, hy_nonneg j, hy_le_B i, hy_le_B j,
          hu_nonneg i, hu_nonneg j, hu_le i, hu_le j]
      have hfac : |(y i - y j) ^ 2 - (u i - u j) ^ 2| =
          |(y i - y j) - (u i - u j)| * |(y i - y j) + (u i - u j)| := by
        rw [← abs_mul]
        congr 1
        ring
      rw [hfac]
      calc |(y i - y j) - (u i - u j)| * |(y i - y j) + (u i - u j)|
          ≤ (B / ((2 ^ (2 * q) : ℕ) : ℝ)) * (2 * B) :=
            mul_le_mul hdiff_abs hsum_abs (abs_nonneg _) (by positivity)
        _ = 2 * B ^ 2 / ((2 ^ (2 * q) : ℕ) : ℝ) := by ring
    -- Bound 2: arc-to-chord error |dist^2 - (y i - y j)^2| ≤ π^2 B^2 / (3 * 2^(2q))
    have herr2 :
        |dist (regPoly (2 ^ (3 * q)) r (idx i)) (regPoly (2 ^ (3 * q)) r (idx j)) ^ 2 -
          (y i - y j) ^ 2| ≤ Real.pi ^ 2 * B ^ 2 / (3 * ((2 ^ (2 * q) : ℕ) : ℝ)) := by
      rw [dist_sq_regPoly]
      let θ : ℝ := Real.pi * ((j_nat i : ℝ) - (j_nat j : ℝ)) / ((2 ^ (3 * q) : ℕ) : ℝ)
      have hpow3 : ((2 ^ (3 * q) : ℕ) : ℝ) = ((2 ^ q : ℕ) : ℝ) * ((2 ^ (2 * q) : ℕ) : ℝ) := by
        have hnat : 2 ^ (3 * q) = 2 ^ q * 2 ^ (2 * q) := by
          rw [← pow_add]
          congr 1
          omega
        exact_mod_cast hnat
      have hy_eq : y i - y j = 2 * r * θ := by
        simp only [y, r, θ]
        rw [hpow3]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have h2q1 : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
        have h2q2 : ((2 ^ (2 * q) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpi, h2q1, h2q2]
      have hrew :
          4 * r ^ 2 * Real.sin θ ^ 2 - (y i - y j) ^ 2 =
            4 * r ^ 2 * (Real.sin θ ^ 2 - θ ^ 2) := by
        rw [hy_eq]
        ring
      change |4 * r ^ 2 * Real.sin θ ^ 2 - (y i - y j) ^ 2| ≤ _
      rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * r ^ 2)]
      have hr_pos : 0 < r := by positivity
      have hstep : 4 * r ^ 2 * |Real.sin θ ^ 2 - θ ^ 2| ≤ (y i - y j) ^ 4 / (12 * r ^ 2) := by
        calc 4 * r ^ 2 * |Real.sin θ ^ 2 - θ ^ 2|
            ≤ 4 * r ^ 2 * (θ ^ 4 / 3) :=
              mul_le_mul_of_nonneg_left (abs_sin_sq_sub_sq_le θ) (by positivity)
          _ = (2 * r * θ) ^ 4 / (12 * r ^ 2) := by
              field_simp [hr_pos.ne']
              ring
          _ = (y i - y j) ^ 4 / (12 * r ^ 2) := by rw [← hy_eq]
      have hy_abs : |y i - y j| ≤ B := by
        rw [abs_le]
        constructor <;> linarith [hy_nonneg i, hy_nonneg j, hy_le_B i, hy_le_B j]
      have hy4 : (y i - y j) ^ 4 ≤ B ^ 4 := by
        have hsq : (y i - y j) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
        nlinarith [sq_nonneg (y i - y j), sq_nonneg B]
      have hpow2 : ((2 ^ (2 * q) : ℕ) : ℝ) = ((2 ^ q : ℕ) : ℝ) ^ 2 := by
        have hnat : 2 ^ (2 * q) = (2 ^ q) ^ 2 := by
          rw [← pow_mul]
          congr 1
          omega
        exact_mod_cast hnat
      calc 4 * r ^ 2 * |Real.sin θ ^ 2 - θ ^ 2|
          ≤ (y i - y j) ^ 4 / (12 * r ^ 2) := hstep
        _ ≤ B ^ 4 / (12 * r ^ 2) :=
            div_le_div_of_nonneg_right hy4 (by positivity)
        _ = Real.pi ^ 2 * B ^ 2 / (3 * ((2 ^ (2 * q) : ℕ) : ℝ)) := by
            simp only [r]
            rw [hpow2]
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have h2q1 : ((2 ^ q : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hpi, h2q1, hBpos.ne']
            ring
    have hux : x i - x j = u i - u j := by simp [u]
    rw [hux]
    have htri :
        |dist (regPoly (2 ^ (3 * q)) r (idx i)) (regPoly (2 ^ (3 * q)) r (idx j)) ^ 2 -
          (u i - u j) ^ 2| ≤ C / ((2 ^ (2 * q) : ℕ) : ℝ) := by
      have hsplit :
          dist (regPoly (2 ^ (3 * q)) r (idx i)) (regPoly (2 ^ (3 * q)) r (idx j)) ^ 2 -
            (u i - u j) ^ 2 =
          (dist (regPoly (2 ^ (3 * q)) r (idx i)) (regPoly (2 ^ (3 * q)) r (idx j)) ^ 2 -
            (y i - y j) ^ 2) + ((y i - y j) ^ 2 - (u i - u j) ^ 2) := by ring
      rw [hsplit]
      calc _ ≤ |dist (regPoly (2 ^ (3 * q)) r (idx i)) (regPoly (2 ^ (3 * q)) r (idx j)) ^ 2 -
              (y i - y j) ^ 2| + |(y i - y j) ^ 2 - (u i - u j) ^ 2| := abs_add_le _ _
        _ ≤ Real.pi ^ 2 * B ^ 2 / (3 * ((2 ^ (2 * q) : ℕ) : ℝ)) +
              2 * B ^ 2 / ((2 ^ (2 * q) : ℕ) : ℝ) := add_le_add herr2 herr1
        _ = C / ((2 ^ (2 * q) : ℕ) : ℝ) := by
              simp only [C]
              ring
    have hq_le_pow : (q : ℝ) ≤ ((2 ^ (2 * q) : ℕ) : ℝ) := by
      have hnat : q ≤ 2 ^ (2 * q) := by
        calc q ≤ 2 ^ q := Nat.le_of_lt (Nat.lt_two_pow_self)
          _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hC_lt : C / ((2 ^ (2 * q) : ℕ) : ℝ) < δ := by
      calc C / ((2 ^ (2 * q) : ℕ) : ℝ)
          ≤ C / (q : ℝ) := div_le_div_of_nonneg_left hCpos.le hq_pos hq_le_pow
        _ < δ := (div_lt_iff₀ hq_pos).mpr (by
            have h1 := (div_lt_iff₀ hδ).mp hqC
            linarith)
    exact lt_of_le_of_lt htri hC_lt

/--
**`k`-Dimensional Torus `δ`-Approximation (Karamanlis Prop. 3.6, power-of-two version)**:
for every finite family `x : Fin N → ℝ^k` and `δ > 0`, there exist `t ≥ 1`, `r : Fin k → ℝ`
(`∀ c, 0 ≤ r c`), and `code : Fin N → Fin k → Fin (2 ^ t)` whose pairwise squared distances in
`regPolyTorus (2 ^ t) r` approximate `dist (x i) (x j) ^ 2` within `< δ`.

- **Intuition**: apply `exists_oneDim_arc_approx` to each of the `k` coordinates with tolerance
  `δ / (k + 1)` and pick a single common exponent `q ≥ max(1, max_c q₀(c))` so all `k` polygons
  have the same power-of-two order `2 ^ (3 * q)`. Summing the `k` coordinate errors gives `< δ`.
- **Necessity**: `0 < δ` is required because a finite torus cannot match arbitrary continuous
  distances in `ℝ^k` with zero error (e.g. collinear points are not spherical).
-/
theorem exists_torus_delta_approx {N k : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin k))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (t : ℕ) (r : Fin k → ℝ) (code : Fin N → Fin k → Fin (2 ^ t)),
      1 ≤ t ∧ (∀ c, 0 ≤ r c) ∧ ∀ i j : Fin N,
        |dist (regPolyTorus (2 ^ t) r (code i)) (regPolyTorus (2 ^ t) r (code j)) ^ 2 -
          dist (x i) (x j) ^ 2| < δ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let δ' : ℝ := δ / ((k : ℝ) + 1)
  have hδ' : 0 < δ' := div_pos hδ hk1
  have hcoord : ∀ c : Fin k, ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      ∃ (r : ℝ) (idx : Fin N → Fin (2 ^ (3 * q))),
        0 ≤ r ∧ ∀ i j : Fin N,
          |dist (regPoly (2 ^ (3 * q)) r (idx i)) (regPoly (2 ^ (3 * q)) r (idx j)) ^ 2 -
            (x i c - x j c) ^ 2| < δ' :=
    fun c ↦ exists_oneDim_arc_approx (fun i ↦ x i c) hδ'
  let q₀ : Fin k → ℕ := fun c ↦ Classical.choose (hcoord c)
  have hq₀ : ∀ c : Fin k, ∀ q : ℕ, q₀ c ≤ q →
      ∃ (r : ℝ) (idx : Fin N → Fin (2 ^ (3 * q))),
        0 ≤ r ∧ ∀ i j : Fin N,
          |dist (regPoly (2 ^ (3 * q)) r (idx i)) (regPoly (2 ^ (3 * q)) r (idx j)) ^ 2 -
            (x i c - x j c) ^ 2| < δ' :=
    fun c ↦ Classical.choose_spec (hcoord c)
  let q : ℕ := max 1 (Finset.univ.sup q₀)
  have hq1 : 1 ≤ q := le_max_left _ _
  have hq_ge : ∀ c : Fin k, q₀ c ≤ q := fun c ↦
    le_trans (Finset.le_sup (f := q₀) (Finset.mem_univ c)) (le_max_right _ _)
  let r : Fin k → ℝ := fun c ↦ Classical.choose (hq₀ c q (hq_ge c))
  let idx : ∀ c : Fin k, Fin N → Fin (2 ^ (3 * q)) :=
    fun c ↦ Classical.choose (Classical.choose_spec (hq₀ c q (hq_ge c)))
  have hspec : ∀ c : Fin k, 0 ≤ r c ∧ ∀ i j : Fin N,
      |dist (regPoly (2 ^ (3 * q)) (r c) (idx c i))
          (regPoly (2 ^ (3 * q)) (r c) (idx c j)) ^ 2 - (x i c - x j c) ^ 2| < δ' :=
    fun c ↦ Classical.choose_spec (Classical.choose_spec (hq₀ c q (hq_ge c)))
  refine ⟨3 * q, r, fun i c ↦ idx c i, by omega, fun c ↦ (hspec c).1, fun i j ↦ ?_⟩
  rw [dist_sq_regPolyTorus, EuclideanSpace.dist_sq_eq, ← Finset.sum_sub_distrib]
  calc |∑ c : Fin k,
          (dist (regPoly (2 ^ (3 * q)) (r c) (idx c i))
              (regPoly (2 ^ (3 * q)) (r c) (idx c j)) ^ 2 - dist (x i c) (x j c) ^ 2)|
      ≤ ∑ c : Fin k,
          |dist (regPoly (2 ^ (3 * q)) (r c) (idx c i))
              (regPoly (2 ^ (3 * q)) (r c) (idx c j)) ^ 2 - dist (x i c) (x j c) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin k, δ' := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have hdist_eq : dist (x i c) (x j c) ^ 2 = (x i c - x j c) ^ 2 := by
          rw [Real.dist_eq, sq_abs]
        rw [hdist_eq]
        exact ((hspec c).2 i j).le
    _ = (k : ℝ) * δ' := by simp
    _ < δ := by
        simp only [δ']
        rw [mul_div_assoc', div_lt_iff₀ hk1]
        nlinarith

/--
**Karamanlis's Embedding Theorem (Theorem 1.2, power-of-two version)**:
every affinely independent `(m + 1)`-point simplex `y : Fin (m + 1) → ℝ^n` embeds isometrically
into some $2^t$-regular polygonal torus with non-negative radii.

- **Intuition**: by `exists_regular_expansion`, write
  `dist (y i) (y j)^2 = dist (x i) (x j)^2 + α^2` for `i ≠ j` with `α > 0`. Set
  `δ = α^2 / ((m + 1)^2 + 1)` and apply `exists_torus_delta_approx`
  to `x` to get `f` in a `2^t`-torus `T₁` with error `|δ_{ij}| < δ`. The residual squared distances
  `d2 i j = α^2 + δ_{ij}` (`i ≠ j`) satisfy the almost-regular inequality
  `∑_{a < b} (M - d2 a b) ≤ ((m + 1)^2 / 2) · (2 δ) < α^2 - δ < M`, so
  `exists_almostRegular_torus_embed` realises `d2` in a second `2^t`-torus `T₂`. Concatenating
  `T₁` and `T₂` via `dist_sq_regPolyTorus_append` recovers `dist (y i) (y j)^2` exactly.
- **Necessity**: affine independence is essential — three collinear points cannot lie on any
  sphere, whereas every regular polygonal torus is spherical (lies on a sphere of radius
  `√(∑ r_s^2)`).
-/
theorem exists_simplex_embed_regPolyTorus {n m : ℕ} {y : Fin (m + 1) → EuclideanSpace ℝ (Fin n)}
    (hy : AffineIndependent ℝ y) :
    ∃ (t L : ℕ) (r : Fin L → ℝ) (code : Fin (m + 1) → Fin L → Fin (2 ^ t)),
      (∀ s, 0 ≤ r s) ∧ Congruent y (regPolyTorus (2 ^ t) r ∘ code) := by
  classical
  obtain ⟨α, x, hα, hexp⟩ := exists_regular_expansion hy
  have hden_pos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) ^ 2 + 1) := by positivity
  let δ : ℝ := α ^ 2 / (((m + 1 : ℕ) : ℝ) ^ 2 + 1)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hα) hden_pos
  obtain ⟨t, r₁, code₁, ht, hr₁, happrox⟩ := exists_torus_delta_approx x hδ
  let d2 : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦
    if i = j then 0
    else dist (y i) (y j) ^ 2 -
      dist (regPolyTorus (2 ^ t) r₁ (code₁ i)) (regPolyTorus (2 ^ t) r₁ (code₁ j)) ^ 2
  have hsym : ∀ i j, d2 i j = d2 j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [d2]
    · simp only [d2, hij, Ne.symm hij, ite_false]
      rw [dist_comm (y i), dist_comm (regPolyTorus (2 ^ t) r₁ (code₁ i))]
  have hdiag : ∀ i, d2 i i = 0 := fun i ↦ by simp [d2]
  let M : ℝ := α ^ 2 + δ
  have hd2_bounds : ∀ i j : Fin (m + 1), i ≠ j → α ^ 2 - δ < d2 i j ∧ d2 i j < M := by
    intro i j hij
    have hdiff : d2 i j = α ^ 2 -
        (dist (regPolyTorus (2 ^ t) r₁ (code₁ i)) (regPolyTorus (2 ^ t) r₁ (code₁ j)) ^ 2 -
          dist (x i) (x j) ^ 2) := by
      simp only [d2, hij, ite_false]
      linarith [hexp i j hij]
    have habs := abs_lt.mp (happrox i j)
    constructor <;> linarith
  have hle : ∀ i j : Fin (m + 1), i ≠ j → d2 i j ≤ M := fun i j hij ↦ (hd2_bounds i j hij).2.le
  let P : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2
  have hP_card : 2 * P.card ≤ (m + 1) ^ 2 := by
    let Q : Finset (Fin (m + 1) × Fin (m + 1)) := P.image Prod.swap
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro p hpP hpQ
      rcases Finset.mem_image.mp hpQ with ⟨q, hqP, rfl⟩
      have h1 : q.2 < q.1 := (Finset.mem_filter.mp hpP).2
      have h2 : q.1 < q.2 := (Finset.mem_filter.mp hqP).2
      exact lt_asymm h1 h2
    have hQ_card : Q.card = P.card :=
      Finset.card_image_of_injective P Prod.swap_injective
    have hunion : (P ∪ Q).card ≤ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).card :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hQ_card] at hunion
    have huniv : (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).card = (m + 1) ^ 2 := by
      simp [sq]
    omega
  have hsum : ∑ p ∈ P, (M - d2 p.1 p.2) < M := by
    have hterm : ∀ p ∈ P, M - d2 p.1 p.2 ≤ 2 * δ := by
      intro p hp
      have hpne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
      linarith [(hd2_bounds p.1 p.2 hpne).1]
    have hP_real : (P.card : ℝ) * 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hcast : ((2 * P.card : ℕ) : ℝ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hP_card
      push_cast at hcast ⊢
      linarith
    calc ∑ p ∈ P, (M - d2 p.1 p.2)
        ≤ ∑ _p ∈ P, (2 * δ) := Finset.sum_le_sum hterm
      _ = (P.card : ℝ) * (2 * δ) := by simp
      _ = ((P.card : ℝ) * 2) * δ := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * δ := mul_le_mul_of_nonneg_right hP_real hδ.le
      _ < α ^ 2 := by
          simp only [δ]
          rw [mul_div_assoc', div_lt_iff₀ hden_pos]
          nlinarith [sq_pos_of_pos hα]
      _ < M := by linarith
  obtain ⟨L₂, r₂, code₂, hr₂, hd2⟩ :=
    exists_almostRegular_torus_embed ht d2 hsym hdiag M hle hsum
  refine ⟨t, m + L₂, Fin.append r₁ r₂, fun i ↦ Fin.append (code₁ i) (code₂ i), ?_, ?_⟩
  · intro s
    exact Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hr₁ i)
      (fun j ↦ by simpa [Fin.append_right] using hr₂ j) s
  · refine Congruent.of_dist_eq fun i j ↦ ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    simp only [Function.comp_apply]
    rw [dist_sq_regPolyTorus_append, hd2 i j]
    by_cases hij : i = j
    · subst hij
      simp [d2]
    · simp only [d2, hij, ite_false]
      ring

end Erdos174SimplexProofs
