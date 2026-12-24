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
# Finite-Witness Equivalence-Ramsey Closure Properties

This module introduces `IsFinERamsey v E`, the finite-witness version of Kříž's $E$-Ramsey
property for a finite indexed point configuration `v : ι → EuclideanSpace ℝ (Fin d)` equipped
with a binary relation `E : ι → ι → Prop`.

Baking a finite ambient witness set `S : Finset (EuclideanSpace ℝ (Fin D))` directly into the
definition completely avoids compactness (Tychonoff / De Bruijn–Erdős) when proving closure under
Cartesian products.

## Main definitions and results

* `concatVec`, `flattenVec`: orthogonal concatenation of Euclidean vectors with exact Pythagorean
  distance-squared formulas.
* `IsFinERamsey`: finite-witness $E$-Ramsey property.
* `IsFinERamsey.of_eq`: every finite indexed family is `Eq`-Ramsey.
* `IsFinERamsey.of_congruent`, `IsFinERamsey.comp`, `IsFinERamsey.smul`: congruence, pullback,
  and non-negative scaling invariance.
* `IsFinERamsey.prod`: binary Cartesian product closure of `IsFinERamsey`.
* `IsFinERamsey.pi`: finite `Fin N`-fold product closure of `IsFinERamsey`.
-/

@[expose] public section

namespace Erdos174SimplexProofs

/-- Orthogonal concatenation of `x ∈ ℝ^{d₁}` and `y ∈ ℝ^{d₂}` in `ℝ^{d₁ + d₂}`. -/
noncomputable def concatVec {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y))

/-- Orthogonal flattening of an `N`-tuple of vectors in `ℝ^d` into `ℝ^{N * d}`. -/
noncomputable def flattenVec {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (N * d)) :=
  WithLp.toLp 2 fun idx ↦ x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/--
Squared distance in an orthogonal concatenation is the sum of squared distances in the two
factors.

- **Intuition**: `concatVec x y` places `x` on the first `d₁` orthogonal coordinates and `y` on
  the last `d₂` coordinates, so Pythagoras adds the two squared Euclidean norms.
- **Necessity**: requires the `ℓ²` metric (`EuclideanSpace`); fails for `ℓ¹` or `ℓ^∞` norms.
-/
lemma dist_sq_concatVec {d₁ d₂ : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d₁))
    (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    dist (concatVec x₁ y₁) (concatVec x₂ y₂) ^ 2 = dist x₁ x₂ ^ 2 + dist y₁ y₂ ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, concatVec, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.append_right]

/--
Squared distance in an `N`-fold orthogonal flattening is the sum of the `N` component squared
distances.

- **Intuition**: `finProdFinEquiv` reindexes `Fin N × Fin d` bijectively onto `Fin (N * d)`,
  partitioning the coordinate sum into `N` blocks of size `d`.
- **Necessity**: depends on the `ℓ²` sum-of-squares structure of `EuclideanSpace`.
-/
lemma dist_sq_flattenVec {N d : ℕ} (x y : Fin N → EuclideanSpace ℝ (Fin d)) :
    dist (flattenVec x) (flattenVec y) ^ 2 = ∑ t : Fin N, dist (x t) (y t) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, flattenVec]
  have h1 :
      (∑ idx : Fin (N * d),
        dist (x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
          (y (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) ^ 2) =
      ∑ p : Fin N × Fin d, dist (x p.1 p.2) (y p.1 p.2) ^ 2 :=
    Equiv.sum_comp finProdFinEquiv.symm fun p : Fin N × Fin d ↦ dist (x p.1 p.2) (y p.1 p.2) ^ 2
  simpa [Fintype.sum_prod_type] using h1

/--
Finite-witness $E$-Ramsey property: for every number `k ≥ 1` of colours there exist an ambient
dimension `D` and a finite witness set `S ⊆ ℝ^D` such that every `k`-colouring of `ℝ^D` admits a
congruent copy `p` of `v` contained in `S` that is constant on every `E`-related pair.
-/
def IsFinERamsey {ι : Type*} [Fintype ι] {d : ℕ} (v : ι → EuclideanSpace ℝ (Fin d))
    (E : ι → ι → Prop) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (D : ℕ) (S : Finset (EuclideanSpace ℝ (Fin D))),
    ∀ c : EuclideanSpace ℝ (Fin D) → Fin k,
      ∃ p : ι → EuclideanSpace ℝ (Fin D),
        (∀ i, p i ∈ S) ∧ Congruent v p ∧ ∀ i j : ι, E i j → c (p i) = c (p j)

/--
Every finite indexed configuration is `Eq`-Ramsey.

- **Intuition**: under equality, each equivalence class is a singleton, so the identity copy
  `p = v` inside `S = univ.image v` automatically satisfies `i = j → c (p i) = c (p j)`.
- **Necessity**: `Fintype ι` is essential so `S = Finset.univ.image v` is finite.
-/
lemma IsFinERamsey.of_eq {ι : Type*} [Fintype ι] {d : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin d)) : IsFinERamsey v Eq := by
  classical
  intro k _
  refine ⟨d, Finset.univ.image v, fun c ↦
    ⟨v, fun i ↦ Finset.mem_image_of_mem v (Finset.mem_univ i), Congruent.refl v,
      fun i j hij ↦ by subst hij; rfl⟩⟩

/--
`IsFinERamsey` is invariant under congruence and coarsening (strengthening the relation to a
subrelation).

- **Intuition**: any copy of `v₂` is automatically a copy of `v₁` when `v₁ ≅ v₂`, and constancy
  on a larger relation `E₂` implies constancy on any subrelation `E₁`.
- **Necessity**: the implication `E₁ i j → E₂ i j` cannot be reversed (e.g. `Eq` holds for every
  finite set, whereas `fun _ _ ↦ True` fails for non-spherical sets such as three collinear points).
-/
lemma IsFinERamsey.of_congruent {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ}
    {v₁ : ι → EuclideanSpace ℝ (Fin d₁)} {v₂ : ι → EuclideanSpace ℝ (Fin d₂)}
    {E₁ E₂ : ι → ι → Prop}
    (h : IsFinERamsey v₂ E₂) (hcong : Congruent v₁ v₂) (hE : ∀ i j, E₁ i j → E₂ i j) :
    IsFinERamsey v₁ E₁ := by
  intro k hk
  obtain ⟨D, S, hS⟩ := h k hk
  refine ⟨D, S, fun c ↦ ?_⟩
  obtain ⟨p, hpS, hpcong, hpE⟩ := hS c
  exact ⟨p, hpS, hcong.trans hpcong, fun i j hij ↦ hpE i j (hE i j hij)⟩

/--
Pulling back an `IsFinERamsey` configuration along any map `f : ι' → ι` preserves `IsFinERamsey`
with the pulled-back relation `fun i j ↦ E (f i) (f j)`.

- **Intuition**: restricting a congruent copy `p` of `v` to `p ∘ f` yields a congruent copy of
  `v ∘ f` lying in the same finite witness set `S`, preserving colour equalities.
- **Necessity**: `f` need not be injective; duplicates simply evaluate to the same point and colour.
-/
lemma IsFinERamsey.comp {ι ι' : Type*} [Fintype ι] [Fintype ι'] {d : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin d)} {E : ι → ι → Prop}
    (h : IsFinERamsey v E) (f : ι' → ι) :
    IsFinERamsey (v ∘ f) (fun i j ↦ E (f i) (f j)) := by
  intro k hk
  obtain ⟨D, S, hS⟩ := h k hk
  refine ⟨D, S, fun c ↦ ?_⟩
  obtain ⟨p, hpS, hpcong, hpE⟩ := hS c
  exact ⟨p ∘ f, fun i ↦ hpS (f i), hpcong.index_map f, fun i j hij ↦ hpE (f i) (f j) hij⟩

/--
A constant point configuration is trivially `IsFinERamsey` for the total relation.

- **Intuition**: all indices map to the same point `0 ∈ ℝ^0`, so every pairwise distance is `0`
  and every colouring assigns the exact same colour to every index.
- **Necessity**: requires `v` to be constant (`∀ i j, v i = v j`); even two distinct points
  require dimension `D ≥ 1` (e.g. a regular `k`-simplex in `ℝ^k`).
-/
lemma IsFinERamsey.of_const {ι : Type*} [Fintype ι] {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsFinERamsey (fun _ : ι ↦ x₀) (fun _ _ ↦ True) := by
  intro k _
  refine ⟨0, {0}, fun c ↦
    ⟨fun _ ↦ 0, fun _ ↦ Finset.mem_singleton_self 0,
      Congruent.of_dist_eq fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩⟩

/--
`IsFinERamsey` is preserved under non-negative scalar dilation `r • v`.

- **Intuition**: pullback any `k`-colouring `c` of `ℝ^D` along `x ↦ r • x`, find an `E`-constant
  copy `p` of `v` in `S`, and dilate `p` by `r` into `S.image (r • ·)`.
- **Necessity**: `0 ≤ r` is used for clean sign simplification (`‖r‖ = r`); the statement also
  holds for negative `r` via `|r| • v`, which is congruent to `r • v`.
-/
lemma IsFinERamsey.smul {ι : Type*} [Fintype ι] {d : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin d)} {E : ι → ι → Prop}
    (h : IsFinERamsey v E) {r : ℝ} (hr : 0 ≤ r) :
    IsFinERamsey (fun i ↦ r • v i) E := by
  classical
  intro k hk
  obtain ⟨D, S, hS⟩ := h k hk
  refine ⟨D, S.image (r • ·), fun c ↦ ?_⟩
  obtain ⟨p, hpS, hpcong, hpE⟩ := hS fun x ↦ c (r • x)
  refine ⟨fun i ↦ r • p i, fun i ↦ Finset.mem_image_of_mem (r • ·) (hpS i), ?_,
    fun i j hij ↦ hpE i j hij⟩
  refine Congruent.of_dist_eq fun i j ↦ ?_
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hr, hpcong.dist_eq i j]

/--
**Product Theorem for `IsFinERamsey`**: if `(v₁, E₁)` and `(v₂, E₂)` are finite-witness
`E`-Ramsey, then their orthogonal Cartesian product `(v₁ × v₂, E₁ × E₂)` is also `IsFinERamsey`.

- **Intuition**: given `k ≥ 1`, first pick a finite witness `(D₁, S₁)` for `v₁` against
  `K₁ = k ^ |ι₂|` colours, then pick `(D₂, S₂)` for `v₂` against `K₂ = k ^ |S₁|` colours. Given a
  `k`-colouring `c` of `ℝ^{D₁ + D₂}`, colour `y ∈ ℝ^{D₂}` by the slice function `x ∈ S₁ ↦ c(x, y)`
  to obtain `p₂` in `S₂` that is `E₂`-constant uniformly for all `x ∈ S₁`; then colour `x ∈ ℝ^{D₁}`
  by `j ∈ ι₂ ↦ c(x, p₂ j)` to obtain `p₁` in `S₁` that is `E₁`-constant uniformly for all `j ∈ ι₂`.
  Combining `(p₁ i, p₂ j)` gives an `E₁ × E₂`-constant congruent copy inside `S₁ × S₂`.
- **Necessity of hypotheses**:
  - Baking the finite witness `S₁` into `IsFinERamsey` is crucial so the slice-colour type
    `S₁ → Fin k` is finite (`Fintype`) without appealing to compactness.
  - Choosing `K₁ = k ^ |ι₂|` (rather than `k`) is essential because `p₂` may assign distinct
    colours to distinct `E₂`-classes of `ι₂`.
-/
theorem IsFinERamsey.prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {d₁ d₂ : ℕ}
    {v₁ : ι₁ → EuclideanSpace ℝ (Fin d₁)} {v₂ : ι₂ → EuclideanSpace ℝ (Fin d₂)}
    {E₁ : ι₁ → ι₁ → Prop} {E₂ : ι₂ → ι₂ → Prop}
    (h₁ : IsFinERamsey v₁ E₁) (h₂ : IsFinERamsey v₂ E₂) :
    IsFinERamsey (fun p : ι₁ × ι₂ ↦ concatVec (v₁ p.1) (v₂ p.2))
      (fun p q ↦ E₁ p.1 q.1 ∧ E₂ p.2 q.2) := by
  classical
  intro k hk
  let K₁ : ℕ := k ^ Fintype.card ι₂
  have hK₁ : 1 ≤ K₁ := Nat.one_le_pow _ _ hk
  obtain ⟨D₁, S₁, hS₁⟩ := h₁ K₁ hK₁
  let K₂ : ℕ := k ^ S₁.card
  have hK₂ : 1 ≤ K₂ := Nat.one_le_pow _ _ hk
  obtain ⟨D₂, S₂, hS₂⟩ := h₂ K₂ hK₂
  let e₁ : (ι₂ → Fin k) ≃ Fin K₁ :=
    (Fintype.equivFin (ι₂ → Fin k)).trans (finCongr (by simp [K₁]))
  let e₂ : (S₁ → Fin k) ≃ Fin K₂ :=
    (Fintype.equivFin (S₁ → Fin k)).trans (finCongr (by simp [K₂]))
  refine ⟨D₁ + D₂, (S₁ ×ˢ S₂).image fun q ↦ concatVec q.1 q.2, fun c ↦ ?_⟩
  let c₂ : EuclideanSpace ℝ (Fin D₂) → Fin K₂ :=
    fun y ↦ e₂ fun x : S₁ ↦ c (concatVec x.1 y)
  obtain ⟨p₂, hp₂S, hp₂cong, hp₂E⟩ := hS₂ c₂
  let c₁ : EuclideanSpace ℝ (Fin D₁) → Fin K₁ :=
    fun x ↦ e₁ fun j : ι₂ ↦ c (concatVec x (p₂ j))
  obtain ⟨p₁, hp₁S, hp₁cong, hp₁E⟩ := hS₁ c₁
  refine ⟨fun q ↦ concatVec (p₁ q.1) (p₂ q.2), ?_, ?_, ?_⟩
  · intro q
    exact Finset.mem_image.mpr
      ⟨(p₁ q.1, p₂ q.2), Finset.mem_product.mpr ⟨hp₁S q.1, hp₂S q.2⟩, rfl⟩
  · refine Congruent.of_dist_eq fun q q' ↦ ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_sq_concatVec, dist_sq_concatVec, hp₁cong.dist_eq q.1 q'.1, hp₂cong.dist_eq q.2 q'.2]
  · rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨hE₁, hE₂⟩
    have hstep₁ : c (concatVec (p₁ i₁) (p₂ i₂)) = c (concatVec (p₁ j₁) (p₂ i₂)) :=
      congrFun (e₁.injective (hp₁E i₁ j₁ hE₁)) i₂
    have hstep₂ : c (concatVec (p₁ j₁) (p₂ i₂)) = c (concatVec (p₁ j₁) (p₂ j₂)) :=
      congrFun (e₂.injective (hp₂E i₂ j₂ hE₂)) ⟨p₁ j₁, hp₁S j₁⟩
    exact hstep₁.trans hstep₂

/--
**Finite-Power Closure for `IsFinERamsey`**: for any `N : ℕ`, if `(v, E)` is `IsFinERamsey`,
then its `N`-fold orthogonal product `(v^N, E^N)` on `Fin N → ι` is `IsFinERamsey`.

- **Intuition**: proved by induction on `N` using `IsFinERamsey.of_const` at `N = 0` and
  `IsFinERamsey.prod` + congruence reindexing at `N + 1`.
- **Necessity**: `N` must be finite; infinite-dimensional powers do not lie in
  `EuclideanSpace ℝ (Fin D)`.
-/
theorem IsFinERamsey.pi {ι : Type*} [Fintype ι] {d : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin d)} {E : ι → ι → Prop}
    (h : IsFinERamsey v E) (N : ℕ) :
    IsFinERamsey (fun w : Fin N → ι ↦ flattenVec (fun t ↦ v (w t)))
      (fun w₁ w₂ ↦ ∀ t : Fin N, E (w₁ t) (w₂ t)) := by
  induction N with
  | zero =>
    refine (IsFinERamsey.of_const (ι := Fin 0 → ι) (0 : EuclideanSpace ℝ (Fin 0))).of_congruent
      ?_ (fun _ _ _ ↦ trivial)
    refine Congruent.of_dist_eq fun w₁ w₂ ↦ ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    simp [dist_sq_flattenVec]
  | succ N ih =>
    let split : (Fin (N + 1) → ι) → (Fin N → ι) × ι :=
      fun w ↦ (fun t : Fin N ↦ w t.castSucc, w (Fin.last N))
    have hprod := (ih.prod h).comp split
    refine hprod.of_congruent ?_ ?_
    · refine Congruent.of_dist_eq fun w₁ w₂ ↦ ?_
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      simp only [Function.comp_apply, split, dist_sq_flattenVec, dist_sq_concatVec,
        Fin.sum_univ_castSucc]
    · intro w₁ w₂ hw
      exact ⟨fun t ↦ hw t.castSucc, hw (Fin.last N)⟩

end Erdos174SimplexProofs
