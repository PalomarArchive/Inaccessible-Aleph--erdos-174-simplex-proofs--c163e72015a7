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

public import Erdos174SimplexProofs.RamseyClosure

/-!
# Kříž's Orbit-Gluing Lemma and Regular $2^t$-Gonal Tori

This module proves that every regular $2^t$-gon (of any radius `r ≥ 0`) and every finite
Cartesian product of regular $2^t$-gons (a $2^t$-regular polygonal torus) satisfies
`IsFinERamsey ... (fun _ _ ↦ True)`.

Rather than formalising Kříž's full solvable-group machinery or Frankl–Rödl's forbidden
intersection theorem, we isolate **Kříž's Single-Pair Gluing Lemma**: given an `IsFinERamsey`
configuration `(v, E)` and an `E`-preserving isometry `τ` that swaps two `E`-classes `[a]_E` and
`[b]_E`, the $(k + 1)$-fold power of `v / √2` plus the pigeonhole principle merges `[a]_E` and
`[b]_E` into a single monochromatic class. Iterating this along the subgroup chain
`{0} ⊂ 2^{t-1}ℤ/2^tℤ ⊂ ⋯ ⊂ ℤ/2^tℤ` proves that every regular $2^t$-gon is Ramsey.

## Main definitions and results

* `glueRel`: merges the `E`-classes of `a` and `b`.
* `IsFinERamsey.glue`: Kříž's single-pair gluing lemma.
* `regPoly`, `regPolyTorus`: regular $m$-gon and $m$-regular polygonal torus.
* `isFinERamsey_regPoly_pow_two`: every regular $2^t$-gon (`r ≥ 0`) is totally `IsFinERamsey`.
* `isFinERamsey_regPolyTorus_pow_two`: every finite product of regular $2^t$-gons is totally
  `IsFinERamsey`.
-/

@[expose] public section

namespace Erdos174SimplexProofs

/-- The relation obtained from `E` by merging the `E`-class of `a` with the `E`-class of `b`. -/
def glueRel {ι : Type*} (E : ι → ι → Prop) (a b : ι) (i j : ι) : Prop :=
  E i j ∨ (E i a ∧ E j b) ∨ (E i b ∧ E j a)

/--
**Kříž's Single-Pair Gluing Lemma**: if `(v, E)` is `IsFinERamsey`, `E` is an equivalence
relation, and `τ : ι → ι` is an isometry of `v` that preserves `E` and swaps the `E`-classes of
`a` and `b`, then `(v, glueRel E a b)` is `IsFinERamsey`.

- **Intuition**: scale `v` by `1 / √2` and take the `(k + 1)`-fold orthogonal power `(v/√2)^{k+1}`,
  which is `E^{k+1}`-Ramsey by `IsFinERamsey.smul` and `IsFinERamsey.pi`. Among the `k + 1` words
  `w_r` having `a` at coordinate `r` and `b` elsewhere, two distinct indices `r ≠ s` receive the
  same colour by the pigeonhole principle. The embedding `φ i` placing `i` at slot `r`, `τ i` at
  slot `s`, and `b` elsewhere is an exact isometry (`1/2 + 1/2 = 1`), preserves every `E`-class,
  and sends `[a]_E` to the class of `w_r` and `[b]_E` to the class of `w_s`, forcing them to share
  a colour.
- **Necessity of hypotheses**:
  - Without `Congruent v (v ∘ τ)`, the diagonal embedding `φ` fails to preserve distances.
  - Without `E (τ a) b ∧ E (τ b) a`, `φ a` and `φ b` fail to land in the `E^{k+1}`-classes of
    `w_r` and `w_s` (for example, `τ = id` cannot glue two distinct classes).
  - Without `∀ i j, E i j → E (τ i) (τ j)`, an `E`-class could split across multiple colours
    at coordinate `s`.
-/
theorem IsFinERamsey.glue {ι : Type*} [Fintype ι] {d : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin d)} {E : ι → ι → Prop}
    (h : IsFinERamsey v E) (hEquiv : Equivalence E)
    {τ : ι → ι} (hτ_cong : Congruent v (v ∘ τ))
    (hτ_E : ∀ i j, E i j → E (τ i) (τ j))
    {a b : ι} (hab : E (τ a) b) (hba : E (τ b) a) :
    IsFinERamsey v (glueRel E a b) := by
  classical
  intro k hk
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs : 0 ≤ s := by positivity
  have hs_sq : s ^ 2 = 1 / 2 := by
    simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  let v' : ι → EuclideanSpace ℝ (Fin d) := fun i ↦ s • v i
  have hpow := (h.smul hs).pi (k + 1)
  obtain ⟨D, S, hS⟩ := hpow k hk
  refine ⟨D, S, fun c ↦ ?_⟩
  obtain ⟨P, hPS, hPcong, hPE⟩ := hS c
  let w : Fin (k + 1) → Fin (k + 1) → ι := fun r t ↦ if t = r then a else b
  have hcard : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
  obtain ⟨r, s_idx, hrs, hcolor⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (k + 1) ↦ c (P (w r))) hcard
  let φ : ι → Fin (k + 1) → ι :=
    fun i t ↦ if t = r then i else if t = s_idx then τ i else b
  refine ⟨fun i ↦ P (φ i), fun i ↦ hPS (φ i), ?_, ?_⟩
  · have hcong_φ : Congruent v (fun i ↦ flattenVec fun t ↦ v' (φ i t)) := by
      refine Congruent.of_dist_eq fun i j ↦ ?_
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_sq_flattenVec]
      have hsr : s_idx ∈ Finset.univ.erase r :=
        Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s_idx⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        ← Finset.add_sum_erase _ _ hsr]
      have hrest :
          ∑ t ∈ (Finset.univ.erase r).erase s_idx, dist (v' (φ i t)) (v' (φ j t)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hts : t ≠ s_idx := (Finset.mem_erase.mp ht).1
        have htr : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [φ, htr, hts]
      rw [hrest, add_zero]
      have h1 : dist (v' (φ i r)) (v' (φ j r)) ^ 2 = (1 / 2) * dist (v i) (v j) ^ 2 := by
        simp only [φ, ite_true, v', dist_smul₀, Real.norm_of_nonneg hs, mul_pow, hs_sq]
      have h2 : dist (v' (φ i s_idx)) (v' (φ j s_idx)) ^ 2 = (1 / 2) * dist (v i) (v j) ^ 2 := by
        simp only [φ, hrs.symm, ite_false, ite_true, v', dist_smul₀, Real.norm_of_nonneg hs,
          mul_pow, hs_sq]
        have hτij : dist (v (τ i)) (v (τ j)) = dist (v i) (v j) := (hτ_cong.dist_eq i j).symm
        rw [hτij]
      rw [h1, h2]
      ring
    exact hcong_φ.trans (hPcong.index_map φ)
  · have hφ_a : ∀ i, E i a → c (P (φ i)) = c (P (w r)) := by
      intro i hia
      refine hPE (φ i) (w r) fun t ↦ ?_
      by_cases htr : t = r
      · simpa [φ, w, htr] using hia
      · by_cases hts : t = s_idx
        · simpa [φ, w, htr, hts, hrs.symm] using hEquiv.trans (hτ_E i a hia) hab
        · simpa [φ, w, htr, hts] using hEquiv.refl b
    have hφ_b : ∀ i, E i b → c (P (φ i)) = c (P (w s_idx)) := by
      intro i hib
      refine hPE (φ i) (w s_idx) fun t ↦ ?_
      by_cases htr : t = r
      · simpa [φ, w, htr, hrs] using hib
      · by_cases hts : t = s_idx
        · simpa [φ, w, htr, hts, hrs.symm] using hEquiv.trans (hτ_E i b hib) hba
        · simpa [φ, w, htr, hts] using hEquiv.refl b
    intro i j hij
    rcases hij with hEij | ⟨hia, hjb⟩ | ⟨hib, hja⟩
    · refine hPE (φ i) (φ j) fun t ↦ ?_
      by_cases htr : t = r
      · simpa [φ, htr] using hEij
      · by_cases hts : t = s_idx
        · simpa [φ, htr, hts, hrs.symm] using hτ_E i j hEij
        · simpa [φ, htr, hts] using hEquiv.refl b
    · rw [hφ_a i hia, hφ_b j hjb, hcolor]
    · rw [hφ_b i hib, hφ_a j hja, hcolor]

/-- The vertices of a regular `m`-gon of circumradius `r` in `ℝ²`. -/
noncomputable def regPoly (m : ℕ) (r : ℝ) : Fin m → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ !₂[r * Real.cos (2 * Real.pi * (j : ℝ) / (m : ℝ)),
    r * Real.sin (2 * Real.pi * (j : ℝ) / (m : ℝ))]

/--
Exact chord-length-squared formula for a regular `m`-gon:
`dist (regPoly m r i) (regPoly m r j) ^ 2 = 4 * r ^ 2 * sin (π * (i - j) / m) ^ 2`.

- **Intuition**: expanding `(cos α - cos β)² + (sin α - sin β)²` into
  `2 - 2 cos(α - β) = 4 sin²((α - β)/2)` gives the exact Euclidean squared chord length.
- **Necessity**: holds for all `r : ℝ` and `m : ℕ` (including `r = 0` or `m = 0`, where both sides
  evaluate to `0`).
-/
lemma dist_sq_regPoly (m : ℕ) (r : ℝ) (i j : Fin m) :
    dist (regPoly m r i) (regPoly m r j) ^ 2 =
      4 * r ^ 2 * Real.sin (Real.pi * ((i : ℝ) - (j : ℝ)) / (m : ℝ)) ^ 2 := by
  let θ₁ : ℝ := 2 * Real.pi * (i : ℝ) / (m : ℝ)
  let θ₂ : ℝ := 2 * Real.pi * (j : ℝ) / (m : ℝ)
  let φ : ℝ := Real.pi * ((i : ℝ) - (j : ℝ)) / (m : ℝ)
  have hdiff : θ₁ - θ₂ = 2 * φ := by
    simp only [θ₁, θ₂, φ]
    ring
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [regPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
  change (r * Real.cos θ₁ - r * Real.cos θ₂) ^ 2 + (r * Real.sin θ₁ - r * Real.sin θ₂) ^ 2 =
    4 * r ^ 2 * Real.sin φ ^ 2
  have h1 : Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₁
  have h2 : Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₂
  have h3 : Real.cos (θ₁ - θ₂) = Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ :=
    Real.cos_sub θ₁ θ₂
  have h4 : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := Real.cos_two_mul' φ
  have h5 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  rw [hdiff, h4] at h3
  nlinarith

/--
Cyclic rotation `j ↦ (j + q) % m` is a self-congruence of the regular `m`-gon `regPoly m r`.

- **Intuition**: shifting indices modulo `m` changes angles by a multiple of `2π` plus a constant
  rotation `2πq/m`, leaving `sin²(π(i - j)/m)` invariant.
- **Necessity**: requires `0 < m` so `(j + q) % m < m` is well-typed in `Fin m` (captured via
  `[NeZero m]`, or directly `m > 0`).
-/
lemma congruent_regPoly_shift {m : ℕ} (hm : 0 < m) (r : ℝ) (q : ℕ) :
    Congruent (regPoly m r)
      (fun j : Fin m ↦ regPoly m r ⟨(j.val + q) % m, Nat.mod_lt _ hm⟩) := by
  have hsin_sq : ∀ (x : ℝ) (z : ℤ), Real.sin (x + (z : ℝ) * Real.pi) ^ 2 = Real.sin x ^ 2 := by
    intro x z
    rw [Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, mul_pow]
    have hcos_sq : Real.cos ((z : ℝ) * Real.pi) ^ 2 = 1 := by
      have h1 := Real.sin_sq_add_cos_sq ((z : ℝ) * Real.pi)
      rw [Real.sin_int_mul_pi] at h1
      linarith
    rw [hcos_sq, mul_one]
  refine Congruent.of_dist_eq fun i j ↦ ?_
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_regPoly, dist_sq_regPoly]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let z : ℤ := (((j.val + q) / m : ℕ) : ℤ) - (((i.val + q) / m : ℕ) : ℤ)
  have hmod_i : (((i.val + q) % m : ℕ) : ℝ) + (m : ℝ) * (((i.val + q) / m : ℕ) : ℝ) =
      (i.val : ℝ) + (q : ℝ) := by
    exact_mod_cast Nat.mod_add_div (i.val + q) m
  have hmod_j : (((j.val + q) % m : ℕ) : ℝ) + (m : ℝ) * (((j.val + q) / m : ℕ) : ℝ) =
      (j.val : ℝ) + (q : ℝ) := by
    exact_mod_cast Nat.mod_add_div (j.val + q) m
  have hang :
      Real.pi * ((((i.val + q) % m : ℕ) : ℝ) - (((j.val + q) % m : ℕ) : ℝ)) / (m : ℝ) =
        Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (m : ℝ) + (z : ℝ) * Real.pi := by
    have hdiff :
        (((i.val + q) % m : ℕ) : ℝ) - (((j.val + q) % m : ℕ) : ℝ) =
          (i.val : ℝ) - (j.val : ℝ) + (z : ℝ) * (m : ℝ) := by
      simp only [z, Int.cast_sub, Int.cast_natCast]
      linarith
    rw [hdiff]
    field_simp [hm_ne]
  rw [hang, hsin_sq]

/--
Every regular $2^t$-gon of radius `r ≥ 0` is totally `IsFinERamsey`.

- **Intuition**: proceed by outer induction on `s ≤ t` for the congruence relation
  `E_s(i, j) ↔ i ≡ j (mod 2^{t - s})`. At `s = 0`, `E_0` is equality (`IsFinERamsey.of_eq`).
  Going from `s` to `s + 1` with `q = 2^{t - s - 1}`, run an inner induction on `u ≤ q` merging
  the pairs `(u, u + q)` via `IsFinERamsey.glue` with the rotation `τ(i) = (i + q) % 2^t`.
  At `s = t`, `2^0 = 1`, so `E_t` is the total relation `fun _ _ ↦ True`.
- **Necessity**: `r ≥ 0` is convenient for non-negative radii; for `r = 0` the polygon collapses
  to `{0}` and holds trivially by `IsFinERamsey.of_const`.
-/
theorem isFinERamsey_regPoly_pow_two (t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IsFinERamsey (regPoly (2 ^ t) r) (fun _ _ ↦ True) := by
  have _ := hr
  have h2t_pos : 0 < 2 ^ t := by positivity
  have hstep : ∀ s : ℕ, s ≤ t →
      IsFinERamsey (regPoly (2 ^ t) r)
        (fun i j : Fin (2 ^ t) ↦ i.val % 2 ^ (t - s) = j.val % 2 ^ (t - s)) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine (IsFinERamsey.of_eq (regPoly (2 ^ t) r)).of_congruent (Congruent.refl _) ?_
      intro i j hij
      simp only [Nat.sub_zero] at hij
      rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hij
      exact Fin.ext hij
    | succ s ih =>
      intro hs1
      have hs : s ≤ t := Nat.le_of_succ_le hs1
      let q : ℕ := 2 ^ (t - (s + 1))
      have hq_pos : 0 < q := by positivity
      have h2q : 2 ^ (t - s) = 2 * q := by
        have hexp : t - s = (t - (s + 1)) + 1 := by omega
        rw [hexp, pow_succ, mul_comm]
      have h2q_dvd : 2 * q ∣ 2 ^ t := by
        rw [← h2q]
        exact Nat.pow_dvd_pow 2 (Nat.sub_le t s)
      have hq_dvd_2q : q ∣ 2 * q := dvd_mul_left q 2
      have hq_dvd : q ∣ 2 ^ t := dvd_trans hq_dvd_2q h2q_dvd
      have h2q_le : 2 * q ≤ 2 ^ t := Nat.le_of_dvd h2t_pos h2q_dvd
      let E_step : ℕ → Fin (2 ^ t) → Fin (2 ^ t) → Prop :=
        fun u i j ↦ i.val % (2 * q) = j.val % (2 * q) ∨ (i.val % q < u ∧ i.val % q = j.val % q)
      let τ : Fin (2 ^ t) → Fin (2 ^ t) :=
        fun i ↦ ⟨(i.val + q) % 2 ^ t, Nat.mod_lt _ h2t_pos⟩
      have hτ_cong : Congruent (regPoly (2 ^ t) r) (regPoly (2 ^ t) r ∘ τ) :=
        congruent_regPoly_shift h2t_pos r q
      have hτ_mod2q : ∀ i : Fin (2 ^ t), (τ i).val % (2 * q) = (i.val + q) % (2 * q) :=
        fun i ↦ Nat.mod_mod_of_dvd (i.val + q) h2q_dvd
      have hτ_modq : ∀ i : Fin (2 ^ t), (τ i).val % q = i.val % q := fun i ↦ by
        rw [Nat.mod_mod_of_dvd (i.val + q) hq_dvd, Nat.add_mod_right]
      have hmod2q_to_modq : ∀ n : ℕ, n % (2 * q) % q = n % q :=
        fun n ↦ Nat.mod_mod_of_dvd n hq_dvd_2q
      have hinner : ∀ u : ℕ, u ≤ q → IsFinERamsey (regPoly (2 ^ t) r) (E_step u) := by
        intro u
        induction u with
        | zero =>
          intro _
          refine (ih hs).of_congruent (Congruent.refl _) ?_
          intro i j hij
          rw [h2q]
          rcases hij with h1 | ⟨h2, _⟩
          · exact h1
          · omega
        | succ u ihu =>
          intro hu1
          have hu_le : u ≤ q := Nat.le_of_succ_le hu1
          have hEquiv : Equivalence (E_step u) :=
            { refl := fun _ ↦ Or.inl rfl
              symm := fun {i j} hij ↦ by
                rcases hij with h1 | ⟨h2, h3⟩
                · exact Or.inl h1.symm
                · exact Or.inr ⟨h3 ▸ h2, h3.symm⟩
              trans := fun {i j l} hij hjl ↦ by
                rcases hij with h1 | ⟨h1, h2⟩ <;> rcases hjl with h3 | ⟨h3, h4⟩
                · exact Or.inl (h1.trans h3)
                · have hiq : i.val % q = j.val % q := by
                    rw [← hmod2q_to_modq i.val, ← hmod2q_to_modq j.val, h1]
                  exact Or.inr ⟨hiq.symm ▸ h3, hiq.trans h4⟩
                · have hjq : j.val % q = l.val % q := by
                    rw [← hmod2q_to_modq j.val, ← hmod2q_to_modq l.val, h3]
                  exact Or.inr ⟨h1, h2.trans hjq⟩
                · exact Or.inr ⟨h1, h2.trans h4⟩ }
          have hτ_E : ∀ i j, E_step u i j → E_step u (τ i) (τ j) := by
            intro i j hij
            rcases hij with h1 | ⟨h1, h2⟩
            · refine Or.inl ?_
              rw [hτ_mod2q, hτ_mod2q, Nat.add_mod, h1, ← Nat.add_mod]
            · refine Or.inr ?_
              rw [hτ_modq, hτ_modq]
              exact ⟨h1, h2⟩
          let a : Fin (2 ^ t) := ⟨u, by omega⟩
          let b : Fin (2 ^ t) := ⟨u + q, by omega⟩
          have hab : E_step u (τ a) b := Or.inl (by simp [hτ_mod2q, a, b])
          have hba : E_step u (τ b) a := Or.inl (by
            rw [hτ_mod2q]
            change (u + q + q) % (2 * q) = u % (2 * q)
            have hadd : u + q + q = u + 2 * q := by omega
            rw [hadd, Nat.add_mod_right])
          have hglued := (ihu hu_le).glue hEquiv hτ_cong hτ_E hab hba
          refine hglued.of_congruent (Congruent.refl _) ?_
          intro i j hij
          rcases hij with h1 | ⟨h1, h2⟩
          · exact Or.inl (Or.inl h1)
          · by_cases hlt : i.val % q < u
            · exact Or.inl (Or.inr ⟨hlt, h2⟩)
            · have hiq : i.val % q = u := by omega
              have hjq : j.val % q = u := by omega
              have hdiv_cases : ∀ n : ℕ, n % q = u →
                  n % (2 * q) = u ∨ n % (2 * q) = u + q := by
                intro n hn
                have hlt2q : n % (2 * q) < 2 * q := Nat.mod_lt n (by omega)
                have hrem : (n % (2 * q)) % q = u := by
                  rw [hmod2q_to_modq, hn]
                by_cases hcmp : n % (2 * q) < q
                · left
                  rwa [Nat.mod_eq_of_lt hcmp] at hrem
                · right
                  have hsub : n % (2 * q) - q < q := by omega
                  have hrem2 : (n % (2 * q) - q) % q = u := by
                    have hmod_eq : (n % (2 * q) - q + q) % q = (n % (2 * q) - q) % q :=
                      Nat.add_mod_right _ q
                    have hrec : n % (2 * q) - q + q = n % (2 * q) := by omega
                    rw [hrec] at hmod_eq
                    rw [← hmod_eq, hrem]
                  rw [Nat.mod_eq_of_lt hsub] at hrem2
                  omega
              have ha_mod : a.val % (2 * q) = u :=
                show u % (2 * q) = u from Nat.mod_eq_of_lt (by omega)
              have hb_mod : b.val % (2 * q) = u + q :=
                show (u + q) % (2 * q) = u + q from Nat.mod_eq_of_lt (by omega)
              rcases hdiv_cases i.val hiq with hi1 | hi2 <;>
                rcases hdiv_cases j.val hjq with hj1 | hj2
              · exact Or.inl (Or.inl (hi1.trans hj1.symm))
              · exact Or.inr (Or.inl ⟨Or.inl (hi1.trans ha_mod.symm),
                  Or.inl (hj2.trans hb_mod.symm)⟩)
              · exact Or.inr (Or.inr ⟨Or.inl (hi2.trans hb_mod.symm),
                  Or.inl (hj1.trans ha_mod.symm)⟩)
              · exact Or.inl (Or.inl (hi2.trans hj2.symm))
      refine (hinner q le_rfl).of_congruent (Congruent.refl _) ?_
      intro i j hij
      exact Or.inr ⟨Nat.mod_lt i.val hq_pos, hij⟩
  refine (hstep t le_rfl).of_congruent (Congruent.refl _) ?_
  intro i j _
  simp [Nat.mod_one]

/-- An `m`-regular polygonal torus: orthogonal product of `L` regular `m`-gons with radii `r`. -/
noncomputable def regPolyTorus (m : ℕ) {L : ℕ} (r : Fin L → ℝ) :
    (Fin L → Fin m) → EuclideanSpace ℝ (Fin (L * 2)) :=
  fun w ↦ flattenVec (fun t ↦ regPoly m (r t) (w t))

/--
Squared distance in `regPolyTorus m r` is the sum of the `L` component squared chord lengths.

- **Intuition**: immediate specialisation of `dist_sq_flattenVec` to `regPoly m (r t)`.
- **Necessity**: none beyond the definition of `regPolyTorus`.
-/
lemma dist_sq_regPolyTorus (m : ℕ) {L : ℕ} (r : Fin L → ℝ) (w₁ w₂ : Fin L → Fin m) :
    dist (regPolyTorus m r w₁) (regPolyTorus m r w₂) ^ 2 =
      ∑ t : Fin L, dist (regPoly m (r t) (w₁ t)) (regPoly m (r t) (w₂ t)) ^ 2 :=
  dist_sq_flattenVec (fun t ↦ regPoly m (r t) (w₁ t)) (fun t ↦ regPoly m (r t) (w₂ t))

/--
Every $2^t$-regular polygonal torus with non-negative radii is totally `IsFinERamsey`.

- **Intuition**: by induction on the number of factors `L`, using `IsFinERamsey.of_const` at
  `L = 0` and `IsFinERamsey.prod` combined with `isFinERamsey_regPoly_pow_two` at `L + 1`.
- **Necessity**: `∀ j, 0 ≤ r j` ensures each component polygon satisfies the radius hypothesis
  of `isFinERamsey_regPoly_pow_two`.
-/
theorem isFinERamsey_regPolyTorus_pow_two (t : ℕ) {L : ℕ} {r : Fin L → ℝ}
    (hr : ∀ j : Fin L, 0 ≤ r j) :
    IsFinERamsey (regPolyTorus (2 ^ t) r) (fun _ _ ↦ True) := by
  induction L with
  | zero =>
    refine (IsFinERamsey.of_const (ι := Fin 0 → Fin (2 ^ t))
      (0 : EuclideanSpace ℝ (Fin 0))).of_congruent ?_ (fun _ _ _ ↦ trivial)
    refine Congruent.of_dist_eq fun w₁ w₂ ↦ ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_sq_regPolyTorus]
    simp
  | succ L ih =>
    have hinit : IsFinERamsey (regPolyTorus (2 ^ t) fun j : Fin L ↦ r j.castSucc)
        (fun _ _ ↦ True) :=
      ih fun j ↦ hr j.castSucc
    have hlast : IsFinERamsey (regPoly (2 ^ t) (r (Fin.last L))) (fun _ _ ↦ True) :=
      isFinERamsey_regPoly_pow_two t (hr (Fin.last L))
    let split : (Fin (L + 1) → Fin (2 ^ t)) → (Fin L → Fin (2 ^ t)) × Fin (2 ^ t) :=
      fun w ↦ (fun j : Fin L ↦ w j.castSucc, w (Fin.last L))
    have hprod := (hinit.prod hlast).comp split
    refine hprod.of_congruent ?_ (fun _ _ _ ↦ ⟨trivial, trivial⟩)
    refine Congruent.of_dist_eq fun w₁ w₂ ↦ ?_
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    simp only [Function.comp_apply, split, dist_sq_regPolyTorus, dist_sq_concatVec,
      Fin.sum_univ_castSucc]

end Erdos174SimplexProofs
