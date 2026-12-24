/-
Copyright 2026 The Formal Conjectures Authors.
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

public import Erdos174SimplexProofs.SimplexEmbed

/-!
# Solution: Erdős Problem 174, Every Non-Degenerate Simplex is Ramsey

Proves `Erdos174.erdos_174.variants.simplex` (originally proved by Frankl–Rödl 1990) via
Karamanlis's isometric embedding of every non-degenerate simplex into a $2^t$-regular polygonal
torus (`Erdos174SimplexProofs.exists_simplex_embed_regPolyTorus`) combined with Kříž's
single-pair orbit-gluing proof that every $2^t$-regular polygonal torus is Ramsey
(`Erdos174SimplexProofs.isFinERamsey_regPolyTorus_pow_two`).
-/

@[expose] public section

namespace Erdos174

/-- A finite set `A ⊆ ℝⁿ` is Ramsey if for every number `k ≥ 1` of colours there is a
dimension `d` such that every colouring of `ℝᵈ` with `k` colours has a monochromatic copy of
`A`. A copy of `A` is the image of a map `p : A → ℝᵈ` that preserves all distances. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i

/--
Sets known to be Ramsey include non-degenerate simplices [FrRo90].

A non-degenerate simplex is a set of affinely independent points.

- **Intuition**: `hA` forces `A` to be finite (`finite_of_affineIndependent`). If `A = ∅`,
  dimension `0` works vacuously. Otherwise `|A| = m + 1 ≥ 1`; reindexing `A ≃ Fin (m + 1)` gives
  an affinely independent family `y : Fin (m + 1) → ℝ^n`. By Karamanlis's theorem
  (`exists_simplex_embed_regPolyTorus`), `y` embeds isometrically into a $2^t$-regular polygonal
  torus, which is totally `IsFinERamsey` by Kříž's orbit-gluing theorem
  (`isFinERamsey_regPolyTorus_pow_two`). Pulling back gives a monochromatic congruent copy of `A`
  for every finite colouring.
- **Necessity**: affine independence cannot be dropped unconditionally — by [EGMRSS73], every
  Ramsey set must lie on a sphere, so three collinear points (affinely dependent) are not Ramsey.
-/
theorem erdos_174.variants.simplex {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : AffineIndependent ℝ (Subtype.val : A → EuclideanSpace ℝ (Fin n))) :
    IsRamsey A := by
  have hfin : A.Finite := Erdos174SimplexProofs.finite_of_affineIndependent A hA
  refine ⟨hfin, fun k hk ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, fun _ ↦ ⟨fun a ↦ (Set.notMem_empty a.1 a.2).elim, ?_, ⟨0, by omega⟩,
      fun a ↦ (Set.notMem_empty a.1 a.2).elim⟩⟩
    exact Congruent.of_dist_eq fun a ↦ (Set.notMem_empty a.1 a.2).elim
  · let _ : Fintype A := hfin.fintype
    have _ : Nonempty A := hne.to_subtype
    have hcard_pos : 0 < Fintype.card A := Fintype.card_pos
    let m : ℕ := Fintype.card A - 1
    have hcard_eq : Fintype.card A = m + 1 := by omega
    let e : A ≃ Fin (m + 1) := (Fintype.equivFin A).trans (finCongr hcard_eq)
    let y : Fin (m + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ (e.symm i).1
    have hy : AffineIndependent ℝ y := hA.comp_embedding e.symm.toEmbedding
    obtain ⟨t, L, r, code, hr, hcong⟩ :=
      Erdos174SimplexProofs.exists_simplex_embed_regPolyTorus hy
    have htorus := Erdos174SimplexProofs.isFinERamsey_regPolyTorus_pow_two t hr
    have hy_ramsey : Erdos174SimplexProofs.IsFinERamsey y (fun _ _ ↦ True) :=
      (htorus.comp code).of_congruent hcong (fun _ _ _ ↦ trivial)
    obtain ⟨D, _, hD⟩ := hy_ramsey k hk
    refine ⟨D, fun c ↦ ?_⟩
    obtain ⟨p, _, hp_cong, hp_mono⟩ := hD c
    refine ⟨fun a ↦ p (e a), ?_, c (p 0), fun a ↦ hp_mono (e a) 0 trivial⟩
    have hval : (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) = y ∘ e := by
      funext a
      simp [y]
    rw [hval]
    exact hp_cong.index_map e

end Erdos174
