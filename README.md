# Formal Proof for Erdős Problem 174: Simplices are Ramsey (Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalisation of the Frankl–Rödl simplex
theorem for [Erdős Problem 174](https://www.erdosproblems.com/174), structured as a Palomar
Challenge/Solution pair depending only on canonical Mathlib (`v4.36.0`), with `Erdos174.IsRamsey`
and `Erdos174.erdos_174.variants.simplex` copied verbatim from
`FormalConjectures/ErdosProblems/174.lean` (`e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Proof Architecture

Rather than formalising Frankl–Rödl's original 1987 forbidden-intersection machinery, the proof
follows **Karamanlis (2022)** (*Simplices and Regular Polygonal Tori in Euclidean Ramsey Theory*,
`arXiv:2105.07689`) specialised to power-of-two polygons combined with a self-contained
finite-witness version of **Kříž's (1991)** single-pair orbit-gluing theorem:

1. `Erdos174SimplexProofs/RamseyClosure.lean`: finite-witness $E$-Ramsey (`IsFinERamsey`)
   definition, `Eq` base case, congruence/pullback/dilation invariance, binary product closure,
   and finite `Fin N` power closure (no compactness needed).
2. `Erdos174SimplexProofs/SimplexGram.lean`: `AffineIndependent → A.Finite`, positive-definiteness
   of Gram matrices, spectral quadratic lower bound, spectral realization of PSD matrices, and the
   regular-expansion lemma (Karamanlis Lemma 3.8).
3. `Erdos174SimplexProofs/RegularPolygonRamsey.lean`: Kříž's single-pair gluing lemma
   (`IsFinERamsey.glue`), exact regular polygon chord-length formula, cyclic shift congruence,
   and double-induction proof that every $2^t$-regular polygon and $2^t$-regular polygonal torus
   is totally `IsFinERamsey`.
4. `Erdos174SimplexProofs/SimplexEmbed.lean`: unified collapsed regular-simplex embedding,
   almost-regular distance-matrix embedding (Frankl–Pach–Reiher–Rödl / Karamanlis Lemma 3.2),
   1D and $k$-D arc $\delta$-approximation, and isometric embedding of every non-degenerate
   simplex into a $2^t$-regular polygonal torus.
5. `Erdos174SimplexProofs/Simplex/Challenge.lean` & `Solution.lean`: verbatim Palomar
   Challenge/Solution pair proving `Erdos174.erdos_174.variants.simplex`.

## Entry

- **Every non-degenerate simplex is Ramsey (`Erdos174.erdos_174.variants.simplex`)**:
  - Challenge: `Erdos174SimplexProofs/Simplex/Challenge.lean`
  - Solution: `Erdos174SimplexProofs/Simplex/Solution.lean`
  - Comparator config: `Erdos174SimplexProofs/Simplex/comparator.json`
  - Metadata: `Erdos174SimplexProofs/Simplex/formalization.yaml`

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

`Erdos174.erdos_174.variants.simplex` depends only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
