/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Kaehler/JacobiZariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Jacobi–Zariski sequence

For ring maps `A → B → C` with a presentation of `B` over `A`, the sequence
`H₁(NL_{B/A} ⊗_B C) → H₁(L_{C/A}) → H₁(L_{C/B}) → C ⊗_B Ω_{B/A} → Ω_{C/A} → Ω_{C/B} → 0` is exact.
Mathlib has the exactness at the last four terms; this file proves that at `H₁(L_{C/A})`.

## Main results

* `KaehlerDifferential.mapBaseChange_injective`: for `R → A → B` with `H₁(L_{B/A}) = 0`, the map
  `B ⊗_A Ω_{A/R} → Ω_{B/R}` is injective.

## Implementation notes

The exactness at `H₁(L_{C/A})` is an equality of submodules of `K/K²`, where `K` is the kernel of
the induced presentation of `C` over `A`.

## References

* [StacksProject 00S2](https://stacks.math.columbia.edu/tag/00S2)
* [StacksProject 04B2](https://stacks.math.columbia.edu/tag/04B2)
* [StacksProject 00RS](https://stacks.math.columbia.edu/tag/00RS)
-/

@[expose] public section

universe w₁ w₂ u₁ u₂ u₃

/-- Let `R → A → B` be ring maps with `H₁(L_{B/A}) = 0`, for example with `A → B` smooth. Then
`B ⊗_A Ω_{A/R} → Ω_{B/R}` is injective. -/
@[stacks 04B2, sga "6 VIII 2.6" "partial"]
theorem KaehlerDifferential.mapBaseChange_injective (R : Type*) [CommRing R]
    (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] [Subsingleton (Algebra.H1Cotangent A B)] :
    Function.Injective (KaehlerDifferential.mapBaseChange R A B) :=
  (LinearMap.injective_iff_eq_zero_of_exact
    (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B)).mpr (Subsingleton.elim _ _)
