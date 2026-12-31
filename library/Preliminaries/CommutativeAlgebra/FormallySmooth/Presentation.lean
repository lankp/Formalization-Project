/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/Presentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Formally smooth algebras and formally smooth presentations

## Main results

* `Algebra.FormallySmooth.tfae_of_surjective`: characterizations of the formal smoothness of `S`
  over `R` by a surjection `P → S` from a formally smooth `R`-algebra.

## References

* [StacksProject 031J](https://stacks.math.columbia.edu/tag/031J)
* [StacksProject 00RU](https://stacks.math.columbia.edu/tag/00RU)

## Tags

formally smooth, naive cotangent complex, Kaehler differentials, split exact sequence
-/

@[expose] public section

open scoped TensorProduct

open KaehlerDifferential

namespace DCAG.FormallySmooth.PresentationTFAE

/-- Let `R → S` be a ring map and let `P → S` be a surjection from a formally smooth `R`-algebra,
with kernel `J`. The following are equivalent:

1. `S` is formally smooth over `R`;
2. the surjection `P ⧸ J² → S` has a section of `R`-algebras;
3. the sequence `0 → J/J² → S ⊗[P] Ω[P⁄R] → Ω[S⁄R] → 0` is split exact;
4. `Ω[S⁄R]` is a projective `S`-module and `H₁(NL_{S/R}) = 0`.

See also [EGA, 0 20.4.9], [EGA, IV 17.2.3]. -/
theorem _root_.Algebra.FormallySmooth.tfae_of_surjective
    {R : Type*} {S : Type*} {P : Type*} [CommRing R] [CommRing S] [CommRing P]
    [Algebra R S] [Algebra R P] [Algebra P S] [IsScalarTower R P S]
    [Algebra.FormallySmooth R P] (hf : Function.Surjective (algebraMap P S)) :
    List.TFAE
      [ Algebra.FormallySmooth R S,
        ∃ g, (IsScalarTower.toAlgHom R P S).kerSquareLift.comp g = AlgHom.id R S,
        Function.Injective (kerCotangentToTensor R P S) ∧
          ∃ σ : Ω[S⁄R] →ₗ[S] S ⊗[P] Ω[P⁄R], mapBaseChange R P S ∘ₗ σ = LinearMap.id,
        Module.Projective S Ω[S⁄R] ∧ Subsingleton (Algebra.H1Cotangent R S) ] := by
  tfae_have 1 ↔ 2 :=
    Algebra.FormallySmooth.iff_split_surjection (IsScalarTower.toAlgHom R P S) hf
  tfae_have 1 ↔ 4 := Algebra.formallySmooth_iff R S
  tfae_have 4 ↔ 3 := by
    rw [and_comm, Algebra.FormallySmooth.kerCotangentToTensor_injective_iff hf,
      Module.Projective.iff_split_of_projective (mapBaseChange R P S)
        (mapBaseChange_surjective R P S hf)]
  tfae_finish

end DCAG.FormallySmooth.PresentationTFAE
