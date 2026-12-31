/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentFrom/AffineAvatar.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineEssentialSurjectivity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeOpenImmersion

/-!
# Pseudo-coherent objects on an affine scheme

Every pseudo-coherent object of `D(𝒪_{Spec A})` is associated with a pseudo-coherent object of
`D(A)`.

## Main results

* `AlgebraicGeometry.RingedSpace.exists_isPseudoCoherent_iso_mapDerivedCategory_tilde`

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08E5](https://stacks.math.columbia.edu/tag/08E5)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

/-- A pseudo-coherent object of `D(𝒪_{Spec A})` is associated with an object of `D(A)`. -/
private theorem exists_iso_mapDerivedCategory_tilde_of_isPseudoCoherent (A : CommRingCat.{u})
    (E : DerivedCategory (OXMod.{u, u} (Spec A).toRingedSpace))
    (hE : IsPseudoCoherent (X := (Spec A).toRingedSpace) E) :
    ∃ M : DerivedCategory (ModuleCat.{u} A),
      Nonempty ((tilde.functor A).mapDerivedCategory.obj M ≅ E) := by
  have hqc : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor (Spec A).Modules n).obj E).IsQuasicoherent :=
    isQuasicoherentDerived_of_isPseudoCoherent (Spec A) E hE
  exact exists_iso_tilde_mapDerivedCategory A E hqc

/-- If `M̃ ≅ E` and `E` is pseudo-coherent, then so is `M̃`. -/
private theorem isPseudoCoherent_mapDerivedCategory_tilde_of_iso (A : CommRingCat.{u})
    (E : DerivedCategory (OXMod.{u, u} (Spec A).toRingedSpace))
    (hE : IsPseudoCoherent (X := (Spec A).toRingedSpace) E)
    (M : DerivedCategory (ModuleCat.{u} A))
    (e : (tilde.functor A).mapDerivedCategory.obj M ≅ E) :
    IsPseudoCoherent (X := (Spec A).toRingedSpace)
      ((tilde.functor A).mapDerivedCategory.obj M) :=
  hE.of_iso e.symm

/-- Every pseudo-coherent object of `D(𝒪_{Spec A})` is associated with a pseudo-coherent object of
`D(A)`. -/
public theorem exists_isPseudoCoherent_iso_mapDerivedCategory_tilde (A : CommRingCat.{u})
    (E : DerivedCategory (OXMod.{u, u} (Spec A).toRingedSpace))
    (hE : IsPseudoCoherent (X := (Spec A).toRingedSpace) E) :
    ∃ M : DerivedCategory (ModuleCat.{u} A),
      DCAG.PseudoCoherence.IsPseudoCoherent M ∧
        Nonempty ((tilde.functor A).mapDerivedCategory.obj M ≅ E) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_mapDerivedCategory_tilde_of_isPseudoCoherent A E hE
  exact ⟨M, (isPseudoCoherent_derivedTilde_iff A M).mp
    (isPseudoCoherent_mapDerivedCategory_tilde_of_iso A E hE M e), ⟨e⟩⟩

end AlgebraicGeometry.RingedSpace

end
