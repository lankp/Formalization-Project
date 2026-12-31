/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorAmplitudeOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeAffineTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom

/-!
# Tor amplitude over the base and open immersions of the base

Tor amplitude over the base is unchanged when the morphism to the base is composed with an open
immersion, since the condition is on stalks. The file also states [Stacks, Tag 08E7] for objects: an
object of `D(R)` is pseudo-coherent if and only if the associated object on `Spec R` is.

## Main results

* `AlgebraicGeometry.hasTorAmplitudeOver_comp_iff_of_isOpenImmersion`: Tor amplitude over the
  base is unchanged by composing the base morphism with an open immersion of the target.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherent_derivedTilde_iff`: [Stacks, Tag 08E7] for an
  object of `D(R)` and its derived sheafification on `Spec R`.

## References

* [Stacks, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks, Tag 0DHY](https://stacks.math.columbia.edu/tag/0DHY)
* [Stacks, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks, Tag 064Q](https://stacks.math.columbia.edu/tag/064Q)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.TorAmplitude

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-! ### Changing the base along an open immersion -/

/-- Tor amplitude over the base is unchanged when the morphism to the base is composed with an open
immersion. -/
public theorem hasTorAmplitudeOver_comp_iff_of_isOpenImmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (d : Y ⟶ Z) [IsOpenImmersion d] (E : DerivedCategory X.Modules) (a b : ℤ) :
    HasTorAmplitudeOver (f ≫ d) E a b ↔ HasTorAmplitudeOver f E a b := by
  have key : ∀ (K : CochainComplex X.Modules ℤ) (x : X),
      HasTorAmplitudeCanonicalLift.{u, u, u}
          (DerivedCategory.Q.obj (relativeStalkComplex (f ≫ d) K x)) a b ↔
        HasTorAmplitudeCanonicalLift.{u, u, u}
          (DerivedCategory.Q.obj (relativeStalkComplex f K x)) a b := fun K x ↦
    hasTorAmplitudeCanonicalLift_restrictScalars_comp_iff (f.stalkMap x).hom
      (d.stalkMap (f.base x)).hom ((f ≫ d).stalkMap x).hom
      (stalkRingEquivOfIsOpenImmersion d (f.base x)) rfl
      (DCAG.ModuleSkyscraper.stalkMap_hom_comp f d x) _ a b
  exact ⟨fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun x ↦ (key K x).1 (h x)⟩,
    fun ⟨K, hK, h⟩ ↦ ⟨K, hK, fun x ↦ (key K x).2 (h x)⟩⟩

/-! ### [Stacks, Tag 08E7] at an object of the derived category of a ring -/

namespace RingedSpace

/-- An object of `D(R)` is pseudo-coherent if and only if the associated object of `D(𝒪_{Spec R})`
is ([Stacks, Tag 08E7]). -/
public theorem isPseudoCoherent_derivedTilde_iff (R : CommRingCat.{u})
    (L : DerivedCategory (ModuleCat.{u} R)) :
    IsPseudoCoherent (X := (Spec R).toRingedSpace)
        ((tilde.functor R).mapDerivedCategory.obj L) ↔
      DCAG.PseudoCoherence.IsPseudoCoherent L := by
  obtain ⟨M, eQ⟩ : Σ' M : CochainComplex (ModuleCat.{u} R) ℤ,
      DerivedCategory.Q.obj M ≅ L :=
    ⟨DerivedCategory.Q.objPreimage L, DerivedCategory.Q.objObjPreimageIso L⟩
  have eT : (tilde.functor R).mapDerivedCategory.obj L ≅
      DerivedCategory.Q.obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) :=
    (tilde.functor R).mapDerivedCategory.mapIso eQ.symm ≪≫
      (tilde.functor R).mapDerivedCategoryFactors.app M
  refine Iff.trans ⟨fun h ↦ h.of_iso eT, fun h ↦ h.of_iso eT.symm⟩
    (Iff.trans (isPseudoCoherent_tilde_iff M) ?_)
  exact ⟨fun h ↦ h.ofIso eQ, fun h ↦ h.ofIso eQ.symm⟩

end RingedSpace

end AlgebraicGeometry
