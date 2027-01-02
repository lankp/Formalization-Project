/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorDimensionStalkBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalks
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorAmplitudeOnOpens
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCanonicalCertificate
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Preliminaries.SheavesOfModules.StalkRestrictOpenExactness
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.StalkMap

/-!
# The stalk of `f⁻¹𝒪_S` and the local ring of the base

Let `f : X ⟶ S` be a morphism of schemes and `x` a point of `X`. The stalk of `f⁻¹𝒪_S` at `x` is
`𝒪_{S, f x}`. Under this isomorphism the stalk of `f⁻¹𝒪_S ⟶ 𝒪_X` is the stalk map of `f`. Hence
condition (2) of [Stacks, Tag 069C] on Tor dimension over `f⁻¹𝒪_S` can be read over the local rings
of `S`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.inverseImageStalkRingEquiv`: the comparison
  `(f^{-1}𝒪_S)_x ≃+* 𝒪_{S, f x}` for the `RingCat`-valued stalk.

## Main results

* `AlgebraicGeometry.Scheme.Hom.commStalkRingEquiv_comp_ringStalkMap`: the
  stalk of the structural map `f^{-1}𝒪_S ⟶ 𝒪_X`, read through the two comparisons with the
  `CommRingCat`-valued stalks, is the stalk map of `f`.
* `AlgebraicGeometry.Scheme.Hom.isGenuineRelativeTensorFamily_canonical`: the canonical family of
  derived tensor products on the opens of `(X, f⁻¹𝒪_S)` is genuine.

## References

* [Stacks, Tag 069C](https://stacks.math.columbia.edu/tag/069C)
* [Stacks, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
* [Stacks, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe u

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/-- The stalk at `x` of `f⁻¹𝒪_S` is the local ring `𝒪_{S, f x}`. -/
def inverseImageStalkRingEquiv :
    ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
        (structureSheafOfRings.{u}
          (RingedSpace.inverseImage S.toRingedSpace f.base)).obj x) ≃+*
      ToType (S.presheaf.stalk (f.base x)) :=
  (SemilinearStalk.commStalkRingEquiv
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf x).trans
    (DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso f x).commRingCatIsoToRingEquiv

/-- The stalk of `f⁻¹𝒪_S ⟶ 𝒪_X` at `x`, evaluated at an element, is the stalk map of `f` after the
isomorphism `(f⁻¹𝒪_S)_x ≅ 𝒪_{S, f x}`. -/
theorem commStalkRingEquiv_ringStalkMap_inverseImageRingToStructure
    (r : ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings.{u}
        (RingedSpace.inverseImage S.toRingedSpace f.base)).obj x)) :
    SemilinearStalk.commStalkRingEquiv X.presheaf x
        ((SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom x).hom r)
      = (f.stalkMap x).hom
          ((DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso f x).hom.hom
            (SemilinearStalk.commStalkRingEquiv
              ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf x r)) := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf ⋙
      forget₂ CommRingCat.{u} RingCat.{u}) r
  refine Eq.trans (congrArg (SemilinearStalk.commStalkRingEquiv X.presheaf x)
    (SemilinearStalk.ringStalkMap_germ (inverseImageRingToStructure f).hom x U hU s)) ?_
  refine Eq.trans (SemilinearStalk.commStalkRingEquiv_germ X.presheaf x U hU _) ?_
  refine Eq.trans ?_ (congrArg (fun z ↦ (f.stalkMap x).hom
      ((DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso f x).hom.hom z))
    (SemilinearStalk.commStalkRingEquiv_germ
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf x U hU s)).symm
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (DCAG.SheafifyStalk.stalkInverseImageStructureSheafIso_hom_comp_stalkMap f x)
    (TopCat.Presheaf.germ
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf).presheaf U x hU s)).symm
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hU
    (AlgebraicGeometry.inverseImageStructureMap f).hom s).symm

/-- The stalk of `f⁻¹𝒪_S ⟶ 𝒪_X` at `x` is the stalk map of `f`, under the isomorphism
`(f⁻¹𝒪_S)_x ≅ 𝒪_{S, f x}`. -/
theorem commStalkRingEquiv_comp_ringStalkMap :
    (SemilinearStalk.commStalkRingEquiv X.presheaf x).toRingHom.comp
        (SemilinearStalk.ringStalkMap (inverseImageRingToStructure f).hom x).hom
      = (f.stalkMap x).hom.comp (inverseImageStalkRingEquiv f x).toRingHom :=
  RingHom.ext fun r ↦ commStalkRingEquiv_ringStalkMap_inverseImageRingToStructure f x r

/-- The stalk ring of the inverse-image ringed space is commutative. -/
local instance instCommRingStalkInverseImage :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings.{u}
        (RingedSpace.inverseImage S.toRingedSpace f.base)).obj x)) :=
  RingedSpace.commRingStalkStructureSheafOfRings _ _

/-! ### The canonical family of certificates is genuine -/

/-- The canonical family of derived tensor products on the opens of the inverse-image ringed space
is genuine. -/
theorem isGenuineRelativeTensorFamily_canonical :
    IsGenuineRelativeTensorFamily f
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily
        (RingedSpace.inverseImage S.toRingedSpace f.base)) :=
  fun _ ↦ rfl

end AlgebraicGeometry.Scheme.Hom
