/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/RestrictedPushforwardComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.CanonicalDerivedTriangle

/-!
# The derived functor of restriction followed by direct image

## Main definitions

* `canonicalRestrictedPushforwardIso`: for an open immersion `i : U ⟶ X` and `f : X ⟶ Y`, the right
  derived functor of `(i ≫ f)_* i^*` is `Ri^*` followed by `R(i ≫ f)_*`.

## References

* [Stacks Project, Tag 08HZ](https://stacks.math.columbia.edu/tag/08HZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Cohomology.RelativeMayerVietoris

attribute [local instance] HasDerivedCategory.standard

/-- **The derived functor of restriction followed by direct image is the composite of the derived
functors.**  Let `i : U ⟶ X` be an open immersion and `f : X ⟶ Y` a morphism of ringed spaces.  For
right derived functors `Ri` of `i^*` and `Rg` of `(i ≫ f)_*`, the right derived functor of
`(i ≫ f)_* i^*` is `Ri ⋙ Rg`. -/
def canonicalRestrictedPushforwardIso {X Y U : RingedSpace.{u, u}} (f : X ⟶ Y) (i : U ⟶ X)
    [SheafedSpace.IsOpenImmersion i]
    (Ri : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing U)))
    (Rg : DerivedCategory (SheafOfModules.{u} (structureSheafRing U)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (αi : (modulePullback i).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Ri)
    (αg : (modulePushforward (i ≫ f)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rg)
    [Ri.IsRightDerivedFunctor αi (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Rg.IsRightDerivedFunctor αg (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    canonicalRightDerived (restrictedPushforwardAlong f i) ≅ Ri ⋙ Rg := by
  let I := (modulePullback i).mapHomotopyCategory (ComplexShape.up ℤ)
  let G := (modulePushforward (i ≫ f)).mapHomotopyCategory (ComplexShape.up ℤ)
  let βg : (I ⋙ G) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ (Ri ⋙ Rg) :=
    Functor.whiskerLeft I αg ≫ Functor.whiskerRight αi Rg
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X))
    (ComplexShape.up ℤ)
  have : (Ri ⋙ Rg).IsRightDerivedFunctor βg W :=
    openImmersion_comp_isRightDerivedFunctor i (i ≫ f) Ri Rg αi αg
  exact Functor.rightDerivedNatIso _ (Ri ⋙ Rg)
    (canonicalRightDerivedUnit (restrictedPushforwardAlong f i)) βg W
    (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (modulePullback i ⋙ modulePushforward (i ≫ f)))
      (ComplexShape.up ℤ)).symm DerivedCategory.Qh)

end DCAG.Cohomology.RelativeMayerVietoris

end
