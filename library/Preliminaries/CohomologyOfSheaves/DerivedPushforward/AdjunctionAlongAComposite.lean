/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/AdjunctionAlongAComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional

/-!
# The derived pullback and pushforward adjunction along a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. The adjunctions `Lf^* ⊣ Rf_*` and
`Lg^* ⊣ Rg_*` and the isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` give an isomorphism
`Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`.

## Main definitions

* `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCompIso`: the isomorphism.

## Main results

* `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction_comp`: the adjunction for
  `f ≫ g` is the composite of the adjunctions for `f` and `g`, under these isomorphisms.

## References

* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 0D5T](https://stacks.math.columbia.edu/tag/0D5T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The isomorphism `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`. Both functors are right adjoint to `L(f ≫ g)^*`. -/
@[stacks 0D5T]
def derivedPushforwardCompIso :
    derivedPushforward f ⋙ derivedPushforward g ≅ derivedPushforward (f ≫ g) :=
  Adjunction.rightAdjointUniq
    (((derivedAdjunction g).comp (derivedAdjunction f)).ofNatIsoLeft
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g))
    (derivedAdjunction (f ≫ g))

/-- The derived adjunction for `f ≫ g` is the composite of the derived adjunctions for `f` and `g`,
under the isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` and `Rf_* ⋙ Rg_* ≅ R(f ≫ g)_*`. -/
theorem derivedAdjunction_comp :
    (((derivedAdjunction g).comp (derivedAdjunction f)).ofNatIsoLeft
        (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g)).ofNatIsoRight
          (derivedPushforwardCompIso f g) =
      derivedAdjunction (f ≫ g) :=
  Adjunction.ext (Adjunction.unit_rightAdjointUniq_hom _ _)

/-- The counit of the derived adjunction for a composite is the composite of the two counits,
read under the composition isomorphisms for derived pullback and derived pushforward. -/
theorem derivedAdjunction_comp_counit
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (derivedPullback (f ≫ g)).map ((derivedPushforwardCompIso f g).hom.app K) ≫
        (derivedAdjunction (f ≫ g)).counit.app K =
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).inv.app
          ((derivedPushforward g).obj ((derivedPushforward f).obj K)) ≫
        (derivedPullback f).map
          ((derivedAdjunction g).counit.app ((derivedPushforward f).obj K)) ≫
        (derivedAdjunction f).counit.app K := by
  simpa only [derivedPushforwardCompIso, Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app,
    Functor.comp_obj, Functor.whiskerLeft_app, Adjunction.comp_counit_app, Category.assoc] using
    Adjunction.rightAdjointUniq_hom_app_counit
      (((derivedAdjunction g).comp (derivedAdjunction f)).ofNatIsoLeft
        (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g))
      (derivedAdjunction (f ≫ g)) K

/-- Transposition under the derived adjunction for a composite agrees with successive
transposition under the two derived adjunctions and the canonical composition maps.  This is the
composition coherence needed for vertical pasting of mates. -/
theorem derivedAdjunction_comp_homEquiv
    (M : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (φ : (derivedPullback (f ≫ g)).obj M ⟶ K) :
    (derivedAdjunction g).homEquiv _ _
        ((derivedAdjunction f).homEquiv _ _
          ((DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom.app M ≫ φ))
            ≫
        (derivedPushforwardCompIso f g).hom.app K =
      (derivedAdjunction (f ≫ g)).homEquiv M K φ := by
  simpa only [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_ofNatIsoLeft_apply,
    Adjunction.comp_homEquiv, Equiv.trans_apply] using
    congrArg (fun a ↦ a.homEquiv M K φ) (derivedAdjunction_comp f g)

end

end DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

end
