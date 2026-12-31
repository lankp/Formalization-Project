/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAffineShape/PullbackIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Pullback of modules along an isomorphism of schemes

For an isomorphism `α` of schemes, the pullback of modules along `α` is the direct image along
`α⁻¹`.

## Main definitions

* `DCAG.Conormal.AffineShape.pushforwardEquivalence`: the direct image along `α⁻¹` as an equivalence
  of categories.
* `DCAG.Conormal.AffineShape.pullbackIsoPushforwardInv`: the isomorphism `α^* ≅ (α⁻¹)_*`.

## Main results

* `DCAG.Conormal.AffineShape.unit_comp_map_pullbackIsoPushforwardInv`: the isomorphism commutes with
  the units of the two adjunctions.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Conormal.AffineShape

variable {A A' : Scheme.{u}} (α : A' ≅ A)

/-- The direct image along `α⁻¹` followed by that along `α` is the identity. -/
noncomputable def pushforwardInvHomIso : 𝟭 A.Modules ≅
    Scheme.Modules.pushforward α.inv ⋙ Scheme.Modules.pushforward α.hom :=
  (Scheme.Modules.pushforwardComp α.inv α.hom ≪≫
    Scheme.Modules.pushforwardCongr α.inv_hom_id ≪≫ Scheme.Modules.pushforwardId A).symm

/-- The direct image along `α` followed by that along `α⁻¹` is the identity. -/
noncomputable def pushforwardHomInvIso :
    Scheme.Modules.pushforward α.hom ⋙ Scheme.Modules.pushforward α.inv ≅ 𝟭 A'.Modules :=
  Scheme.Modules.pushforwardComp α.hom α.inv ≪≫
    Scheme.Modules.pushforwardCongr α.hom_inv_id ≪≫ Scheme.Modules.pushforwardId A'

/-- The direct image along `α⁻¹` is an equivalence of categories of modules, with inverse the direct
image along `α`. -/
noncomputable def pushforwardEquivalence : A.Modules ≌ A'.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pushforward α.inv)
    (Scheme.Modules.pushforward α.hom) (pushforwardInvHomIso α) (pushforwardHomInvIso α)

/-- The pullback of modules along an isomorphism `α` is the direct image along `α⁻¹`. -/
noncomputable def pullbackIsoPushforwardInv :
    Scheme.Modules.pullback α.hom ≅ Scheme.Modules.pushforward α.inv :=
  Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction α.hom)
    (pushforwardEquivalence α).toAdjunction

/-- The isomorphism `α^* ≅ (α⁻¹)_*` commutes with the units of the adjunctions to `α_*`. -/
theorem unit_comp_map_pullbackIsoPushforwardInv (M : A.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction α.hom).unit.app M ≫
        (Scheme.Modules.pushforward α.hom).map ((pullbackIsoPushforwardInv α).hom.app M) =
      (pushforwardEquivalence α).toAdjunction.unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

end DCAG.Conormal.AffineShape
