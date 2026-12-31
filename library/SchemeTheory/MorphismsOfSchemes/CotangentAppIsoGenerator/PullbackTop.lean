/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CotangentAppIsoGenerator/PullbackTop.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineShape.PullbackIso

/-!
# Pullback along an isomorphism of schemes on global sections

Let `α : A' ≅ A` be an isomorphism of schemes. The isomorphism `α^* 𝒬 ≅ (α⁻¹)_* 𝒬` sends the
pullback of a global section `t` to `t`.

## Main results

* `DCAG.Conormal.AffineShape.pullbackIsoPushforwardInv_hom_app_top`: the formula for the
  isomorphism.
* `DCAG.PullbackPseudofunctor.unit_comp_map_modulePullbackCompIso_app`,
  `DCAG.PullbackPseudofunctor.unit_comp_map_modulePullbackCompIso_inv_app`: the isomorphism `(f' ≫
  f)^* ≅ f'^* f^*` commutes with the pullback of sections.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.AffineShape

/-- The restriction of a section to its own open is the section. -/
theorem map_eqToHom_self {Y : Scheme.{u}} (P : Y.Modules) {W : Y.Opens} (h : W = W)
    (x : Γ(P, W)) : (P.presheaf.map (eqToHom h).op) x = x :=
  congr($(P.presheaf.map_id (.op W)) x)

variable {A A' : Scheme.{u}} (α : A' ≅ A)

/-! ### The two pushforward comparisons over the top open -/

/-- The isomorphism between the direct image along `α` and `α⁻¹` and the identity is the identity on
global sections. -/
theorem pushforwardHomInvIso_hom_app_top (P : A'.Modules)
    (s : Γ((Scheme.Modules.pushforward α.hom ⋙ Scheme.Modules.pushforward α.inv).obj P, ⊤)) :
    ((pushforwardHomInvIso α).hom.app P).app ⊤ s = s := by
  simp only [pushforwardHomInvIso, Iso.trans_hom, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardId_hom_app_app]
  exact map_eqToHom_self P _ s

/-- The unit of the equivalence given by the direct image along `α⁻¹` is the identity on global
sections. -/
theorem pushforwardEquivalence_unit_app_top (Q : A.Modules)
    (t : Γ((Scheme.Modules.pushforward α.inv).obj Q, (⊤ : A'.Opens))) :
    ((pushforwardEquivalence α).toAdjunction.unit.app Q).app ⊤ t = t := by
  have h := congr($((pushforwardEquivalence α).functor_unit_comp Q).app (⊤ : A'.Opens))
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h
  have key : ((pushforwardHomInvIso α).hom.app
        ((Scheme.Modules.pushforward α.inv).obj Q)).app ⊤
      (((pushforwardEquivalence α).toAdjunction.unit.app Q).app ⊤ t) = t :=
    ConcreteCategory.congr_hom h t
  exact (pushforwardHomInvIso_hom_app_top α _ _).symm.trans key

/-! ### The comparison on global sections -/

/-- The isomorphism `α^* 𝒬 ≅ (α⁻¹)_* 𝒬` sends the pullback of a global section `t` of `𝒬` to `t`. -/
theorem pullbackIsoPushforwardInv_hom_app_top (Q : A.Modules) (t : Γ(Q, (⊤ : A.Opens))) :
    ((pullbackIsoPushforwardInv α).hom.app Q).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction α.hom).unit.app Q).app ⊤ t) = t := by
  have h := congr($(unit_comp_map_pullbackIsoPushforwardInv α Q).app (⊤ : A.Opens))
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at h
  exact (ConcreteCategory.congr_hom h t).trans (pushforwardEquivalence_unit_app_top α Q t)

/-- The same formula for the underlying morphism of sheaves of modules. -/
theorem pullbackIsoPushforwardInv_hom_val_app_top (Q : A.Modules) (t : Γ(Q, (⊤ : A.Opens))) :
    (((pullbackIsoPushforwardInv α).hom.app Q).val.app (.op ⊤)).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction α.hom).unit.app Q).val.app
          (.op ⊤)).hom t) = t :=
  pullbackIsoPushforwardInv_hom_app_top α Q t

end DCAG.Conormal.AffineShape

namespace DCAG.PullbackPseudofunctor

/-- The isomorphism `(f' ≫ f)^* ℳ ≅ f'^* f^* ℳ` sends the pullback of a section of `ℳ` to its
successive pullbacks. -/
theorem unit_comp_map_modulePullbackCompIso_app {X X' X'' : Scheme.{u}} (f : X' ⟶ X)
    (f' : X'' ⟶ X') (M : X.Modules) (W : X.Opens) (t : Γ(M, W)) :
    (((modulePullbackCompIso f.toLRSHom.toShHom
          f'.toLRSHom.toShHom).hom.app M).val.app (.op (f' ⁻¹ᵁ (f ⁻¹ᵁ W)))).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction (f' ≫ f)).unit.app M).val.app
          (.op W)).hom t) =
      ((((Scheme.Modules.pullbackPushforwardAdjunction f').unit.app
          ((Scheme.Modules.pullback f).obj M)).val.app (.op (f ⁻¹ᵁ W))).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (.op W)).hom t)) :=
  congrArg (fun g ↦ ModuleCat.Hom.hom g t)
    (congr($(unit_comp_map_modulePullbackCompIso_hom_app
      f.toLRSHom.toShHom f'.toLRSHom.toShHom M).val.app (.op W)))

/-- The isomorphism `f'^* f^* ℳ ≅ (f' ≫ f)^* ℳ` sends the successive pullbacks of a section of `ℳ`
to its pullback. -/
theorem unit_comp_map_modulePullbackCompIso_inv_app {X X' X'' : Scheme.{u}} (f : X' ⟶ X)
    (f' : X'' ⟶ X') (M : X.Modules) (W : X.Opens) (t : Γ(M, W)) :
    (((modulePullbackCompIso f.toLRSHom.toShHom
          f'.toLRSHom.toShHom).inv.app M).val.app (.op (f' ⁻¹ᵁ (f ⁻¹ᵁ W)))).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction f').unit.app
            ((Scheme.Modules.pullback f).obj M)).val.app (.op (f ⁻¹ᵁ W))).hom
          ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app
            (.op W)).hom t)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (f' ≫ f)).unit.app M).val.app
        (.op W)).hom t := by
  refine Eq.trans (congrArg (fun z ↦ (((modulePullbackCompIso f.toLRSHom.toShHom
      f'.toLRSHom.toShHom).inv.app M).val.app (.op (f' ⁻¹ᵁ (f ⁻¹ᵁ W)))).hom z)
    (unit_comp_map_modulePullbackCompIso_app f f' M W t).symm) ?_
  exact congrArg (fun g ↦ ModuleCat.Hom.hom g _)
    (congr($((modulePullbackCompIso f.toLRSHom.toShHom
      f'.toLRSHom.toShHom).hom_inv_id_app M).val.app (.op (f' ⁻¹ᵁ (f ⁻¹ᵁ W)))))

end DCAG.PullbackPseudofunctor
