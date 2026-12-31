/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChange/Units.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange

/-!
# The base change morphism on global sections

For a commutative square `g' ≫ f = f' ≫ g` of schemes:

* `DCAG.AlgebraicGeometry.AffineBaseChange.unit_comp_pushforward_baseChangeNatTrans`: the equation
  between the base change morphism and the units along `g` and `g'`.
* `DCAG.AlgebraicGeometry.AffineBaseChange.app_top_unit_comp_baseChangeNatTrans`: the same on global
  sections.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped ChangeOfRings

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChange

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The unit along `g`, followed by the direct image of the base change morphism, is the direct
image along `f` of the unit along `g'`, followed by `pushforwardSquareIso`. -/
theorem unit_comp_pushforward_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) (F : X.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
          ((Scheme.Modules.pushforward f).obj F) ≫
        (Scheme.Modules.pushforward g).map
          ((AffinePushforward.baseChangeNatTrans w).app F) =
      (Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F) ≫
        (AffinePushforward.pushforwardSquareIso w).hom.app
          ((Scheme.Modules.pullback g').obj F) :=
  (unit_mateEquiv_symm (Scheme.Modules.pullbackPushforwardAdjunction g')
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso w).hom) F).symm

/-- The isomorphism `pushforwardSquareIso` is the identity on global sections. -/
@[simp]
theorem pushforwardSquareIso_hom_app_app_top (w : g' ≫ f = f' ≫ g) (F : X'.Modules) :
    ((AffinePushforward.pushforwardSquareIso w).hom.app F).app ⊤ = 𝟙 _ := by
  simp only [Functor.comp_obj, Scheme.Modules.pushforward_obj_obj,
    TopologicalSpace.Opens.map_top, AffinePushforward.pushforwardSquareIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Hom.comp_base,
    TopologicalSpace.Opens.map_comp_obj, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Category.comp_id, Category.id_comp]
  exact F.presheaf.map_id _

/-- On global sections, the base change morphism sends the canonical map `Γ(X, F) ⟶ Γ(S', g^* f_*
F)` to the canonical map `Γ(X, F) ⟶ Γ(X', g'^* F)`. -/
theorem app_top_unit_comp_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) (F : X.Modules) :
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
            ((Scheme.Modules.pushforward f).obj F) ≫
          (Scheme.Modules.pushforward g).map
            ((AffinePushforward.baseChangeNatTrans w).app F)).app ⊤ =
      ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F).app ⊤ := by
  rw [unit_comp_pushforward_baseChangeNatTrans]
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    TopologicalSpace.Opens.map_top, pushforwardSquareIso_hom_app_app_top]
  exact Category.comp_id _

end DCAG.AlgebraicGeometry.AffineBaseChange

end
