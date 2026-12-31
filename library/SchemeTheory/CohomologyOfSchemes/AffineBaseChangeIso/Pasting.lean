/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Pasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange

/-!
# Base change morphisms for composite squares

For two commutative squares of schemes with a common edge:

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.baseChangeNatTrans_paste`: the base change morphism of
  the outer square is the composite of those of the two squares.
* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.baseChangeNatTrans_comp_square_app`: the same on a
  module.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open CategoryTheory.TwoSquare
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChangeIso

section Conjugate

variable {X Y Z : Scheme.{u}}

end Conjugate

section Paste

variable {X'' X' X S'' S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
  {h' : X'' ⟶ X'} {f'' : X'' ⟶ S''} {h : S'' ⟶ S'}

/-- Two commutative squares with a common edge give a commutative square. -/
lemma comp_square (w : g' ≫ f = f' ≫ g) (w' : h' ≫ f' = f'' ≫ h) :
    (h' ≫ g') ≫ f = f'' ≫ h ≫ g := by
  rw [Category.assoc, w, ← Category.assoc, w', Category.assoc]

/-- The isomorphism `pushforwardSquareIso` of the outer square is the composite of those of the two
squares. -/
lemma pushforwardSquareIso_paste (w : g' ≫ f = f' ≫ g) (w' : h' ≫ f' = f'' ≫ h) :
    TwoSquare.mk _ _ _ _
        (AffinePushforward.pushforwardSquareIso (comp_square w w')).hom =
      ((TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso w').hom ≫ₕ
        TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso w).hom).whiskerBottom
          (Scheme.Modules.pushforwardComp h g).hom).whiskerTop
        (Scheme.Modules.pushforwardComp h' g').inv := by
  ext M U : 3
  simp only [Functor.comp_obj, Scheme.Modules.pushforward_obj_obj, Scheme.Hom.comp_base,
    Opens.map_comp_obj, AffinePushforward.pushforwardSquareIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Category.comp_id, Category.id_comp,
    whiskerTop_app, whiskerBottom_app, hComp_app, Category.assoc,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforward_obj_presheaf_map,
    ← Functor.map_comp, ← op_comp]
  exact congrArg M.presheaf.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))

/-- The mate of the base change morphism is `pushforwardSquareIso`. -/
lemma mateEquiv_baseChangeNatTrans (w : g' ≫ f = f' ≫ g) :
    mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g')
        (Scheme.Modules.pullbackPushforwardAdjunction g)
        (TwoSquare.mk _ _ _ _ (AffinePushforward.baseChangeNatTrans w)) =
      TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso w).hom := by
  rw [AffinePushforward.baseChangeNatTrans_eq]
  exact (mateEquiv _ _).apply_symm_apply _

/-- The base change morphism of the outer square is the vertical composite of those of the two
squares, up to the comparisons of composite inverse images. -/
theorem baseChangeNatTrans_paste (w : g' ≫ f = f' ≫ g) (w' : h' ≫ f' = f'' ≫ h) :
    TwoSquare.mk _ _ _ _ (AffinePushforward.baseChangeNatTrans (comp_square w w')) =
      ((TwoSquare.mk _ _ _ _ (AffinePushforward.baseChangeNatTrans w) ≫ᵥ
          TwoSquare.mk _ _ _ _ (AffinePushforward.baseChangeNatTrans w')).whiskerRight
            (Scheme.Modules.pullbackComp h g).inv).whiskerLeft
        (Scheme.Modules.pullbackComp h' g').hom := by
  apply (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (h' ≫ g'))
    (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ g))).injective
  rw [conjugateEquiv_mateEquiv_vcomp
        (Scheme.Modules.pullbackPushforwardAdjunction (h' ≫ g'))
        ((Scheme.Modules.pullbackPushforwardAdjunction g').comp
          (Scheme.Modules.pullbackPushforwardAdjunction h'))
        (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ g)),
      mateEquiv_conjugateEquiv_vcomp
        ((Scheme.Modules.pullbackPushforwardAdjunction g').comp
          (Scheme.Modules.pullbackPushforwardAdjunction h'))
        ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
          (Scheme.Modules.pullbackPushforwardAdjunction h))
        (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ g)),
      mateEquiv_hcomp, mateEquiv_baseChangeNatTrans, mateEquiv_baseChangeNatTrans,
      mateEquiv_baseChangeNatTrans, Scheme.Modules.conjugateEquiv_pullbackComp_inv,
      DCAG.ModuleSkyscraper.conjugateEquiv_pullbackComp_hom]
  exact pushforwardSquareIso_paste w w'

/-- The base change morphism of the outer square on a module, as a composite of four morphisms. -/
lemma baseChangeNatTrans_comp_square_app (w : g' ≫ f = f' ≫ g) (w' : h' ≫ f' = f'' ≫ h)
    (M : X.Modules) :
    (AffinePushforward.baseChangeNatTrans (comp_square w w')).app M =
      (Scheme.Modules.pullbackComp h g).inv.app ((Scheme.Modules.pushforward f).obj M) ≫
        (Scheme.Modules.pullback h).map ((AffinePushforward.baseChangeNatTrans w).app M) ≫
        (AffinePushforward.baseChangeNatTrans w').app ((Scheme.Modules.pullback g').obj M) ≫
        (Scheme.Modules.pushforward f'').map
          ((Scheme.Modules.pullbackComp h' g').hom.app M) := by
  have h₀ := congr_app (baseChangeNatTrans_paste w w') M
  simpa [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight] using h₀

end Paste

end DCAG.AlgebraicGeometry.AffineBaseChangeIso

end
