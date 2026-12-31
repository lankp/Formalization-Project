/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Pasting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange

/-!
# Base change morphisms and composition of the bases

A commutative square `f ∘ g' = g ∘ f'` of schemes has a base change morphism `g^* f_* ⟶ f'_* (g')^*`
of functors on modules. If a second square stands to the left of the first, then the morphism of the
outer rectangle is the composite of the two.

## Main definitions

* `baseChangeSquare`, `pushforwardSquare`: the base change morphism and the isomorphism of direct
  images, as squares of functors.

## Main results

* `mateEquiv_baseChangeSquare`: the two squares correspond under adjunction.
* `baseChangeSquare_pasteBase`: the composite for two squares.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02N7
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChangeCohomology

/-! ### Base-change and direct-image squares -/

variable {X X' X'' S S' S'' : Scheme.{u}}
  {f : X ⟶ S} {f' : X' ⟶ S'} {f'' : X'' ⟶ S''}
  {g : S' ⟶ S} {g' : X' ⟶ X} {h : S'' ⟶ S'} {h' : X'' ⟶ X'}

/-- The base change morphism `g^* f_* ⟶ f'_* (g')^*` of a commutative square, as a square of
functors. -/
noncomputable def baseChangeSquare (w : g' ≫ f = f' ≫ g) :
    TwoSquare (Scheme.Modules.pushforward f) (Scheme.Modules.pullback g')
      (Scheme.Modules.pullback g) (Scheme.Modules.pushforward f') :=
  TwoSquare.mk _ _ _ _ (AffinePushforward.baseChangeNatTrans w)

/-- The square of the base change morphism is the base change morphism. -/
@[simp]
theorem natTrans_baseChangeSquare (w : g' ≫ f = f' ≫ g) :
    baseChangeSquare w = AffinePushforward.baseChangeNatTrans w :=
  rfl

/-- The isomorphism `f_* g'_* ≅ g_* f'_*` of a commutative square, as a square of functors. -/
noncomputable def pushforwardSquare (w : g' ≫ f = f' ≫ g) :
    TwoSquare (Scheme.Modules.pushforward g') (Scheme.Modules.pushforward f')
      (Scheme.Modules.pushforward f) (Scheme.Modules.pushforward g) :=
  TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso w).hom

/-- The square of the base change morphism is the mate of the square of direct images. -/
theorem mateEquiv_baseChangeSquare (w : g' ≫ f = f' ≫ g) :
    (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction g')
      (Scheme.Modules.pullbackPushforwardAdjunction g)) (baseChangeSquare w) =
      pushforwardSquare w :=
  Equiv.apply_symm_apply _ _

/-- The outer rectangle of two commutative squares side by side commutes. -/
theorem pasteBase (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h) :
    (h' ≫ g') ≫ f = f'' ≫ (h ≫ g) := by
  rw [Category.assoc, w₁, ← Category.assoc, w₂, Category.assoc]

/-! ### The pasting law -/

/-- The mate of the composite of two base change squares is the composite of the two squares of
direct images. -/
theorem mateEquiv_vComp_baseChangeSquare (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h) :
    (mateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction g').comp
          (Scheme.Modules.pullbackPushforwardAdjunction h'))
        ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
          (Scheme.Modules.pullbackPushforwardAdjunction h)))
      (TwoSquare.vComp (baseChangeSquare w₁) (baseChangeSquare w₂)) =
      TwoSquare.hComp (pushforwardSquare w₂) (pushforwardSquare w₁) := by
  rw [CategoryTheory.mateEquiv_hcomp, mateEquiv_baseChangeSquare, mateEquiv_baseChangeSquare]

/-- The square of direct images of the outer rectangle is the composite of those of the two squares.
-/
theorem pushforwardSquare_pasteBase (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h) :
    pushforwardSquare (pasteBase w₁ w₂) =
      ((TwoSquare.hComp (pushforwardSquare w₂) (pushforwardSquare w₁)).whiskerTop
        (Scheme.Modules.pushforwardComp h' g').inv).whiskerBottom
          (Scheme.Modules.pushforwardComp h g).hom := by
  ext M U
  simp only [pushforwardSquare, AffinePushforward.pushforwardSquareIso, Functor.comp_obj,
    Scheme.Modules.pushforward_obj_obj, Scheme.Hom.comp_base, Opens.map_comp_obj, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Category.comp_id, Category.id_comp,
    TwoSquare.whiskerBottom_app, TwoSquare.whiskerTop_app, TwoSquare.hComp_app, Functor.map_comp,
    Category.assoc, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforward_obj_presheaf_map, AddCommGrpCat.hom_comp]
  congr 1
  rw [← AddCommGrpCat.hom_comp, ← Functor.map_comp]
  exact congrArg (fun t ↦ AddCommGrpCat.Hom.hom (M.presheaf.map t)) (Subsingleton.elim _ _)

/-- The base change morphism of the outer rectangle is the composite of those of the two squares. -/
theorem baseChangeSquare_pasteBase (w₁ : g' ≫ f = f' ≫ g) (w₂ : h' ≫ f' = f'' ≫ h) :
    baseChangeSquare (pasteBase w₁ w₂) =
      ((TwoSquare.vComp (baseChangeSquare w₁) (baseChangeSquare w₂)).whiskerLeft
        (Scheme.Modules.pullbackComp h' g').hom).whiskerRight
          (Scheme.Modules.pullbackComp h g).inv := by
  apply (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction (h' ≫ g'))
    (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ g))).injective
  rw [mateEquiv_baseChangeSquare,
    CategoryTheory.mateEquiv_conjugateEquiv_vcomp
      (Scheme.Modules.pullbackPushforwardAdjunction (h' ≫ g'))
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h))
      (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ g)),
    Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    CategoryTheory.conjugateEquiv_mateEquiv_vcomp
      (Scheme.Modules.pullbackPushforwardAdjunction (h' ≫ g'))
      ((Scheme.Modules.pullbackPushforwardAdjunction g').comp
        (Scheme.Modules.pullbackPushforwardAdjunction h'))
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h)),
    DCAG.ModuleSkyscraper.conjugateEquiv_pullbackComp_hom, mateEquiv_vComp_baseChangeSquare]
  exact pushforwardSquare_pasteBase w₁ w₂

end DCAG.AlgebraicGeometry.FlatBaseChangeCohomology
