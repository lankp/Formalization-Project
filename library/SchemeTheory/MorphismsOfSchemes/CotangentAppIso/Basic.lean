/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CotangentAppIso/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Sections of a module over an open and its restriction

Let `ℳ` be a module on a scheme `X` and `V` an open of `X`. The sections of `ℳ` over `V` are the
global sections of the restriction of `ℳ` to `V`, as modules over `Γ(X, V)`.

## Main definitions

* `DCAG.Conormal.CotangentAppIso.sectionsCongr`: sections over two equal opens.
* `DCAG.Conormal.CotangentAppIso.restrictFunctorSectionsIso`: sections of the restriction of `ℳ` to
  `V` over an open of `V`.
* `DCAG.Conormal.CotangentAppIso.sectionsRestrictTopIso`: the isomorphism `Γ(V, ℳ) ≅ Γ(V, ℳ|_V)`.
* `DCAG.Conormal.CotangentAppIso.isoSpecPushforwardTopSectionsIso`: for an affine open `V`, the
  global sections of the direct image along `Spec Γ(X, V) ≅ V`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Conormal.CotangentAppIso

variable {X : Scheme.{u}}

/-- For equal opens `V = V'`, the isomorphism `Γ(V, ℳ) ≅ Γ(V', ℳ)` of modules over `Γ(X, V)`. -/
noncomputable def sectionsCongr (M : X.Modules) {V V' : X.Opens} (h : V = V') :
    M.val.obj (.op V) ≅
      (ModuleCat.restrictScalars (X.presheaf.map (eqToHom h.symm).op).hom).obj
        (M.val.obj (.op V')) := by
  subst h
  exact (ModuleCat.restrictScalarsId'App _ (by simp; rfl) _).symm

/-- The isomorphism `sectionsCongr ℳ h` is the restriction. -/
theorem sectionsCongr_hom_apply (M : X.Modules) {V V' : X.Opens} (h : V = V')
    (x : M.val.obj (.op V)) :
    (sectionsCongr M h).hom.hom x = (M.val.map (eqToHom h.symm).op).hom x := by
  subst h
  rw [show (eqToHom (rfl : V = V)).op = 𝟙 (Opposite.op V) from rfl,
    PresheafOfModules.map_id]
  rfl

/-- The sections of `ℳ|_V` over an open `W` of `V` are the sections of `ℳ` over `W`. -/
noncomputable def restrictFunctorSectionsIso (M : X.Modules) (V : X.Opens)
    (W : V.toScheme.Opens) :
    ((Scheme.Modules.restrictFunctor V.ι).obj M).val.obj (.op W) ≅
      M.val.obj (.op (V.ι ''ᵁ W)) :=
  ModuleCat.restrictScalarsId'App ((V.ι.appIso W).inv).hom (by simp; rfl) _

/-- The sections of `ℳ` over `V` are the global sections of `ℳ|_V`, as modules over `Γ(X, V)`. -/
noncomputable def sectionsRestrictTopIso (M : X.Modules) (V : X.Opens) :
    M.val.obj (.op V) ≅
      (ModuleCat.restrictScalars V.topIso.inv.hom).obj
        (((Scheme.Modules.restrictFunctor V.ι).obj M).val.obj (.op ⊤)) :=
  sectionsCongr M V.ι_image_top.symm ≪≫
    (ModuleCat.restrictScalars V.topIso.inv.hom).mapIso
      (restrictFunctorSectionsIso M V ⊤).symm

/-- The isomorphism `sectionsRestrictTopIso ℳ V` is the restriction from `V` to the image of `⊤`. -/
theorem sectionsRestrictTopIso_hom_apply (M : X.Modules) (V : X.Opens)
    (x : M.val.obj (.op V)) :
    (sectionsRestrictTopIso M V).hom.hom x =
      (M.val.map (eqToHom V.ι_image_top).op).hom x :=
  sectionsCongr_hom_apply M V.ι_image_top.symm x

/-- For an affine open `V` and a module `𝒬` on `Spec Γ(X, V)`, the global sections of the direct
image of `𝒬` to `V` are those of `𝒬`, as modules over `Γ(X, V)`. -/
noncomputable def isoSpecPushforwardTopSectionsIso (V : X.Opens) (hV : IsAffineOpen V)
    (Q : (Spec Γ(X, V)).Modules) :
    (ModuleCat.restrictScalars V.topIso.inv.hom).obj
        (((Scheme.Modules.pushforward hV.isoSpec.inv).obj Q).val.obj (.op ⊤)) ≅
      (moduleSpecΓFunctor (R := Γ(X, V))).obj Q :=
  (ModuleCat.restrictScalarsComp'App V.topIso.inv.hom hV.isoSpec.inv.appTop.hom
    (Scheme.ΓSpecIso Γ(X, V)).inv.hom (by
      have h : V.topIso.inv ≫ hV.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, V)).inv := by
        rw [hV.isoSpec_inv_appTop, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [← CommRingCat.hom_comp, h]) _).symm

/-- The isomorphism `isoSpecPushforwardTopSectionsIso V hV 𝒬` is the identity on sections. -/
theorem isoSpecPushforwardTopSectionsIso_hom_apply (V : X.Opens) (hV : IsAffineOpen V)
    (Q : (Spec Γ(X, V)).Modules)
    (x : ((Scheme.Modules.pushforward hV.isoSpec.inv).obj Q).val.obj (.op ⊤)) :
    (isoSpecPushforwardTopSectionsIso V hV Q).hom.hom x = x :=
  rfl

end DCAG.Conormal.CotangentAppIso
