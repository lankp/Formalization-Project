/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/AffineSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Sections over an affine open as global sections

## Main definitions

* `AlgebraicGeometry.affineSectionsIso`: `Γ(F.restrict hU.fromSpec, ⊤) ≅ Γ(F, U)` for an affine
  open `U`.
* `AlgebraicGeometry.affineSectionsLinearEquiv`: the same, `Γ(X, U)`-linear.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The map on sections of `IsAffineOpen.fromSpec` from `U` to the whole of `Spec Γ(X, U)` is
the inverse of the canonical identification `Γ(Spec Γ(X, U), ⊤) ≅ Γ(X, U)`. -/
lemma fromSpec_appLE_top {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec.appLE U ⊤ (by rw [hU.fromSpec_preimage_self]) =
      (Scheme.ΓSpecIso Γ(X, U)).inv := by
  simp only [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  simp

/-- The sections over an affine open `U` of a module on `X` agree with the global sections of
its restriction along `hU.fromSpec`. -/
noncomputable def affineSectionsIso {X : Scheme.{u}}
    (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U) :
    Γ(F.restrict hU.fromSpec, ⊤) ≅ Γ(F, U) :=
  F.restrictAppIso hU.fromSpec ⊤ ≪≫
    F.presheaf.mapIso (eqToIso (by
      rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec])).symm.op

/-- `AlgebraicGeometry.affineSectionsIso` is linear over the ring of functions on the affine
open. -/
lemma affineSectionsIso_hom_smul {X : Scheme.{u}}
    (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (r : Γ(X, U)) (t : Γ(F.restrict hU.fromSpec, ⊤)) :
    (affineSectionsIso F hU).hom (r • t) =
      r • (affineSectionsIso F hU).hom t := by
  let f := hU.fromSpec
  have he : f ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have hr : (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (f.appIso ⊤).inv =
      X.presheaf.map (eqToHom he).op := by
    rw [← fromSpec_appLE_top hU]
    exact f.appLE_appIso_inv _
  change F.presheaf.map (eqToHom he.symm).op
    ((F.restrictAppIso f ⊤).hom (r • t)) = _
  rw [Scheme.Modules.smul_Spec_def]
  simp only [Opens.leTop, homOfLE_refl, op_id]
  rw [(Spec Γ(X, U)).presheaf.map_id]
  simp only [CommRingCat.id_apply]
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply, F.map_smul]
  have hr' : X.presheaf.map (eqToHom he.symm).op
      ((f.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv r)) = r := by
    simp only [← CommRingCat.comp_apply, hr, ← Functor.map_comp]
    simp
  exact congrArg (· • _) hr'

/-- The sections over an affine open `U` of a module on `X`, as a `Γ(X, U)`-linear equivalence
with the global sections of its restriction along `hU.fromSpec`. -/
noncomputable def affineSectionsLinearEquiv {X : Scheme.{u}}
    (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U) :
    Γ(F.restrict hU.fromSpec, ⊤) ≃ₗ[Γ(X, U)] Γ(F, U) :=
  LinearEquiv.ofBijective
    { toFun := ConcreteCategory.hom (affineSectionsIso F hU).hom
      map_add' := map_add (ConcreteCategory.hom (affineSectionsIso F hU).hom)
      map_smul' := affineSectionsIso_hom_smul F hU }
    (ConcreteCategory.bijective_of_isIso (affineSectionsIso F hU).hom)

/-- As a map, `affineSectionsLinearEquiv` is `affineSectionsIso`. -/
@[simp]
lemma affineSectionsLinearEquiv_apply {X : Scheme.{u}}
    (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (t : Γ(F.restrict hU.fromSpec, ⊤)) :
    affineSectionsLinearEquiv F hU t = (affineSectionsIso F hU).hom t := rfl

/-- The identification `affineSectionsIso` is compatible with germs: the germ at a point of
`Spec Γ(X, U)` of a global section of the restriction is carried by the stalk comparison
isomorphism to the germ of the corresponding section of `F`. -/
lemma affineSectionsIso_germ {X : Scheme.{u}} (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) (t : Γ(F.restrict hU.fromSpec, ⊤)) (y : Spec Γ(X, U)) :
    ((Scheme.Modules.restrictStalkNatIso hU.fromSpec y).hom.app F).hom
        ((F.restrict hU.fromSpec).presheaf.germ ⊤ y trivial t) =
      F.presheaf.germ U (hU.fromSpec y) (hU.isoSpec.inv y).2
        ((affineSectionsIso F hU).hom t) := by
  let f := hU.fromSpec
  have he : f ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  change _ = F.presheaf.germ U (f y) _ (F.presheaf.map (eqToHom he.symm).op t)
  exact (ConcreteCategory.congr_hom
      (Scheme.Modules.germ_restrictStalkNatIso_hom_app f y F (U := ⊤) trivial) t).trans
    (F.presheaf.germ_res_apply (eqToHom he.symm) (f y) (hU.isoSpec.inv y).2 t).symm

/-- Vanishing of the germ of a section of `F` over `U` at a point is vanishing of the germ of
the corresponding global section of the restriction along `IsAffineOpen.fromSpec`. -/
lemma affineSectionsIso_germ_eq_zero_iff {X : Scheme.{u}} (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) (t : Γ(F.restrict hU.fromSpec, ⊤)) (x : Spec Γ(X, U)) :
    F.presheaf.germ U (hU.fromSpec x) (hU.isoSpec.inv x).2
        ((affineSectionsIso F hU).hom t) = 0 ↔
      (F.restrict hU.fromSpec).presheaf.germ ⊤ x trivial t = 0 := by
  rw [← affineSectionsIso_germ F hU t x]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso hU.fromSpec x).hom.app F)).injective

end AlgebraicGeometry
