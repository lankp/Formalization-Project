/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedPushforward/RestrictUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange

/-!
# Morphisms of sheaves of modules that are invertible on sections

Three morphisms between sheaves of modules on a scheme are isomorphisms on the sections over an
open: an isomorphism of modules, the restriction between two equal opens, and the unit
`N ⟶ f_* f^* N` of an open immersion `f`, over an open inside its range.

## Main results

* `DCAG.AlgebraicGeometry.RestrictUnit.isIso_restrictAdjunction_unit_app_app`: the unit of an open
  immersion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry DCAG.AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.RestrictUnit

/-- An isomorphism of abelian groups sends only zero to zero. -/
theorem apply_eq_zero_iff_of_isIso {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (hf : IsIso f) (x : A) :
    f x = 0 ↔ x = 0 := by
  have := hf
  exact ⟨fun h ↦ (ConcreteCategory.bijective_of_isIso f).injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h]; exact map_zero _⟩

/-- An isomorphism of sheaves of modules is an isomorphism on the sections over every open. -/
theorem isIso_iso_hom_app {Y : Scheme.{u}} {A B : Y.Modules} (e : A ≅ B) (W : Y.Opens) :
    IsIso (e.hom.app W) :=
  ⟨e.inv.app W, by rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app],
    by rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]⟩

/-- The restriction map of a sheaf of modules between two equal opens is an isomorphism. -/
theorem isIso_presheaf_map_of_eq {Y : Scheme.{u}} (N : Y.Modules) {A B : (Y.Opens)ᵒᵖ}
    (f : A ⟶ B) (h : A = B) : IsIso (N.presheaf.map f) := by
  subst h
  rw [show f = 𝟙 A from Subsingleton.elim _ _, N.presheaf.map_id]
  infer_instance

/-- The unit `N ⟶ f_* f^* N` of an open immersion `f` is an isomorphism on the sections over an open
inside the range of `f`. -/
theorem isIso_restrictAdjunction_unit_app_app {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (N : B.Modules) {U : B.Opens} (hU : U ≤ f.opensRange) :
    IsIso (((Scheme.Modules.restrictAdjunction f).unit.app N).app U) := by
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  refine isIso_presheaf_map_of_eq _ _ (congrArg op ?_)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hU]

end DCAG.AlgebraicGeometry.RestrictUnit

end
