/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusOne/StalkOrder.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, texts, proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# The stalks of an invertible module are free of rank one

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_generator_stalk`: the stalk $M_x$ of an invertible
  $\mathcal{O}_X$-module has a generator that is annihilated only by $0$.
-/

public section

open CategoryTheory DCAG.ModuleStalk DCAG.NonvanishingOpen Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A section of the structure sheaf that annihilates the basis section of a trivialization is
zero. -/
private theorem eq_zero_of_smul_basis_eq_zero {M : X.Modules} {V W : X.Opens}
    (t : DCAG.SheafDescent.Trivialization X.presheaf M.val V) (i : W ⟶ V) (c : Γ(X, W))
    (h : c • M.presheaf.map i.op (basis t) = 0) : c = 0 := by
  have h0 := congrArg (triv t i) h
  rw [triv_smul, triv_res_basis, mul_one] at h0
  exact h0.trans (map_zero (t.θ W i))

/-- **The stalk of an invertible module is free of rank one**: it has an element `g` of which every
element is a multiple, and only the zero multiple of `g` vanishes. -/
theorem exists_generator_stalk (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] (x : X) :
    ∃ g : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x,
      (∀ z, ∃ r : X.presheaf.stalk x, z = r • g) ∧
        ∀ r : X.presheaf.stalk x, r • g = 0 → r = 0 := by
  obtain ⟨V, hxV, ⟨t⟩⟩ := DCAG.SectionProduct.exists_trivialization_at M x
  refine ⟨(M.presheaf.germ V x hxV).hom (basis t),
    fun z ↦ DCAG.SectionProduct.exists_smul_germ_basis t hxV z, fun r hr ↦ ?_⟩
  obtain ⟨W, hWV, hxW, c, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq X.presheaf r hxV
  have hgerm : (M.presheaf.germ W x hxW).hom (c • M.presheaf.map (homOfLE hWV).op (basis t)) =
      (M.presheaf.germ W x hxW).hom 0 := by
    refine (PresheafOfModules.germ_smul M.val x W hxW c _).trans ?_
    refine (congrArg (X.presheaf.germ W x hxW c • ·)
      (TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE hWV) x hxW (basis t))).trans ?_
    exact hr.trans (map_zero _).symm
  obtain ⟨W', hxW', i, _, h⟩ := TopCat.Presheaf.germ_eq M.presheaf x hxW hxW _ _ hgerm
  rw [map_zero, map_smul, ← M.presheaf.map_comp_apply, ← op_comp] at h
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf i x hxW' c, eq_zero_of_smul_basis_eq_zero t _ _ h,
    map_zero]

end AlgebraicGeometry.Scheme.Modules
