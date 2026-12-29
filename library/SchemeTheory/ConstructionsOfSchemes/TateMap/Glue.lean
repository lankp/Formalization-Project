/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TateMap/Glue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Basic

/-!
# Isomorphisms of sheaves of modules from linear isomorphisms on a basis

A family of linear isomorphisms of the sections of two `𝒪_Y`-modules over the members of a basis
of `Y`, compatible with restriction between nested members, is the family of sections of exactly
one isomorphism of sheaves of modules.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v

namespace AlgebraicGeometry

/-- The linear isomorphism of sections over an open induced by an isomorphism of sheaves of
modules. -/
noncomputable def sectionsLinearEquiv_of_iso {Y : Scheme.{u}} {M N : Y.Modules}
    (e : M ≅ N) (U : Y.Opens) : Γ(M, U) ≃ₗ[Γ(Y, U)] Γ(N, U) := by
  have h₁ : e.hom.val.app (Opposite.op U) ≫ e.inv.val.app (Opposite.op U) = 𝟙 _ :=
    congrArg (fun g : M ⟶ M => g.val.app (Opposite.op U)) e.hom_inv_id
  have h₂ : e.inv.val.app (Opposite.op U) ≫ e.hom.val.app (Opposite.op U) = 𝟙 _ :=
    congrArg (fun g : N ⟶ N => g.val.app (Opposite.op U)) e.inv_hom_id
  let eU : M.val.obj (Opposite.op U) ≅ N.val.obj (Opposite.op U) :=
    { hom := e.hom.val.app (Opposite.op U), inv := e.inv.val.app (Opposite.op U),
      hom_inv_id := h₁, inv_hom_id := h₂ }
  exact eU.toLinearEquiv

/-- `sectionsLinearEquiv_of_iso e U` acts on sections as the component of `e.hom` over `U`. -/
@[simp]
theorem sectionsLinearEquiv_of_iso_apply {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N)
    (U : Y.Opens) (s : Γ(M, U)) : sectionsLinearEquiv_of_iso e U s = e.hom.app U s :=
  rfl

/-- The inverse of `sectionsLinearEquiv_of_iso e U` acts on sections as the component of `e.inv`
over `U`. -/
@[simp]
theorem sectionsLinearEquiv_of_iso_symm_apply {Y : Scheme.{u}} {M N : Y.Modules} (e : M ≅ N)
    (U : Y.Opens) (s : Γ(N, U)) : (sectionsLinearEquiv_of_iso e U).symm s = e.inv.app U s :=
  rfl

end AlgebraicGeometry
