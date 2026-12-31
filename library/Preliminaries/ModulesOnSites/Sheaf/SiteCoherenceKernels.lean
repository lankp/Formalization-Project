/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteCoherenceKernels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.CoherentExtensionOnSite

/-!
# Generation of submodules and relations between sections

## Main results

* `DCAG.SheafOfModules.generates_submodule`: a finite family of sections of a submodule `N` of `M`
  generates `N` if every section of `N` is locally a combination of their images in `M`.
* `DCAG.SheafOfModules.relations_coe_sum`: linear combinations of relations are formed
  coefficientwise.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe u v w m

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {S : Cᵒᵖ ⥤ RingCat.{w}}

/-! ### Restriction maps and linear combinations -/

/-- Restricting a linear combination of restricted sections along a further arrow. -/
theorem restrict_sum_smul (M : PresheafOfModules.{m} S) {X Y Z : C}
    (h : Y ⟶ X) (g : Z ⟶ Y) {n : ℕ} (x : Fin n → S.obj (op Y)) (b : Fin n → M.obj (op X)) :
    M.restrictₛₗ g.op (∑ j, x j • M.restrictₛₗ h.op (b j))
      = ∑ j, S.map g.op (x j) • M.restrictₛₗ (g ≫ h).op (b j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ, restrict_restrict]

/-! ### Sections of a submodule and of a relations presheaf -/

private theorem submodule_coe_restrict {M : PresheafOfModules.{m} S} (N : M.Submodule)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : N.toPresheafOfModules.obj X) :
    (N.toPresheafOfModules.restrictₛₗ f x).val = M.restrictₛₗ f x.val := rfl

private theorem submodule_coe_sum_smul {M : PresheafOfModules.{m} S} (N : M.Submodule)
    {X : Cᵒᵖ} {n : ℕ}
    (b : Fin n → S.obj X) (z : Fin n → N.toPresheafOfModules.obj X) :
    (∑ i, b i • z i).val = ∑ i, b i • (z i).val := by
  exact map_sum (N.ι.app X).hom _ _

/-- Restriction in a presheaf of relations is restriction of each coefficient. -/
theorem relations_coe_restrict {M : PresheafOfModules.{m} S} {U : C} {n : ℕ}
    (s : Fin n → M.obj (op U)) {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y)
    (x : (PresheafOfModules.relations M s).obj X) (j : Fin n) :
    ((PresheafOfModules.relations M s).restrictₛₗ f x).val j = S.map f.unop.left.op (x.val j) :=
  rfl

/-- A linear combination in a presheaf of relations is computed coefficientwise. -/
theorem relations_coe_sum {M : PresheafOfModules.{m} S} {U : C} {n : ℕ}
    (s : Fin n → M.obj (op U)) {X : (Over U)ᵒᵖ} {q : ℕ}
    (b : Fin q → S.obj (op X.unop.left))
    (z : Fin q → (PresheafOfModules.relations M s).obj X) (j : Fin n) :
    (∑ l, b l • z l).val j = ∑ l, b l * (z l).val j :=
  coe_sum_smul_apply b z j

/-! ### Generation of a submodule -/

/-- A finite family of sections of a submodule generates it if every section of the submodule is
locally a combination of their images. -/
theorem generates_submodule {M : PresheafOfModules.{m} S} (N : M.Submodule)
    {U : C} {n : ℕ} (s : Fin n → N.toPresheafOfModules.obj (op U))
    (h : ∀ (V : C) (f : V ⟶ U) (t : N.toPresheafOfModules.obj (op V)),
      ∃ T : Sieve V, T ∈ J V ∧ ∀ (W : C) (g : W ⟶ V), T g →
        ∃ a : Fin n → S.obj (op W),
          ∑ i, a i • M.restrictₛₗ (g ≫ f).op (s i).val = M.restrictₛₗ g.op t.val) :
    PresheafOfModules.Generates J N.toPresheafOfModules s := by
  intro V f t
  obtain ⟨T, hT, hTgen⟩ := h V f t
  refine ⟨T, hT, fun W g hg => ?_⟩
  obtain ⟨b, hb⟩ := hTgen W g hg
  refine ⟨b, Subtype.ext ?_⟩
  simpa only [submodule_coe_sum_smul, submodule_coe_restrict] using hb

end DCAG.SheafOfModules

end
