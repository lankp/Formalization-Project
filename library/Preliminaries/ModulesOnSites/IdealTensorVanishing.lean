/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/IdealTensorVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.IdealSubsheafLocal
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Quotients of submodules annihilated by a sheaf of ideals

Let `(C, O)` be a ringed site, `I` a sheaf of ideals of `O` and `N' ≤ N` submodules of a sheaf of
`O`-modules with `I · N ≤ N'`. Then `I` annihilates `N/N'`.

## Main results

* `DCAG.Sites.smul_cokernel_homOfLE_eq_zero`: this statement, on sections.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory

universe w v₁ u₁ u v

namespace DCAG.Sites

open AlgebraicGeometry.RingedSite

variable {X : RingedSite.{u, v, w}}

attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

section Quotient

variable (I : IdealSubsheaf.{v, u, w} X.O)
  {M : _root_.SheafOfModules.{w, v, u, w}
    (C := X.C) (J := X.J)
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
  {N' N : _root_.SheafOfModules.Submodule.{w, v, u, w}
    (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O) M}
  (h : N' ≤ N)
  (hs : idealSmul.{w, v, u, w} (C := X.C) (J := X.J) (O := X.O) (M := M) I N ≤ N')

include h hs

/-- If `I · N ≤ N'`, then the composite `I · N ⟶ N ⟶ N/N'` is zero. -/
@[reassoc]
theorem idealSmul_homOfLE_comp_cokernelπ :
    DCAG.SheafOfModules.Submodule.homOfLE (hs.trans h) ≫
      cokernel.π (DCAG.SheafOfModules.Submodule.homOfLE h) = 0 := by
  rw [← DCAG.SheafOfModules.Submodule.homOfLE_comp_homOfLE hs h, Category.assoc,
    cokernel.condition, comp_zero]

/-- If `I · N ≤ N'`, then the sections of `I` annihilate the images in `N/N'` of the sections of
`N`. -/
theorem smul_cokernelπ_homOfLE_app_eq_zero (V : X.Cᵒᵖ)
    (a : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj V) (ha : a ∈ I.obj V)
    (t : (N.toSheafOfModules).val.obj V) :
    a • (cokernel.π (DCAG.SheafOfModules.Submodule.homOfLE h)).val.app V t = 0 := by
  rw [← map_smul]
  exact DCAG.SheafOfModules.val_app_apply_eq_zero _ _
    (idealSmul_homOfLE_comp_cokernelπ I h hs) V
    ⟨a • t.val, smul_mem_idealSmul I ha t.2⟩

/-- If `I · N ≤ N'`, then the sections of `I` annihilate the sections of `N/N'`. -/
theorem smul_cokernel_homOfLE_eq_zero (U : X.Cᵒᵖ)
    (a : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) (ha : a ∈ I.obj U)
    (g : (cokernel (DCAG.SheafOfModules.Submodule.homOfLE h)).val.obj U) : a • g = 0 := by
  obtain ⟨S, hS, hlift⟩ := DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
    (cokernel.π (DCAG.SheafOfModules.Submodule.homOfLE h)) g
  refine DCAG.SheafOfModules.eq_zero_of_locally_eq_zero _ hS fun {V} f hf => ?_
  obtain ⟨t, ht⟩ := hlift f hf
  rw [PresheafOfModules.map_smul,
    ← show (cokernel.π (DCAG.SheafOfModules.Submodule.homOfLE h)).val.app (op V) t =
      (cokernel (DCAG.SheafOfModules.Submodule.homOfLE h)).val.map f.op g from ht]
  exact smul_cokernelπ_homOfLE_app_eq_zero I h hs (op V) _ (I.map_mem f.op ha) t

end Quotient

end DCAG.Sites

end
