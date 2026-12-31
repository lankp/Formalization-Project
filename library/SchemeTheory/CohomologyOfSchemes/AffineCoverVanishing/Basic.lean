/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoverVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.MayerVietoris
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Preliminaries.CohomologyOfSheaves.Cohomology.UniformVanishing.SheafComparison
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives

/-!
# Vanishing of cohomology above the size of an affine covering

The cohomology of a quasi-coherent module over an open subset which is covered by `t` affine opens
vanishes in the degrees `n ≥ t`, if the affine opens belong to a family of affine opens stable under
intersection.

## Main results

* `DCAG.Cohomology.AffineCover.isZero_hgroup_of_infClosed_cover`: this statement.

## References

* [Stacks Project, Tag 01XI](https://stacks.math.columbia.edu/tag/01XI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.AffineCover

universe u

variable {X : Scheme.{u}}

section Comparison

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- The derived functor of the sections over `U` on the category of modules vanishes at `F` in
degree `n` if and only if the cohomology over `U` of the abelian sheaf underlying `F` does. -/
theorem isZero_hgroup_iff_isZero_cohomologyPresheaf (U : X.Opens) (F : X.Modules) (n : ℕ) :
    IsZero (Hgroup X.ringCatSheaf U n F) ↔
      IsZero ((((SheafOfModules.toSheaf X.ringCatSheaf).obj F).cohomologyPresheaf n).obj
        (op U)) :=
  ModuleComparison.isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf
    (Opens.grothendieckTopology X) X.ringCatSheaf U n F

end Comparison

/-! ### Vanishing -/

/-- The cohomology of a module over the empty open vanishes in every degree. -/
theorem isZero_hgroup_bot (F : X.Modules) (n : ℕ) :
    IsZero (Hgroup X.ringCatSheaf (⊥ : X.Opens) n F) := by
  let _ : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := inferInstance
  exact (isZero_hgroup_iff_isZero_cohomologyPresheaf ⊥ F n).2
    (UniformVanishing.isZero_sheafCohomology_bot (T := X.toPresheafedSpace.carrier) _ n)

/-- If the cohomology of a module vanishes over two opens in degree `n + 1` and over their
intersection in degree `n`, it vanishes over their union in degree `n + 1`. -/
theorem isZero_hgroup_sup (F : X.Modules) (U V : X.Opens) (n : ℕ)
    (hU : IsZero (Hgroup X.ringCatSheaf U (n + 1) F))
    (hV : IsZero (Hgroup X.ringCatSheaf V (n + 1) F))
    (hUV : IsZero (Hgroup X.ringCatSheaf (U ⊓ V) n F)) :
    IsZero (Hgroup X.ringCatSheaf (U ⊔ V) (n + 1) F) := by
  let _ : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) := inferInstance
  rw [isZero_hgroup_iff_isZero_cohomologyPresheaf] at hU hV hUV ⊢
  exact UniformVanishing.isZero_sheafCohomology_sup (T := X.toPresheafedSpace.carrier) _
    U V n hU hV hUV

/-- Let `P` be a property of opens of `X` that is stable under intersection and implies
affineness, and let an open `W` be covered by `t` opens with property `P`. Then the cohomology of
a quasi-coherent `𝒪_X`-module over `W` vanishes in every degree at least `t`. -/
theorem isZero_hgroup_of_infClosed_cover (P : X.Opens → Prop)
    (hPinf : ∀ V W, P V → P W → P (V ⊓ W)) (hPaff : ∀ V, P V → IsAffineOpen V)
    {t : ℕ} (U : Fin t → X.Opens) (hU : ∀ i, P (U i))
    (W : X.Opens) (hcover : ⨆ i, U i = W) (F : X.Modules) [F.IsQuasicoherent]
    (n : ℕ) (hn : t ≤ n) :
    IsZero (Hgroup X.ringCatSheaf W n F) := by
  induction t generalizing W n with
  | zero =>
    obtain rfl : W = ⊥ := by simpa using hcover.symm
    exact isZero_hgroup_bot F n
  | succ t ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
    have hW : (⨆ i : Fin t, U i.succ) ⊔ U 0 = W := by
      rw [← hcover]
      exact le_antisymm (sup_le (iSup_le fun i ↦ le_iSup U i.succ) (le_iSup U 0)) (iSup_le fun i ↦
        Fin.cases le_sup_right (fun j ↦ le_sup_of_le_left (le_iSup (fun j ↦ U j.succ) j)) i)
    rw [← hW]
    refine isZero_hgroup_sup F _ _ n (ih (fun i ↦ U i.succ) (fun i ↦ hU i.succ) _ rfl _ (by lia))
      (DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F _ (hPaff _ (hU 0)) _ n.succ_pos) ?_
    exact ih (fun i ↦ U i.succ ⊓ U 0) (fun i ↦ hPinf _ _ (hU i.succ) (hU 0)) _
      (iSup_inf_eq _ _).symm n (by lia)

end DCAG.Cohomology.AffineCover

end
