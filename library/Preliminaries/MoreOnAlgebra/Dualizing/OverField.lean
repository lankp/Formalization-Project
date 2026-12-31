/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/OverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit

/-!
# Simple objects of the derived category of a field

An object of the derived category of a field with bounded cohomology is the direct sum of its
cohomology, each group in its degree.  If it is simple, it is a shift of the field.

## Main results

* `Dualizing.iso_coproduct_homology_field`: the first statement.
* `Dualizing.simple_bounded_iso_shift_field`: the second statement.

## References

* [Stacks Project, Tag 0A7L](https://stacks.math.columbia.edu/tag/0A7L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- The cohomology `H^n(M)` in degree `n`. It is an abbreviation, since the statements use the
expression. -/
private noncomputable abbrev homologySummand {k : Type u} [Field k]
    (M : DerivedCategory (ModuleCat.{max v u} k)) (n : ℤ) :
    DerivedCategory (ModuleCat.{max v u} k) :=
  (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) n).obj
    ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) n).obj M)

/-- An object of the derived category of a field with cohomology in `[a, b]` is the direct sum of
its cohomology groups, each in its degree. -/
theorem iso_coproduct_homology_field
    {k : Type u} [Field k]
    (M : DerivedCategory (ModuleCat.{max v u} k)) (a b : ℤ)
    [M.IsGE a] [M.IsLE b] :
    Nonempty (M ≅ ∐ fun n : Set.Icc a b ↦
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} k) n.1).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) n.1).obj M)) := by
  classical
  obtain ⟨j⟩ :=
    DerivedCategory.nonempty_iso_biproduct_singleFunctor_obj_homology_of_forall_ext_eq_zero
      M a b (fun i _ p _ hp x ↦ by
        have : Projective
            ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj M) :=
          inferInstance
        exact x.eq_zero_of_hasProjectiveDimensionLT 1 (by lia))
  let q : (Finset.Icc a b : Finset ℤ) ≃ Set.Icc a b :=
    { toFun := fun i ↦ ⟨i, Finset.mem_Icc.mp i.property⟩
      invFun := fun i ↦ ⟨i, Finset.mem_Icc.mpr i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let G := fun n : Set.Icc a b ↦ homologySummand M n.1
  exact ⟨j ≪≫ biproduct.whiskerEquiv (g := G) q (fun _ ↦ Iso.refl _) ≪≫
    biproduct.isoCoproduct G⟩

/-- A simple direct sum over a finite set of degrees is one of its summands. -/
private theorem exists_isIso_sigma_ι {C ι : Type*} [Category* C] [Preadditive C] (G : ι → C)
    [HasCoproduct G] [Simple (∐ G)] : ∃ n, IsIso (Sigma.ι G n) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Sigma.ι G n ≠ 0 := by
    by_contra h
    push Not at h
    exact Simple.not_isZero (∐ G)
      ((IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun n ↦ by simp [h]))
  have : IsSplitMono (Sigma.ι G n) := IsSplitMono.mk'
    ⟨Sigma.desc (Pi.single n (𝟙 (G n))), by simp⟩
  exact ⟨n, isIso_of_mono_of_nonzero hn⟩

/-- A functor out of the vector spaces over a field preserves monomorphisms, since they split. -/
private theorem preservesMonomorphisms_of_field {k : Type u} [Field k] {C : Type*} [Category* C]
    (F : ModuleCat.{max v u} k ⥤ C) : F.PreservesMonomorphisms where
  preserves f hf := by
    have : IsSplitMono f := IsSplitMono.mk' ⟨ModuleCat.ofHom f.hom.leftInverse,
      ModuleCat.hom_ext (LinearMap.leftInverse_comp_of_inj
        (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf)))⟩
    infer_instance

/-- A simple object of the derived category of a field with bounded cohomology is a shift of the
field. -/
theorem simple_bounded_iso_shift_field
    {k : Type u} [Field k]
    (M : DerivedCategory (ModuleCat.{max v u} k)) (a b : ℤ)
    [M.IsGE a] [M.IsLE b] [Simple M] :
    ∃ n : ℤ, Nonempty
      (M ≅ ((DerivedCategory.singleFunctor (ModuleCat.{max v u} k) 0).obj
        (ModuleCat.of k (ULift.{v} k)))⟦n⟧) := by
  obtain ⟨e⟩ := iso_coproduct_homology_field M a b
  let G := fun n : Set.Icc a b ↦ homologySummand M n.1
  have : Simple (∐ G) := Simple.of_iso e.symm
  obtain ⟨n, hn⟩ := exists_isIso_sigma_ι G
  let j : M ≅ G n := e ≪≫ (asIso (Sigma.ι G n)).symm
  have : Simple (G n) := Simple.of_iso j.symm
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) n.1).obj M
  let F := DerivedCategory.singleFunctor (ModuleCat.{max v u} k) n.1
  have := preservesMonomorphisms_of_field F
  have : Simple H := F.simple_of_simple_obj H
  have hrank : Module.finrank k H = 1 :=
    isSimpleModule_iff_finrank_eq_one.mp inferInstance
  have hfin : Module.finrank k (ULift.{v} k) = 1 := by simp
  let unitM : ModuleCat.{max v u} k := ModuleCat.of k (ULift.{v} k)
  let h : H ≅ unitM :=
    (LinearEquiv.ofFinrankEq H (ULift.{v} k) (hrank.trans hfin.symm)).toModuleIso
  let shiftIso :=
    ((DerivedCategory.singleFunctors (ModuleCat.{max v u} k)).shiftIso
      (-n.1) n.1 0 (by simp)).app unitM
  exact ⟨-n.1, ⟨j ≪≫ F.mapIso h ≪≫ shiftIso.symm⟩⟩

end Dualizing
