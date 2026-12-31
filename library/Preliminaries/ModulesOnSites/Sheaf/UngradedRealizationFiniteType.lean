/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.ModulesOnSites.Sheaf.GradedFiniteType
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealizationModule
import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit

/-!
# The module of a graded module of finite type is of finite type
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.SheafOfModules

section Sheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{w}} {R : Sheaf J RingCat.{w}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The morphism from a presheaf of modules to its sheafification. -/
noncomputable abbrev sheafificationUnit (M₀ : PresheafOfModules.{w} R₀) :
    M₀ ⟶ (PresheafOfModules.restrictScalars α).obj
      ((_root_.SheafOfModules.forget R).obj ((PresheafOfModules.sheafification.{w} α).obj M₀)) :=
  (PresheafOfModules.sheafificationAdjunction α).unit.app M₀

/-- The image of a section in the sheafification. -/
noncomputable abbrev sheafifyUnitSection (M₀ : PresheafOfModules.{w} R₀) {U : C}
    (x : M₀.obj (op U)) :
    (((PresheafOfModules.sheafification.{w} α).obj M₀).val.obj (op U) : Type w) :=
  (sheafificationUnit α M₀).app (op U) x

/-- The images of generators generate the sheafification. -/
theorem generates_sheafification (M₀ : PresheafOfModules.{w} R₀) {U : C} {n : ℕ}
    (s : Fin n → M₀.obj (op U)) (hs : PresheafOfModules.Generates J M₀ s) :
    PresheafOfModules.Generates J ((PresheafOfModules.sheafification.{w} α).obj M₀).val
      (fun i ↦ sheafifyUnitSection α M₀ (s i)) := by
  classical
  intro V f t
  refine exists_cover_comb_of_bind _ f t
    (Presheaf.imageSieve_mem J (CategoryTheory.toSheafify J M₀.presheaf) t) ?_
  intro W g hg
  obtain ⟨p, hp⟩ := hg
  obtain ⟨T, hT, hTgen⟩ := hs W (g ≫ f) p
  refine ⟨T, hT, fun Z k hk ↦ ?_⟩
  obtain ⟨a, ha⟩ := hTgen Z k hk
  refine ⟨fun i ↦ α.app (op Z) (a i), ?_⟩
  have h2 : ∑ i, a i • M₀.restrictₛₗ ((k ≫ g) ≫ f).op (s i) = M₀.restrictₛₗ k.op p := by
    rw [Category.assoc]; exact ha
  have h3 := congrArg ((sheafificationUnit α M₀).app (op Z)) h2
  rw [map_sum] at h3
  refine Eq.trans ?_ (h3.trans ?_)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, show (sheafificationUnit α M₀).app (op Z) (M₀.restrictₛₗ ((k ≫ g) ≫ f).op (s i))
      = _ from PresheafOfModules.naturality_apply (sheafificationUnit α M₀) ((k ≫ g) ≫ f).op (s i)]
    rfl
  · refine (PresheafOfModules.naturality_apply (sheafificationUnit α M₀) k.op p).trans ?_
    exact congrArg
      (fun y ↦ ((PresheafOfModules.sheafification.{w} α).obj M₀).val.restrictₛₗ k.op y) hp
      |>.trans (restrict_restrict g k t)

/-- The sheafification of a presheaf of modules of finite type is of finite type. -/
theorem isFiniteType_presheaf_sheafification (M₀ : PresheafOfModules.{w} R₀)
    (h : PresheafOfModules.IsFiniteType J M₀) :
    PresheafOfModules.IsFiniteType J ((PresheafOfModules.sheafification.{w} α).obj M₀).val := by
  obtain ⟨I, U, hU, hgen⟩ := h.exists_generators
  refine ⟨I, U, hU, fun i ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := hgen i
  exact ⟨n, fun j ↦ sheafifyUnitSection α M₀ (s j), generates_sheafification α M₀ s hs⟩

end Sheafification

end DCAG.SheafOfModules

namespace SheafOfModules.GradedModule

open DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {A : SheafOfModules.GradedAlgebra.{w, w} R} [A.IsCommutative]
  (M : SheafOfModules.GradedModule.{w, w, w} A)

omit [A.IsCommutative] in
/-- The inclusion in the direct sum respects equalities of degrees. -/
theorem incl_castHom {i j : ℤ} (h : i = j) (X : Cᵒᵖ) (y : (M.piece i).val.obj X) :
    M.toPresheafGradedModule.incl i y =
      M.toPresheafGradedModule.incl j (SheafOfModules.castHom M.piece h X y) := by
  subst h
  rw [SheafOfModules.castHom_rfl]

omit [A.IsCommutative] in
/-- The inclusion in the direct sum respects finite sums. -/
theorem sum_incl {k : ℕ} (n : ℤ) (X : Cᵒᵖ) (y : Fin k → (M.piece n).val.obj X) :
    ∑ a, M.toPresheafGradedModule.incl n (y a) =
      M.toPresheafGradedModule.incl n (∑ a, y a) :=
  (map_sum (DirectSum.of (fun j : ℤ ↦ ((M.piece j).val.obj X : Type w)) n) y Finset.univ).symm

/-- Generators of a graded module generate the homogeneous sections over the direct sum of the
algebra. -/
theorem generatesHomogeneous_of_generates {U : C} {k : ℕ} (d : Fin k → ℤ)
    (s : ∀ a, (M.piece (d a)).val.obj (op U)) (hs : M.Generates (J := J) d s) :
    M.toPresheafGradedModule.GeneratesHomogeneous J d s := by
  intro n V f x
  obtain ⟨S, hS, hcomb⟩ := (M.generates_iff_combinationSieve_mem d s).mp hs n V f x
  refine ⟨S, hS, fun W g hg ↦ ?_⟩
  obtain ⟨c, hc⟩ := hcomb W g hg
  refine ⟨fun a ↦ A.toPresheafGradedAlgebra.incl (n - d a) (c a), ?_⟩
  have hterm : ∀ a : Fin k,
      A.toPresheafGradedAlgebra.incl (n - d a) (c a) •
          M.toPresheafGradedModule.totalRestrict (g ≫ f).op
            (M.toPresheafGradedModule.incl (d a) (s a)) =
        M.toPresheafGradedModule.incl n
          (M.smulSection n ((M.piece (d a)).val.restrictₛₗ (g ≫ f).op (s a)) (c a)) := by
    intro a
    rw [DCAG.GradedModule.totalRestrict_incl, DCAG.GradedModule.incl_smul_incl,
      M.smulSection_apply]
    exact incl_castHom M (show d a + (n - d a) = n by lia) (op W) _
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, sum_incl, hc,
    DCAG.GradedModule.totalRestrict_incl]
  rfl

/-- The direct sum of a graded module of finite type is of finite type. -/
theorem isFiniteType_presheaf_totalPresheafMod (h : M.IsFiniteType (J := J)) :
    PresheafOfModules.IsFiniteType J M.toPresheafGradedModule.totalPresheafMod := by
  obtain ⟨I, U, hU, hgen⟩ := h.exists_generators
  refine DCAG.GradedModule.isFiniteType_totalPresheafMod
    (M := M.toPresheafGradedModule) J ⟨I, U, hU, fun i ↦ ?_⟩
  obtain ⟨k, d, s, hs⟩ := hgen i
  exact ⟨k, d, s, generatesHomogeneous_of_generates M d s hs⟩

section Sheaf

variable [HasSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The sheafified direct sum of a graded module of finite type is of finite type, on sections. -/
theorem isFiniteType_presheaf_ungradedSheaf (h : M.IsFiniteType (J := J)) :
    PresheafOfModules.IsFiniteType J M.ungradedSheaf.val :=
  isFiniteType_presheaf_sheafification (A.toPresheafGradedAlgebra.toTotalSheaf J)
    M.toPresheafGradedModule.totalPresheafMod (isFiniteType_presheaf_totalPresheafMod M h)

/-- The sheafified direct sum of a graded module of finite type is of finite type. -/
theorem isFiniteType_ungradedSheaf
    [∀ Z : C, HasWeakSheafify (J.over Z) AddCommGrpCat.{w}]
    [∀ Z : C, (J.over Z).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (h : M.IsFiniteType (J := J)) : M.ungradedSheaf.IsFiniteType :=
  _root_.SheafOfModules.isFiniteType_of_presheaf_isFiniteType M.ungradedSheaf
    (isFiniteType_presheaf_ungradedSheaf M h)

end Sheaf

end SheafOfModules.GradedModule
