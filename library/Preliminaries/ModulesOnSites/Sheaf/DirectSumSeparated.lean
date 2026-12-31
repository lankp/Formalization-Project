/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DirectSumSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealization
import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum

/-!
# The direct sum of the pieces of a sheaf of graded algebras is a separated presheaf
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w

namespace DCAG

section DirectSum

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  (P : ι → PresheafOfModules.{w} R)

/-- The components of the restriction of a sum are the restrictions of its components. -/
lemma directSumRestrict_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (z : DirectSumType P X) (i : ι) :
    directSumRestrict P f z i = sectionRestrict (P i) f (z i) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of j y =>
    rw [directSumRestrict_of]
    rcases eq_or_ne i j with rfl | hij
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hij, DirectSum.of_eq_of_ne _ _ _ hij, map_zero]
  | add z z' hz hz' =>
    rw [map_add, DirectSum.add_apply, hz, hz', DirectSum.add_apply, map_add]

variable (J : GrothendieckTopology C)
  (hsep : ∀ i, Presheaf.IsSeparated J ((PresheafOfModules.toPresheaf R).obj (P i)))

include hsep in
/-- Two sections of the direct sum of separated presheaves that agree on a covering sieve are equal.
-/
theorem directSum_section_ext {X : C} (S : Sieve X) (hS : S ∈ J X)
    (x y : DirectSumType P (op X))
    (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → directSumRestrict P f.op x = directSumRestrict P f.op y) :
    x = y := by
  refine DirectSum.ext fun i ↦ ?_
  refine hsep i X S hS (x i) (y i) fun Y f hf ↦ ?_
  have key := congrArg (fun z : DirectSumType P (op Y) ↦ z i) (h f hf)
  rwa [directSumRestrict_apply, directSumRestrict_apply] at key

end DirectSum

namespace GradedAlgebra

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  [AddMonoid ι] {P : ι → PresheafOfModules.{w} R} (A : GradedAlgebra P)
  (J : GrothendieckTopology C) [HasSheafify J RingCat.{w}]
  (hsep : ∀ i, Presheaf.IsSeparated J ((PresheafOfModules.toPresheaf R).obj (P i)))

omit [HasSheafify J RingCat.{w}] in
include hsep in
/-- The direct sum of a graded algebra with separated pieces is a separated presheaf of rings. -/
theorem isSeparated_totalPresheaf :
    Presieve.IsSeparated J (A.totalPresheaf ⋙ CategoryTheory.forget RingCat.{w}) :=
  fun _ S hS _ t₁ t₂ h₁ h₂ ↦
    directSum_section_ext P J hsep S hS t₁ t₂ fun _ f hf ↦ (h₁ f hf).trans (h₂ f hf).symm

include hsep in
/-- The direct sum of a graded algebra with separated pieces embeds in its sheafification. -/
theorem injective_totalUnit (hli : Presheaf.IsLocallyInjective J (A.toTotalSheaf J))
    (X : Cᵒᵖ) : Function.Injective (A.totalUnit J X) :=
  (Presheaf.isLocallyInjective_iff_injective_of_separated J (A.toTotalSheaf J)
    (A.isSeparated_totalPresheaf J hsep)).1 hli X

end GradedAlgebra

end DCAG

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J RingCat.{w}] (A : GradedAlgebra.{w, w} R)

omit [HasSheafify J RingCat.{w}] in
/-- A piece of a sheaf of graded algebras is a separated presheaf. -/
theorem isSeparated_piece (i : ℤ) :
    Presheaf.IsSeparated J ((PresheafOfModules.toPresheaf R.obj).obj (A.piece i).val) :=
  (A.piece i).isSheaf.isSeparated

/-- The direct sum of a sheaf of graded algebras embeds in its sheafification. -/
theorem injective_ungradedUnit
    (hli : Presheaf.IsLocallyInjective J (A.toPresheafGradedAlgebra.toTotalSheaf J))
    (X : Cᵒᵖ) : Function.Injective (A.toPresheafGradedAlgebra.totalUnit J X) :=
  A.toPresheafGradedAlgebra.injective_totalUnit J A.isSeparated_piece hli X

/-- `ungradedIncl` is additive. -/
theorem ungradedIncl_add (n : ℤ) (U : Cᵒᵖ) (x y : (A.piece n).val.obj U) :
    A.ungradedIncl n (x + y) = A.ungradedIncl n x + A.ungradedIncl n y :=
  A.toPresheafGradedAlgebra.inclSheaf_add J n x y

/-- `ungradedIncl` is linear. -/
theorem ungradedIncl_smul (n : ℤ) (U : Cᵒᵖ) (r : R.obj.obj U) (x : (A.piece n).val.obj U) :
    A.ungradedIncl n (r • x) =
      (A.ungradedStructureMap.hom.app U).hom r * A.ungradedIncl n x := by
  have h1 : A.toPresheafGradedAlgebra.incl n (r • x) =
      A.toPresheafGradedAlgebra.structureMap U r * A.toPresheafGradedAlgebra.incl n x := by
    rw [A.toPresheafGradedAlgebra.incl_smul,
      A.toPresheafGradedAlgebra.smul_eq_structureMap_mul]
  change A.toPresheafGradedAlgebra.totalUnit J U (A.toPresheafGradedAlgebra.incl n (r • x)) = _
  rw [h1]
  exact (map_mul ..)

/-- `ungradedIncl` takes `r • 1` to the image of `r`. -/
theorem ungradedIncl_smul_one (U : Cᵒᵖ) (r : R.obj.obj U) :
    A.ungradedIncl 0 (r • A.one.eval U) = (A.ungradedStructureMap.hom.app U).hom r := by
  rw [A.ungradedIncl_smul, A.ungradedIncl_one, _root_.mul_one]

/-- `ungradedIncl` commutes with restriction. -/
theorem ungradedIncl_naturality {U V : Cᵒᵖ} (f : U ⟶ V) (n : ℤ) (x : (A.piece n).val.obj U) :
    (A.ungradedSheaf.obj.map f).hom (A.ungradedIncl n x) =
      A.ungradedIncl n (DCAG.sectionRestrict (A.piece n).val f x) :=
  A.toPresheafGradedAlgebra.totalSheafRestrict_inclSheaf J f n x

end SheafOfModules.GradedAlgebra
