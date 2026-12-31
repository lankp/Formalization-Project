/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EvaluationConservative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# Isomorphisms of sheaves of modules on sections

## References

* [Stacks Project, Tag 03A4](https://stacks.math.columbia.edu/tag/03A4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SheafOfModulesEvaluation

universe u v m r

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{r})

/-- The functor of sections of sheaves of modules over an object is additive. -/
instance evaluation_additive (U : Cᵒᵖ) : (SheafOfModules.evaluation.{m} R U).Additive :=
  inferInstanceAs
    (SheafOfModules.forget.{m} R ⋙ PresheafOfModules.evaluation R.obj U).Additive

/-- A morphism of sheaves of modules is an isomorphism if it is one on the sections over every
object. -/
lemma isIso_of_forall_isIso_evaluation {M N : SheafOfModules.{m} R} (f : M ⟶ N)
    (h : ∀ U : Cᵒᵖ, IsIso ((SheafOfModules.evaluation.{m} R U).map f)) : IsIso f := by
  have hb : ∀ U : Cᵒᵖ,
      Function.Bijective (((SheafOfModules.forget.{m} R).map f).app U) := fun U ↦
    have := h U
    ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation.{m} R U).map f)
  have : Mono ((SheafOfModules.forget.{m} R).map f) :=
    PresheafOfModules.mono_of_injective fun X ↦ (hb X).1
  have : Epi ((SheafOfModules.forget.{m} R).map f) :=
    PresheafOfModules.epi_of_surjective fun X ↦ (hb X).2
  have : IsIso ((SheafOfModules.forget.{m} R).map f) := isIso_of_mono_of_epi _
  exact isIso_of_reflects_iso f (SheafOfModules.forget.{m} R)

end DCAG.SheafOfModulesEvaluation
