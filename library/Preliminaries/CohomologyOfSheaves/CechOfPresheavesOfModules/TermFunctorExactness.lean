/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechOfPresheavesOfModules/TermFunctorExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Exactness of products of functors

A product of functors into an abelian category with exact products preserves the finite limits and
colimits that its factors preserve.  Categories of modules have exact products.

## Main results

* `moduleCat_hasExactLimitsOfShape_discrete`: products of modules are exact (AB4*).
* `piObj_preservesFiniteLimits`, `piObj_preservesFiniteColimits`: into a category with exact
  products, a product of functors preserving finite limits (resp. colimits) preserves them.

## References

* [Stacks Project, Tag 01EJ](https://stacks.math.columbia.edu/tag/01EJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

/-- The auxiliary functor `A ⥤ (Discrete J ⥤ B)` sending `a` to the discrete
diagram `j ↦ (F j).obj a`. Composing with `lim` recovers `∏ᶜ F`. -/
@[simps]
def piDiscreteFunctor {J A B : Type*} [Category A] [Category B]
    (F : J → (A ⥤ B)) : A ⥤ (Discrete J ⥤ B) where
  obj a := Discrete.functor (fun j ↦ (F j).obj a)
  map {a a'} f := Discrete.natTrans (fun j ↦ (F j.as).map f)
  map_id a := by
    ext ⟨j⟩
    simp [Discrete.natTrans]
  map_comp f g := by
    ext ⟨j⟩
    simp [Discrete.natTrans]

section PiPreserves
open Limits

variable {J A B : Type*} [Category A] [Category B] [HasProducts B]

/-- The diagram `Discrete.functor F ⋙ (evaluation A B).obj a` agrees with the
discrete diagram `j ↦ (F j).obj a`. -/
def piDiscreteDiagIso (F : J → (A ⥤ B)) (a : A) :
    Discrete.functor F ⋙ (evaluation A B).obj a ≅ (piDiscreteFunctor F).obj a :=
  Discrete.natIso (fun _ ↦ Iso.refl _)

/-- Each evaluation of `piDiscreteFunctor F` recovers `F j`. -/
@[simps!]
def piDiscreteFunctorCompEval (F : J → (A ⥤ B)) (j : J) :
    piDiscreteFunctor F ⋙ (evaluation (Discrete J) B).obj ⟨j⟩ ≅ F j :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- If every `F j` preserves finite limits, then so does `piDiscreteFunctor F`. -/
instance piDiscreteFunctor_preservesFiniteLimits (F : J → (A ⥤ B))
    [∀ j, PreservesFiniteLimits (F j)] :
    PreservesFiniteLimits (piDiscreteFunctor F) :=
  ⟨fun _ _ _ ↦ preservesLimitsOfShape_of_evaluation _ _
    fun ⟨j⟩ ↦ preservesLimitsOfShape_of_natIso (piDiscreteFunctorCompEval F j).symm⟩

/-- If every `F j` preserves finite colimits, then so does `piDiscreteFunctor F`. -/
instance piDiscreteFunctor_preservesFiniteColimits (F : J → (A ⥤ B))
    [∀ j, PreservesFiniteColimits (F j)] :
    PreservesFiniteColimits (piDiscreteFunctor F) :=
  ⟨fun _ _ _ ↦ preservesColimitsOfShape_of_evaluation _ _
    fun ⟨j⟩ ↦ preservesColimitsOfShape_of_natIso (piDiscreteFunctorCompEval F j).symm⟩

/-- `∏ᶜ F` is naturally isomorphic to `piDiscreteFunctor F ⋙ lim`. -/
noncomputable def piObjIsoCompLim (F : J → (A ⥤ B)) :
    (∏ᶜ F : A ⥤ B) ≅ piDiscreteFunctor F ⋙ lim :=
  NatIso.ofComponents
    (fun a ↦
      (preservesLimitIso ((evaluation A B).obj a) (Discrete.functor F)) ≪≫
        HasLimit.isoOfNatIso (piDiscreteDiagIso F a))
    (by
      intro a a' f
      apply limit.hom_ext
      intro ⟨j⟩
      have h := limMap_π ((piDiscreteFunctor F).map f) ⟨j⟩
      simp only [Iso.trans_hom, Category.assoc, Functor.comp_map, lim_map, h,
        HasLimit.isoOfNatIso_hom_π, HasLimit.isoOfNatIso_hom_π_assoc,
        preservesLimitIso_hom_π_assoc, evaluation_obj_map, NatTrans.naturality_assoc]
      exact congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm))

variable [HasFiniteColimits B] [HasExactLimitsOfShape (Discrete J) B]

/-- A product of finite-limit-preserving functors preserves finite limits. -/
instance piObj_preservesFiniteLimits (F : J → (A ⥤ B))
    [∀ j, PreservesFiniteLimits (F j)] :
    PreservesFiniteLimits (∏ᶜ F : A ⥤ B) :=
  preservesFiniteLimits_of_natIso (piObjIsoCompLim F).symm

/-- A product of finite-colimit-preserving functors into a category `B` with exact products
preserves finite colimits. -/
instance piObj_preservesFiniteColimits (F : J → (A ⥤ B))
    [∀ j, PreservesFiniteColimits (F j)] :
    PreservesFiniteColimits (∏ᶜ F : A ⥤ B) :=
  preservesFiniteColimits_of_natIso (piObjIsoCompLim F).symm

end PiPreserves

universe u_ML u_R

/-- Grothendieck's axiom AB4* for module categories: `ModuleCat R` has exact products, i.e. for
every index type `J` the limit functor over `Discrete J` preserves finite colimits. -/
instance moduleCat_hasExactLimitsOfShape_discrete (R : Type u_R) [Ring R] (J : Type) :
    HasExactLimitsOfShape (Discrete J) (ModuleCat.{u_ML} R) := by
  refine @hasExactLimitsOfShape_of_preservesEpi (ModuleCat.{u_ML} R) _ _ (Discrete J) _ _
    ⟨fun {F G} η hη ↦ ?_⟩
  rw [NatTrans.epi_iff_epi_app] at hη
  rw [ModuleCat.epi_iff_surjective]
  intro y
  choose g hg using fun j ↦
    (ModuleCat.epi_iff_surjective (η.app j)).1 (hη j) (ConcreteCategory.hom (limit.π G j) y)
  have hL := isLimitOfPreserves (forget (ModuleCat.{u_ML} R)) (limit.isLimit F)
  have hsec : g ∈ (F ⋙ forget (ModuleCat.{u_ML} R)).sections := by
    rintro ⟨j⟩ ⟨j'⟩ ⟨⟨(rfl : j = j')⟩⟩
    simp
  refine ⟨(Types.isLimitEquivSections hL).symm ⟨g, hsec⟩, ?_⟩
  apply Concrete.isLimit_ext G (limit.isLimit G)
  intro j
  have hpa : ConcreteCategory.hom (limit.π F j)
      ((Types.isLimitEquivSections hL).symm ⟨g, hsec⟩) = g j :=
    Types.isLimitEquivSections_symm_apply hL ⟨g, hsec⟩ j
  have key := ConcreteCategory.congr_hom (limMap_π η j)
    ((Types.isLimitEquivSections hL).symm ⟨g, hsec⟩)
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hpa, hg j] at key
