/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Representable/CoproductYonedaDesc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# The morphism of presheaves of a covering

A family of morphisms `U i ⟶ X` gives a morphism `∐ h_{U i} ⟶ h_X` of presheaves of sets. It is
locally surjective when the family is a covering.

## Main definitions

* `coprodYonedaDesc`: the morphism.

## Main results

* `isLocallySurjective_coprodYonedaDesc`: a covering `U i ⟶ X` gives a locally surjective morphism
  `∐ h_{U i} ⟶ h_X` ([Stacks, Tag 00WT]).

## References

* [Stacks Project, Tag 00WT](https://stacks.math.columbia.edu/tag/00WT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

/-- The morphism `∐ h_{U i} ⟶ h_X` of presheaves of sets of a family of morphisms `f i : U i ⟶ X`.
-/
noncomputable def coprodYonedaDesc
    {C : Type u} [Category.{v} C]
    {I : Type v} (U : I → C) (X : C) (f : ∀ i, U i ⟶ X) :
    (∐ fun i ↦ yoneda.obj (U i)) ⟶ yoneda.obj X :=
  Sigma.desc fun i ↦ yoneda.map (f i)

/-- For a covering `f i : U i ⟶ X` the morphism `∐ h_{U i} ⟶ h_X` of presheaves of sets is locally
surjective. -/
@[stacks 00WT]
theorem isLocallySurjective_coprodYonedaDesc
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {I : Type v} (U : I → C) (X : C) (f : ∀ i, U i ⟶ X)
    (hf : Sieve.generate (Presieve.ofArrows U f) ∈ J X) :
    Presheaf.IsLocallySurjective J (coprodYonedaDesc U X f) := by
  refine ⟨?_⟩
  intro V s
  refine J.superset_covering ?_ (J.pullback_stable s hf)
  rintro W g ⟨Y, h, k, ⟨i⟩, hcomp⟩
  refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (U i)) i).app (op W) h, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coprodYonedaDesc, Sigma.ι_comp_desc]
  exact hcomp
