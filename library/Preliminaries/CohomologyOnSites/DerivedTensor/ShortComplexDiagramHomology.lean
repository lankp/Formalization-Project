/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ShortComplexDiagramHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Preliminaries.MoreOnAlgebra.HomologyColimit

/-!
# Homology of a diagram of short complexes

Taking homology of a diagram of short complexes termwise agrees with taking the homology of the
corresponding short complex of diagrams. The two descriptions are exchanged by
`CategoryTheory.ShortComplex.FunctorEquivalence`, and the comparison is `mapHomologyIso` at each
evaluation functor.

The statement mentions only an abelian category and an index category, so it is collected here
rather than restated by each development that needs it.

## Main results

The comparison isomorphism itself is `DCAG.HomologyColimit.compHomologyFunctorIso`; this file
records the colimit-preservation statements it yields.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology

universe v u

/-! ### Coproducts split along a sum of index types

These mention only a category with the relevant (co)limits, so they are collected here rather
than restated by each resolution that needs them. -/

/-- A coproduct of an empty family is initial. -/
public noncomputable def isInitial_coproduct_of_isEmpty {C : Type*} [Category C]
    {I : Type*} [IsEmpty I] (F : I → C) [HasCoproduct F] : IsInitial (∐ F) := by
  refine IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc (fun i ↦ isEmptyElim i)) ?_
  intro Y f
  exact colimit.hom_ext (fun i ↦ isEmptyElim i.as)

/-- A coproduct indexed by a sum type is the biproduct of its two partial coproducts. -/
public noncomputable def coproductSumIso {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] {α β : Type*} (H : α ⊕ β → C) [HasCoproduct H]
    [HasCoproduct (fun a ↦ H (Sum.inl a))] [HasCoproduct (fun b ↦ H (Sum.inr b))] :
    (∐ H) ≅ (∐ fun a ↦ H (Sum.inl a)) ⊞ (∐ fun b ↦ H (Sum.inr b)) := by
  let F : α → C := fun a ↦ H (Sum.inl a)
  let G : β → C := fun b ↦ H (Sum.inr b)
  let c : Cofan H := Cofan.mk ((∐ F) ⊞ (∐ G)) (fun
    | Sum.inl a => Sigma.ι F a ≫ biprod.inl
    | Sum.inr b => Sigma.ι G b ≫ biprod.inr)
  have hc : IsColimit c := by
    refine Cofan.IsColimit.mk c (fun s ↦ biprod.desc
      (Sigma.desc fun a ↦ (show F a ⟶ s.pt from s.inj (Sum.inl a)))
      (Sigma.desc fun b ↦ (show G b ⟶ s.pt from s.inj (Sum.inr b)))) ?_ ?_
    · intro s j
      cases j with
      | inl a =>
          change (Sigma.ι F a ≫ biprod.inl) ≫ _ = _
          rw [Category.assoc, biprod.inl_desc, Sigma.ι_comp_desc]
      | inr b =>
          change (Sigma.ι G b ≫ biprod.inr) ≫ _ = _
          rw [Category.assoc, biprod.inr_desc, Sigma.ι_comp_desc]
    · intro s m hm
      refine biprod.hom_ext' _ _ (colimit.hom_ext fun a ↦ ?_) (colimit.hom_ext fun b ↦ ?_)
      · have h := hm (Sum.inl a.as)
        change (Sigma.ι F a.as ≫ biprod.inl) ≫ m = s.inj (Sum.inl a.as) at h
        change Sigma.ι F a.as ≫ biprod.inl ≫ m = _
        rw [biprod.inl_desc, Sigma.ι_comp_desc]
        simpa only [Category.assoc] using h
      · have h := hm (Sum.inr b.as)
        change (Sigma.ι G b.as ≫ biprod.inr) ≫ m = s.inj (Sum.inr b.as) at h
        change Sigma.ι G b.as ≫ biprod.inr ≫ m = _
        rw [biprod.inr_desc, Sigma.ι_comp_desc]
        simpa only [Category.assoc] using h
  exact IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc

end DCAG.Cohomology

end
