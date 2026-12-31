/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/HomToInjectiveSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Morphisms into a K-injective complex

## Main results

* `DerivedCategory.Q_map_surjective_of_isKInjective`: every morphism of the derived category into a
  K-injective complex is the image of a morphism of complexes.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits HomologicalComplex

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CochainComplex

/-- The terms of the complex with an injective object in degree `i` are injective. -/
instance injective_singleFunctor_obj_X (E : C) [Injective E] (i j : ℤ) :
    Injective (((CochainComplex.singleFunctor C i).obj E).X j) :=
  inferInstanceAs (Injective (((single C (ComplexShape.up ℤ) i).obj E).X j))

end CochainComplex

namespace DerivedCategory

variable [HasDerivedCategory.{w} C]

/-- Every morphism of the derived category into a K-injective complex is the image of a morphism of
complexes. -/
theorem Q_map_surjective_of_isKInjective (K L : CochainComplex C ℤ) [L.IsKInjective] :
    Function.Surjective (Q.map : (K ⟶ L) → (Q.obj K ⟶ Q.obj L)) := by
  intro ψ
  obtain ⟨g', hg'⟩ := (CochainComplex.IsKInjective.Qh_map_bijective _ L).surjective
    ((quotientCompQhIso C).hom.app K ≫ ψ ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map_surjective g'
  refine ⟨g, ?_⟩
  have h := quotientCompQhIso_hom_naturality g
  rw [hg'] at h
  simpa using h.symm

end DerivedCategory
