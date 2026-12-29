/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/HomToInjectiveSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Morphisms into an injective object placed in one degree

Let `C` be an abelian category, `E` an injective object and `i` an integer. For every object `X`
of `D(C)`, taking degree-`i` cohomology is a bijection from morphisms `X ⟶ E[-i]` (the object
`E` placed in degree `i`) to morphisms `Hⁱ(X) ⟶ E`. The bijection is natural in `X`, being
induced by the functor `Hⁱ`.

## Implementation notes

The complex `E[-i]` is K-injective, so morphisms into it from a complex `K` are homotopy classes
of chain maps; a chain map `K ⟶ E[-i]` is a map `Kⁱ ⟶ E` killing the boundaries, it is
null-homotopic exactly when it kills the cycles, and every map `Hⁱ(K) ⟶ E` extends to `Kⁱ` by
injectivity of `E`.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits HomologicalComplex

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CochainComplex

/-- Every term of an injective object placed in degree `i` is injective. -/
private instance injective_singleFunctor_obj_X (E : C) [Injective E] (i j : ℤ) :
    Injective (((CochainComplex.singleFunctor C i).obj E).X j) :=
  inferInstanceAs (Injective (((single C (ComplexShape.up ℤ) i).obj E).X j))

end CochainComplex

namespace DerivedCategory

variable [HasDerivedCategory.{w} C]

/-- Morphisms in `D(C)` into a K-injective complex all come from chain maps. -/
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
