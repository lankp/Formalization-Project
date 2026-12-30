/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RegularAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import Preliminaries.MoreOnAlgebra.Perfect.Regular

/-!
# Perfect objects over a regular ring, at an arbitrary derived-category model

`HasDerivedCategory.{w} C` is a chosen localization of `CochainComplex C ℤ` at the
quasi-isomorphisms, with morphisms in `Type w`. This file shows that the comparison equivalence
`DCAG.Perfect.derivedEquivalence` of two chosen models identifies their cohomology functors
and the bounds of their canonical t-structures, and deduces the characterisation of perfect
objects over a regular ring at an arbitrary chosen derived category.

## Main definitions

* `DCAG.DerivedModel.modelEquivCompHomologyFunctorIso`: the comparison equivalence
  identifies the cohomology functors of the two models.

## References

* [Stacks Project, Tag 066Z](https://stacks.math.columbia.edu/tag/066Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open DCAG.Perfect (derivedEquivalence)

universe u v w z

namespace DCAG.DerivedModel

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **The comparison equivalence of two chosen derived categories identifies their cohomology
functors.** -/
def modelEquivCompHomologyFunctorIso (h₁ : HasDerivedCategory.{w} C)
    (h₂ : HasDerivedCategory.{z} C) (n : ℤ) :
    (derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor C _ _ h₂ n ≅
      @DerivedCategory.homologyFunctor C _ _ h₁ n :=
  letI := h₁
  letI _l₁ : Localization.Lifting (@DerivedCategory.Q C _ _ h₁)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      ((derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor C _ _ h₂ n) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (modelCompQIso h₁ h₂) _ ≪≫
      @DerivedCategory.homologyFunctorFactors C _ _ h₂ n⟩
  letI _l₂ : Localization.Lifting (@DerivedCategory.Q C _ _ h₁)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      (@DerivedCategory.homologyFunctor C _ _ h₁ n) :=
    ⟨@DerivedCategory.homologyFunctorFactors C _ _ h₁ n⟩
  Localization.liftNatIso (@DerivedCategory.Q C _ _ h₁)
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
    ((derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor C _ _ h₂ n)
    (@DerivedCategory.homologyFunctor C _ _ h₁ n) (Iso.refl _)

end DCAG.DerivedModel

end
