/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RegularAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence

/-!
# Cohomology in two models of the derived category

`HasDerivedCategory.{w} C` chooses a localization of the complexes of `C` at the quasi-isomorphisms.
The equivalence `DCAG.Perfect.derivedEquivalence` of two choices is compatible with cohomology.

## Main definitions

* `DCAG.DerivedModel.modelEquivCompHomologyFunctorIso`: the isomorphism of the cohomology functors.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w z

namespace DCAG.DerivedModel

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The equivalence of two models of `D(C)`, followed by the cohomology in degree `n` of the second,
is the cohomology in degree `n` of the first. -/
def modelEquivCompHomologyFunctorIso (h₁ : HasDerivedCategory.{w} C)
    (h₂ : HasDerivedCategory.{z} C) (n : ℤ) :
    (Perfect.derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor C _ _ h₂ n ≅
      @DerivedCategory.homologyFunctor C _ _ h₁ n :=
  letI := h₁
  letI : Localization.Lifting (@DerivedCategory.Q C _ _ h₁)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      ((Perfect.derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor C _ _ h₂ n) :=
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (modelCompQIso h₁ h₂) _ ≪≫
      @DerivedCategory.homologyFunctorFactors C _ _ h₂ n⟩
  letI : Localization.Lifting (@DerivedCategory.Q C _ _ h₁)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
      (@DerivedCategory.homologyFunctor C _ _ h₁ n) :=
    ⟨@DerivedCategory.homologyFunctorFactors C _ _ h₁ n⟩
  Localization.liftNatIso (@DerivedCategory.Q C _ _ h₁)
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n)
    ((Perfect.derivedEquivalence h₁ h₂).functor ⋙ @DerivedCategory.homologyFunctor C _ _ h₂ n)
    (@DerivedCategory.homologyFunctor C _ _ h₁ n) (Iso.refl _)

end DCAG.DerivedModel

end
