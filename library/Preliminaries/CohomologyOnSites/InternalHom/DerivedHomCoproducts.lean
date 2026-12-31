/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the proof is another one; names and
docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Categories.Adjunction.SelfAdjointOnTheRight
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.SymmetricMonoidal
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
import Preliminaries.ModulesOnSites.IdealSubsheaf
import Preliminaries.Tags.StacksAttribute
import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic

/-!
# `RSheafHom` turns coproducts in the source into products

Let `(C, O)` be a ringed site and `E ∈ D(O)`. Then
`Hom(K, RSheafHom(A, E)) ≅ Hom(A, RSheafHom(K, E))`, so the functor
`RSheafHom(-, E) : D(O)ᵒᵖ ⥤ D(O)` has a left adjoint. Hence it preserves all limits: it takes a
coproduct in `D(O)` to a product.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomFlipAdjunction`: the adjunction.

## Main results

* `AlgebraicGeometry.RingedSite.preservesLimitsOfSize_derivedSheafHom_flip`: `RSheafHom(-, E)`
  preserves limits.

## References

* [Stacks Project, Tag 0A0A](https://stacks.math.columbia.edu/tag/0A0A)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w w' u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

/-- The bijection `Hom(K, RSheafHom(A, E)) ≃ Hom(A, RSheafHom(K, E))`. -/
def derivedSheafHomSwapEquiv (K A E : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (K ⟶ ((derivedSheafHomBifunctor X).obj (op A)).obj E) ≃
      (A ⟶ ((derivedSheafHomBifunctor X).obj (op K)).obj E) :=
  (derivedCurryHomEquiv X K A E).toEquiv.trans
    (((derivedTensorBraiding X K A).homCongr (Iso.refl E)).trans
      (derivedCurryHomEquiv X A K E).toEquiv.symm)

/-- The defining equation of `derivedSheafHomSwapEquiv`. -/
theorem derivedCurryHomEquiv_derivedSheafHomSwapEquiv
    {K A E : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (h : K ⟶ ((derivedSheafHomBifunctor X).obj (op A)).obj E) :
    derivedCurryHomEquiv X A K E (derivedSheafHomSwapEquiv X K A E h) =
      (derivedTensorBraiding X K A).inv ≫ derivedCurryHomEquiv X K A E h := by
  simp [derivedSheafHomSwapEquiv, Iso.homCongr]

/-- The bijection `derivedSheafHomSwapEquiv` is natural in `K` and in `A`. -/
theorem derivedSheafHomSwapEquiv_naturality
    {K K' A A' E : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (k : K' ⟶ K) (a : A' ⟶ A)
    (h : K ⟶ ((derivedSheafHomBifunctor X).obj (op A)).obj E) :
    derivedSheafHomSwapEquiv X K' A' E
        (k ≫ h ≫ ((derivedSheafHomBifunctor X).map a.op).app E) =
      a ≫ derivedSheafHomSwapEquiv X K A E h ≫
        ((derivedSheafHomBifunctor X).map k.op).app E := by
  apply (derivedCurryHomEquiv X A' K' E).injective
  have h₁ := derivedCurryHomEquiv_naturality X k a (𝟙 E) h
  have h₂ := derivedCurryHomEquiv_naturality X a k (𝟙 E) (derivedSheafHomSwapEquiv X K A E h)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h₁ h₂
  rw [derivedCurryHomEquiv_derivedSheafHomSwapEquiv, h₁, h₂,
    derivedCurryHomEquiv_derivedSheafHomSwapEquiv, Iso.inv_comp_eq]
  simp only [← Category.assoc]
  congr 1
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc, derivedTensorBraiding_naturality_right]
  rw [← Category.assoc, derivedTensorBraiding_naturality_left, Category.assoc,
    NatTrans.naturality]

/-- The functor `RSheafHom(-, E) : D(O)ᵒᵖ ⥤ D(O)` is right adjoint to its opposite. -/
@[stacks 08J8 "the bijection of morphism groups as a self-adjunction of `RSheafHom(-, E)`"]
def derivedSheafHomFlipAdjunction (E : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).flip.obj E).rightOp ⊣ (derivedSheafHomBifunctor X).flip.obj E :=
  Adjunction.rightOpOfSwap (derivedSheafHomBifunctor X) E
    (fun K A ↦ derivedSheafHomSwapEquiv X K A E) fun k a h ↦ by
      with_reducible exact derivedSheafHomSwapEquiv_naturality X k a h

/-- The functor `RSheafHom(-, E)` preserves limits: it takes a coproduct in `D(O)` to the
product. -/
@[stacks 0A0A "the comparison for a coproduct in the source"]
instance preservesLimitsOfSize_derivedSheafHom_flip
    (E : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    PreservesLimitsOfSize.{w, w'} ((derivedSheafHomBifunctor X).flip.obj E) :=
  (derivedSheafHomFlipAdjunction X E).rightAdjoint_preservesLimits

end AlgebraicGeometry.RingedSite

end
