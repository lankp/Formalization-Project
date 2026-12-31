/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/AffineRightAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.Basic
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# The right adjoint of the derived direct image between affine schemes

Let `R ⟶ S` be a homomorphism of commutative rings. If the derived direct image along
`Spec S ⟶ Spec R` corresponds to restriction of scalars under the equivalences of `D(R)` and `D(S)`
with the derived categories of quasi-coherent cohomology, then its right adjoint corresponds to the
right adjoint of restriction of scalars.

## Main definitions

* `CategoryTheory.Adjunction.rightAdjointIsoOfSquare`: a square of equivalences and left adjoints
  gives one of right adjoints.
* `AlgebraicGeometry.derivedTildeCompRightAdjointIso`: the case of affine schemes.

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 0A9F](https://stacks.math.columbia.edu/tag/0A9F)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 0DJK](https://stacks.math.columbia.edu/tag/0DJK)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
-/

-- The locally small derived categories of modules and of `𝒪_X`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public section

open CategoryTheory

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {D : Type u₃} [Category.{v₃} D] {D' : Type u₄} [Category.{v₄} D']

/-- Let `eR : C ≌ C'` and `eS : D ≌ D'` be equivalences and `P : D' ⥤ C'`, `Res : D ⥤ C` functors
with right adjoints `a` and `RH`. If `eS.functor ⋙ P ≅ Res ⋙ eR.functor`, then
`eR.functor ⋙ a ≅ RH ⋙ eS.functor`. -/
noncomputable def rightAdjointIsoOfSquare (eR : C ≌ C') (eS : D ≌ D')
    {P : D' ⥤ C'} {a : C' ⥤ D'} (adjP : P ⊣ a)
    {Res : D ⥤ C} {RH : C ⥤ D} (adjRes : Res ⊣ RH)
    (h : eS.functor ⋙ P ≅ Res ⋙ eR.functor) :
    eR.functor ⋙ a ≅ RH ⋙ eS.functor :=
  conjugateIsoEquiv (adjP.comp eR.symm.toAdjunction) (eS.symm.toAdjunction.comp adjRes)
    (Iso.compInverseIso (Iso.isoInverseComp h ≪≫ (Functor.associator _ _ _).symm)).symm

end CategoryTheory.Adjunction

namespace AlgebraicGeometry

/-- Let `P : D_QCoh(𝒪_{Spec S}) ⥤ D_QCoh(𝒪_{Spec R})` correspond to restriction of scalars along
`φ : R ⟶ S`. Then a right adjoint `a` of `P` corresponds to a right adjoint `RH` of restriction of
scalars. -/
noncomputable def derivedTildeCompRightAdjointIso {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [(derivedTilde R).IsEquivalence] [(derivedTilde S).IsEquivalence]
    {P : (DerivedCategoryB.derivedCategoryB (A := (Spec S).Modules)
        (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory}
    {a : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (A := (Spec S).Modules)
        (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf)).FullSubcategory}
    (adjP : P ⊣ a)
    (hP : derivedTilde S ⋙ P ≅
      (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙ derivedTilde R)
    {RH : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} S)}
    (adjRes : (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⊣ RH) :
    derivedTilde R ⋙ a ≅ RH ⋙ derivedTilde S :=
  Adjunction.rightAdjointIsoOfSquare (derivedTilde R).asEquivalence
    (derivedTilde S).asEquivalence adjP adjRes hP

end AlgebraicGeometry

end
