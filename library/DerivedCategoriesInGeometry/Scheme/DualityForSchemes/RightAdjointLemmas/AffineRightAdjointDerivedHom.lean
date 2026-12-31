/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/AffineRightAdjointDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.AffineRightAdjoint
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
import Preliminaries.Tags.StacksAttribute

/-!
# The right adjoint of the derived direct image between affine schemes is `RHom`

Let `φ : R ⟶ S` be a homomorphism of commutative rings and `f : Spec S ⟶ Spec R`. A right adjoint of
`Rf_*` on objects with quasi-coherent cohomology corresponds to `RHom_R(S, -)` under the
equivalences of `D(R)` and `D(S)` with these categories.

## Main results

* `AlgebraicGeometry.nonempty_derivedTilde_comp_rightAdjoint_iso_derivedHom`:
  a right adjoint of `Rf_*` corresponds to `RHom_R(S, -)`.

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 0A9F](https://stacks.math.columbia.edu/tag/0A9F)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 0DJK](https://stacks.math.columbia.edu/tag/0DJK)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

-- The locally small derived categories of modules, of sheaves of modules and of `𝒪_X`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u

namespace AlgebraicGeometry

/-- Let `φ : R ⟶ S` be a homomorphism of commutative rings and `f : Spec S ⟶ Spec R`. A right
adjoint of `Rf_* : D_QCoh(𝒪_{Spec S}) ⥤ D_QCoh(𝒪_{Spec R})` corresponds to `RHom_R(S, -)`. -/
@[stacks 0A9F "the right adjoint"]
theorem nonempty_derivedTilde_comp_rightAdjoint_iso_derivedHom
    {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {a : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (A := (Spec S).Modules)
        (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf)).FullSubcategory}
    (adjP : derivedQuasicoherentPushforward (Spec.map φ) ⊣ a) :
    Nonempty (derivedTilde R ⋙ a ≅
      Dualizing.AnyModel.derivedHom.{u, u, u, u, u} φ.hom ⋙ derivedTilde S) := by
  obtain ⟨adjRes⟩ :=
    Dualizing.AnyModel.restrictScalarsDerived_adj_derivedHom.{u, u, u, u, u} φ.hom
  exact ⟨derivedTildeCompRightAdjointIso φ adjP
    (derivedTildeCompDerivedQuasicoherentPushforwardIso φ) adjRes⟩

end AlgebraicGeometry

end
