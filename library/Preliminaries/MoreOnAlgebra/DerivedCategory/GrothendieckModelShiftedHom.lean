/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/GrothendieckModelShiftedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.EdgeStep
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Categories.EssentiallyConstant.ProObject
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Preliminaries.HomologicalAlgebra.Filtration.GradedPieces
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.HomologicalAlgebra.Subobject.Limits
public import Preliminaries.HomologicalAlgebra.Abelian.Subobject
public import Preliminaries.HomologicalAlgebra.Filtration.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Preliminaries.HomologicalAlgebra.Filtration.Preadditive
public import Preliminaries.HomologicalAlgebra.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom

/-!
# Shifted homomorphisms and `Ext` groups at the two models of the derived category

A Grothendieck abelian category `C` locally small in `w` carries two models of its derived
category side by side in this development: `HasDerivedCategory.standard C`, pinned file-locally
by many modules, and the model of Tag 079Q,
`DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian`, which is the model
`SheafOfModules.hasDerivedCategory` on sheaves of modules, activated file-locally. A term
`ShiftedHom X Y n` — in
particular an `Ext` group `DerivedCategory.Ext X Y n` — written at one model is a different type
from the same expression written at the other, although the objects `X` and `Y` are literally the
same (`DCAG.Injectives.grothendieckModelEquiv_functor_obj`).

This file identifies the two, in every degree and naturally in both arguments. The comparison
`DCAG.Injectives.grothendieckModelEquiv` is the identity on objects and carries the standard
localization functor to the one of Tag 079Q on the nose; this file equips it with its commutation
with the shift, proves it additive, and reads off the induced isomorphism of shifted
homomorphism groups through `DCAG.Injectives.shiftedHomMapAddEquiv`.

## Main definitions

* `DCAG.Injectives.grothendieckModelEquivCommShift`: the comparison commutes with the shift.

## Main results

* `DCAG.Injectives.grothendieckModelEquiv_functor_additive`: the comparison is additive.

## Implementation notes

The commutation with the shift is `Functor.commShiftOfLocalization` along the localization
`DerivedCategory.Q` of cochain complexes, the lifting isomorphism being the identity: the
comparison composed with the standard `Q` *is* the `Q` of Tag 079Q
(`grothendieckModelEquiv_comp_Q`). It is not `DCAG.Perfect.derivedEquivalenceCommShift`,
which is the commutation of the other comparison `DCAG.Perfect.derivedEquivalence`, an
equivalence that is not the identity on objects.

Additivity is checked after precomposition with `DerivedCategory.Qh`, a localization at a
morphism property with a calculus of fractions, through
`DCAG.DerivedModel.shrinkComparisonQhIso`.

No `@[stacks]` attribute is attached: as explained in
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/ModelComparisonTransport.lean`, the two models
are an
artefact of formalizing the derived category as a chosen localization.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
* [Stacks Project, Tag 06XQ](https://stacks.math.columbia.edu/tag/06XQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

universe w v u

namespace DCAG.Injectives

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The comparison of the two models carries the standard localization functor of cochain
complexes to the one of Tag 079Q, with the identity as lifting isomorphism. -/
instance grothendieckModelEquiv_lifting :
    Localization.Lifting (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (@DerivedCategory.Q C _ _ (hasDerivedCategory_of_isGrothendieckAbelian.{w} C))
      (grothendieckModelEquiv.{w} C).functor :=
  ⟨Iso.refl _⟩

/-- **The comparison of the two models commutes with the shift**: it is induced, along the
localization functor of the standard model, by the localization functor of Tag 079Q, which
commutes with the shift. -/
@[instance_reducible]
def grothendieckModelEquivCommShift : (grothendieckModelEquiv.{w} C).functor.CommShift ℤ :=
  Functor.commShiftOfLocalization (@DerivedCategory.Q C _ _ (HasDerivedCategory.standard C))
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ℤ
    (@DerivedCategory.Q C _ _ (hasDerivedCategory_of_isGrothendieckAbelian.{w} C))
    (grothendieckModelEquiv.{w} C).functor

attribute [local instance] grothendieckModelEquivCommShift

/-- **The comparison of the two models is additive.** Its composite with the standard `Qh` is
isomorphic to the `Qh` of Tag 079Q, which is additive, and `Qh` is a localization at a morphism
property with a calculus of fractions. -/
theorem grothendieckModelEquiv_functor_additive :
    (grothendieckModelEquiv.{w} C).functor.Additive := by
  let := HasDerivedCategory.standard C
  rw [Localization.functor_additive_iff (@DerivedCategory.Qh C _ _ (HasDerivedCategory.standard C))
    (HomotopyCategory.subcategoryAcyclic C).trW]
  let := hasDerivedCategory_of_isGrothendieckAbelian.{w} C
  exact Functor.additive_of_iso (DCAG.DerivedModel.shrinkComparisonQhIso C)

end DCAG.Injectives

end
