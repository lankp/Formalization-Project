/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/Gysin/GysinChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.DeRhamCohomology.DeRham.Complex.RelativeDifferentialForms
public import SchemeTheory.MorphismsOfSchemes.DeRham.Complex.BaseChange
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import SchemeTheory.MorphismsOfSchemes.ConormalSequenceRight.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.Stalk
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingAugmentation
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ExactFunctorDerivedHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.UnboundedTriangle
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps
public import Preliminaries.SheavesOfModules.StalkAcyclic

/-!
# Restricting the input of the Gysin map to an equation chart

The Gysin map of [Stacks, Tag 0G83] is built from *global* equations: it consumes
`DCAG.Gysin.IsCutOutByEquations i f` for `f : I → Γ(X, 𝒪_X)`. The gluing of [Stacks, Tag 0G86]
has only *local* equations, one family `f : I → Γ(X, W)` per chart `W`, so to call Tag 0G83 on a
chart one must move the whole situation onto the open subscheme `W`. This file provides the two
pieces that make that move:

* the chart-local form of the hypothesis, `DCAG.Gysin.IsCutOutByEquationsOn i W f`, and its
  transport along the restricted closed immersion `i ∣_ W`, which turns it into the *global*
  hypothesis `DCAG.Gysin.IsCutOutByEquations (i ∣_ W)` on `W.toScheme`;
* the identification `(Ω^n_{X/S})|_W ≅ Ω^n_{W/S}` of relative differential forms in every degree
  `n`, the degree-`n` analogue of `DCAG.AlgebraicGeometry.DifferentialsRestrict.restrictIso`.

## Main definitions

* `DCAG.AlgebraicGeometry.DifferentialsRestrict.restrictFormsIso`: for a commutative square
  whose horizontal arrows are an open immersion `f : X' ⟶ X` and an étale `g : S' ⟶ S`, the
  identification `(Ω^n_{X/S})|_{X'} ≅ Ω^n_{X'/S'}` in every degree.
* `DCAG.AlgebraicGeometry.DifferentialsRestrict.relativeDifferentialFormsRestrictIso`: the
  special case `(Ω^n_{X/S})|_W ≅ Ω^n_{W/S}` of an open subscheme over the same base, and
  `relativeDifferentialFormsRestrictIsoOfEq`, the same with the structural morphism of `W`
  presented as an arbitrary morphism equal to `W.ι ≫ π`.

## Implementation notes

The chart-local hypothesis is phrased on the opens of `X` contained in `W` rather than on the
opens of `W.toScheme`, because that is the form a chart of
`DCAG.Gysin.GysinChartData` comes in: its fields are indexed by `V : X.Opens` together with
`V ≤ ambient a`. The transport is then the order isomorphism between the opens of `W.toScheme`
and the opens of `X` below `W`, which is `W.ι ''ᵁ ·` one way and `W.ι ⁻¹ᵁ ·` the other
(`AlgebraicGeometry.IsOpenImmersion.opensEquiv`). Nothing deeper happens: the `exists_eq_sum`
field of `DCAG.Gysin.IsCutOutByEquations` is already quantified over *all* opens, so the
content of the transport is only the bookkeeping of restriction maps, and every such
bookkeeping step is `CategoryTheory.Subsingleton.elim` in the poset `X.Opens`.

The forms isomorphism is the composite named in [Stacks, Tag 0FLV]: restriction along an open
immersion is the inverse image (`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`),
and on inverse images the canonical map
`AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsMap` of a square with étale horizontal
arrows is an isomorphism in every degree. Only this étale case is used, so no hypothesis on `π`
is needed.

## References

* [Stacks Project, Tag 0FLV](https://stacks.math.columbia.edu/tag/0FLV)
* [Stacks Project, Tag 0G83](https://stacks.math.columbia.edu/tag/0G83)
* [Stacks Project, Tag 0G86](https://stacks.math.columbia.edu/tag/0G86)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.DifferentialsRestrict

open AlgebraicGeometry.Scheme.Hom

variable {X' X S' S : Scheme.{u}}

/-- The comparison `(Ω^n_{X/S})|_{X'} ⟶ Ω^n_{X'/S'}` attached to a commutative square whose
left-hand arrow `f : X' ⟶ X` is an open immersion: restriction along `f` is the inverse image
along `f`, and on inverse images this is the canonical map
`AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsMap` of the square. -/
def toRestrictForms (f : X' ⟶ X) [IsOpenImmersion f] (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)
    (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    Scheme.Modules.restrict (relativeDifferentialForms p n) f ⟶
      relativeDifferentialForms p' n :=
  (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (relativeDifferentialForms p n) ≫
    relativeDifferentialFormsMap f p p' g hcomm n

/-- **Stacks Project, Tag 0FLV.** If the two horizontal arrows of the square are étale — and an
open immersion is étale — then `toRestrictForms` is an isomorphism in every degree. -/
theorem isIso_toRestrictForms (f : X' ⟶ X) [IsOpenImmersion f] (p : X ⟶ S) (p' : X' ⟶ S')
    (g : S' ⟶ S) [Etale g] (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    IsIso (toRestrictForms f p p' g hcomm n) := by
  have hmap : IsIso (relativeDifferentialFormsMap f p p' g hcomm n) :=
    isIso_relativeDifferentialFormsMap_of_etale f p p' g hcomm n
  rw [toRestrictForms]
  infer_instance

/-- **Stacks Project, Tag 0FLV: the restriction of the relative differential `n`-forms along an
open immersion is the relative differential `n`-forms of the restricted morphism**, in every
degree `n`. This is the degree-`n` analogue of
`DCAG.AlgebraicGeometry.DifferentialsRestrict.restrictIso`, which is the case of the module of
relative differentials itself. -/
def restrictFormsIso (f : X' ⟶ X) [IsOpenImmersion f] (p : X ⟶ S) (p' : X' ⟶ S') (g : S' ⟶ S)
    [Etale g] (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    Scheme.Modules.restrict (relativeDifferentialForms p n) f ≅
      relativeDifferentialForms p' n :=
  letI := isIso_toRestrictForms f p p' g hcomm n
  asIso (toRestrictForms f p p' g hcomm n)

/-- The forward map of `restrictFormsIso` is `toRestrictForms`. -/
@[simp]
theorem restrictFormsIso_hom (f : X' ⟶ X) [IsOpenImmersion f] (p : X ⟶ S) (p' : X' ⟶ S')
    (g : S' ⟶ S) [Etale g] (hcomm : f ≫ p = p' ≫ g) (n : ℤ) :
    (restrictFormsIso f p p' g hcomm n).hom = toRestrictForms f p p' g hcomm n :=
  rfl

variable (π : X ⟶ S) (W : X.Opens)

/-- **`(Ω^n_{X/S})|_W ≅ Ω^n_{W/S}` for an open subscheme `W` of `X`**, with the structural
morphism of `W` presented as an arbitrary morphism `π'` equal to `W.ι ≫ π`. The square has
`𝟙 S` on the base, which is étale. -/
def relativeDifferentialFormsRestrictIsoOfEq {π' : W.toScheme ⟶ S} (hπ' : W.ι ≫ π = π')
    (n : ℤ) :
    Scheme.Modules.restrict (relativeDifferentialForms π n) W.ι ≅
      relativeDifferentialForms π' n :=
  restrictFormsIso W.ι π π' (𝟙 S) (by rw [hπ', Category.comp_id]) n

/-- **`(Ω^n_{X/S})|_W ≅ Ω^n_{W/S}` for an open subscheme `W` of `X`**, in every degree `n`. -/
def relativeDifferentialFormsRestrictIso (n : ℤ) :
    Scheme.Modules.restrict (relativeDifferentialForms π n) W.ι ≅
      relativeDifferentialForms (W.ι ≫ π) n :=
  relativeDifferentialFormsRestrictIsoOfEq π W rfl n

end DCAG.AlgebraicGeometry.DifferentialsRestrict

end
