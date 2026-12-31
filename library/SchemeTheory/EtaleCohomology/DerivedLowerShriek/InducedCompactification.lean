/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedLowerShriek/InducedCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Preliminaries.Categories.Abelian.PointwiseBiproductFunctor
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.DerivedCategories.DerivedAcyclic.BoundedBelowComparison
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.ExactCompositionComparison
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorsTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionExact
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import Preliminaries.SitesAndSheaves.Point.UniverseChange
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseAssembly
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseDecomposition
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseIdempotents
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrim
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrivialize
public import SchemeTheory.EtaleCohomology.Descent.ShrunkStagePrime
public import SchemeTheory.EtaleCohomology.IntegralPushforwardExact
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleCohomology.Sheafification.SmallEtaleAbelian
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
public import SchemeTheory.Varieties.Geometrically.BaseChange

/-!
# Compactifications of open and closed subschemes

Let `X̄` be a compactification of a scheme `X` over `Y`.

## Main definitions

* `AlgebraicGeometry.CompactificationOf.restrictOpen`: `X̄` as a compactification of an open
  subscheme of `X`.
* `AlgebraicGeometry.CompactificationOf.restrictClosed`: the scheme-theoretic image in `X̄` of a
  closed subscheme of `X`, as a compactification of it.

## References

* [Stacks Project, Tag 0ATT](https://stacks.math.columbia.edu/tag/0ATT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.CompactificationOf

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- The morphism from a compactification of `f : X ⟶ Y` to `Y` restricts to `f` on `X`. -/
@[reassoc (attr := simp)]
lemma immersion_toBase (j : CompactificationOf (Over.mk f)) : j.immersion ≫ j.toBase = f :=
  Over.w j.obj.hom

section Open

variable (j : CompactificationOf (Over.mk f)) {U : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]

/-- A compactification of `X` over `Y` whose open subscheme `X` is replaced by an open subscheme `U`
of it. -/
def restrictOpen : CompactificationOf (Over.mk (jU ≫ f)) :=
  ⟨StructuredArrow.mk (Y := j.obj.right)
      (Over.homMk (U := Over.mk (jU ≫ f)) (V := j.obj.right) (jU ≫ j.immersion)
        (by simp [Over.mk, CompactificationOf.immersion])),
    ⟨(inferInstance : IsOpenImmersion (jU ≫ j.immersion)), j.property.2⟩⟩

/-- The scheme of `restrictOpen` is that of the given compactification. -/
@[simp]
lemma restrictOpen_space : (j.restrictOpen jU).space = j.space := rfl

/-- The open immersion of `restrictOpen` is the composition `U ⟶ X ⟶ X̄`. -/
@[simp]
lemma restrictOpen_immersion : (j.restrictOpen jU).immersion = jU ≫ j.immersion := rfl

/-- The morphism to `Y` of `restrictOpen` is that of the given compactification. -/
@[simp]
lemma restrictOpen_toBase : (j.restrictOpen jU).toBase = j.toBase := rfl

end Open

section Closed

variable (j : CompactificationOf (Over.mk f)) [QuasiCompact f]
  {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- If `f : X ⟶ Y` is quasi-compact, then so is the open immersion `X ⟶ X̄` of a compactification
over `Y`. -/
instance quasiCompact_immersion : QuasiCompact j.immersion := by
  have : QuasiCompact (j.immersion ≫ j.toBase) := by rw [immersion_toBase]; infer_instance
  exact QuasiCompact.of_comp j.immersion j.toBase

/-- The immersion `Z ⟶ X ⟶ X̄` of a closed subscheme `Z` of `X`. -/
abbrev closedImmersion : Z ⟶ j.space := i ≫ j.immersion

/-- The scheme-theoretic image of `Z ⟶ X̄`. -/
abbrev closedSpace : Scheme.{u} := (j.closedImmersion i).image

/-- The closed immersion of the scheme-theoretic image of `Z` into `X̄`. -/
abbrev closedSpaceι : j.closedSpace i ⟶ j.space := (j.closedImmersion i).imageι

/-- The compactification of a closed subscheme `Z` of `X` over `Y`: the scheme-theoretic image of
`Z` in a compactification of `X`. -/
def restrictClosed : CompactificationOf (Over.mk (i ≫ f)) :=
  ⟨StructuredArrow.mk (Y := Over.mk (j.closedSpaceι i ≫ j.toBase))
      (Over.homMk (U := Over.mk (i ≫ f)) (V := Over.mk (j.closedSpaceι i ≫ j.toBase))
        (j.closedImmersion i).toImage (by simp)),
    ⟨(inferInstance : IsOpenImmersion (j.closedImmersion i).toImage),
      (inferInstance : IsProper (j.closedSpaceι i ≫ j.toBase))⟩⟩

/-- The scheme of `restrictClosed` is the scheme-theoretic image of `Z`. -/
@[simp]
lemma restrictClosed_space : (j.restrictClosed i).space = j.closedSpace i := rfl

/-- The open immersion of `restrictClosed` is the morphism from `Z` to its scheme-theoretic image.
-/
@[simp]
lemma restrictClosed_immersion :
    (j.restrictClosed i).immersion = (j.closedImmersion i).toImage := rfl

/-- The morphism to `Y` of `restrictClosed` is the restriction of `X̄ ⟶ Y`. -/
@[simp]
lemma restrictClosed_toBase : (j.restrictClosed i).toBase = j.closedSpaceι i ≫ j.toBase := rfl

end Closed

end AlgebraicGeometry.CompactificationOf
