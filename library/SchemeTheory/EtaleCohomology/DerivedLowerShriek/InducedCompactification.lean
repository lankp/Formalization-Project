/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/DerivedLowerShriek/InducedCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import SchemeTheory.EtaleCohomology.ExtensionByZero.Basic
public import SchemeTheory.EtaleCohomology.Sheafification.SmallEtaleAbelian
public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Pullback
public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.SitesAndSheaves.LocallyBijectiveUniverse
public import Preliminaries.SitesAndSheaves.Point.UniverseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import SchemeTheory.GroupoidSchemes.Stabilizer.Restriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import Preliminaries.Injectives.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionExact
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorsTriangle
public import Preliminaries.Categories.Abelian.PointwiseBiproductFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionComparisonIso
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import SchemeTheory.EtaleCohomology.IntegralPushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.DerivedCategories.DerivedAcyclic.BoundedBelowComparison
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.DerivedCategories.DerivedCategory.ExactCompositionComparison
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Compactifications induced on an open and on a closed subscheme

Let `f : X ⟶ Y` be a morphism of schemes and let `j : X ⟶ X̄` be a compactification of `X` over
`Y`, with structure morphism `f̄ : X̄ ⟶ Y`.

* For an open immersion `j_U : U ⟶ X` the composite `j ∘ j_U : U ⟶ X̄` is again an open
  immersion into a scheme proper over `Y`, so it is a compactification of `U` over `Y`.
* For a closed immersion `i : Z ⟶ X`, with `f` quasi-compact, the composite `j ∘ i` is a
  quasi-compact immersion; it factors as an open immersion `t : Z ⟶ Z̄` into its scheme-theoretic
  image followed by the closed immersion `ι : Z̄ ⟶ X̄`, and `Z̄` is proper over `Y`. So `t` is a
  compactification of `Z` over `Y`, and the square formed by `i`, `t`, `j` and `ι` is cartesian.

These are the compactifications through which the derived lower shriek functors of the
restrictions of `f` to an open and to its closed complement are computed in [Stacks, Tag 0GKP]
and [Stacks, Tag 0GKN].

On sheaves of `Λ`-modules on the small étale sites this file proves the two identifications those
computations rest on: extension by zero composes, `(j ∘ j_U)_! ≅ j_! ∘ j_{U!}`, and for the closed
immersion `j_! ∘ i_* ≅ ι_* ∘ t_!`.

## Main definitions

* `AlgebraicGeometry.CompactificationOf.restrictOpen`: the compactification `j ∘ j_U` of `U`.
* `AlgebraicGeometry.CompactificationOf.restrictClosed`: the compactification of `Z` given by the
  scheme-theoretic image of `j ∘ i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u r

namespace AlgebraicGeometry.CompactificationOf

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- The structure morphism of a compactification restricts to `f` on the interior. -/
@[reassoc (attr := simp)]
lemma immersion_toBase (j : CompactificationOf (Over.mk f)) : j.immersion ≫ j.toBase = f :=
  Over.w j.obj.hom

/-! ### The compactification induced on an open -/

section Open

variable (j : CompactificationOf (Over.mk f)) {U : Scheme.{u}} (jU : U ⟶ X) [IsOpenImmersion jU]

/-- The compactification of an open `j_U : U ⟶ X` induced by a compactification `j : X ⟶ X̄`
over `Y`: the open immersion `j ∘ j_U : U ⟶ X̄`, into the same scheme proper over `Y`. -/
def restrictOpen : CompactificationOf (Over.mk (jU ≫ f)) :=
  ⟨StructuredArrow.mk (Y := j.obj.right)
      (Over.homMk (U := Over.mk (jU ≫ f)) (V := j.obj.right) (jU ≫ j.immersion)
        (by simp [Over.mk, CompactificationOf.immersion])),
    ⟨(inferInstance : IsOpenImmersion (jU ≫ j.immersion)), j.property.2⟩⟩

/-- The compactification induced on an open has the same ambient scheme. -/
@[simp]
lemma restrictOpen_space : (j.restrictOpen jU).space = j.space := rfl

/-- The open immersion of the compactification induced on an open is `j ∘ j_U`. -/
@[simp]
lemma restrictOpen_immersion : (j.restrictOpen jU).immersion = jU ≫ j.immersion := rfl

/-- The compactification induced on an open has the same structure morphism to `Y`. -/
@[simp]
lemma restrictOpen_toBase : (j.restrictOpen jU).toBase = j.toBase := rfl

end Open

/-! ### The compactification induced on a closed subscheme -/

section Closed

variable (j : CompactificationOf (Over.mk f)) [QuasiCompact f]
  {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The open immersion of a compactification over a quasi-separated base is quasi-compact as soon
as `f` is: it is the first factor of `f = f̄ ∘ j` with `f̄` separated. -/
instance quasiCompact_immersion : QuasiCompact j.immersion := by
  have : QuasiCompact (j.immersion ≫ j.toBase) := by rw [immersion_toBase]; infer_instance
  exact QuasiCompact.of_comp j.immersion j.toBase

/-- The composite `j ∘ i` of the closed immersion with the open immersion of the
compactification, a quasi-compact immersion. -/
abbrev closedImmersion : Z ⟶ j.space := i ≫ j.immersion

/-- The ambient scheme of the compactification induced on `Z`: the scheme-theoretic image of
`j ∘ i`. -/
abbrev closedSpace : Scheme.{u} := (j.closedImmersion i).image

/-- The closed immersion of the scheme-theoretic image of `j ∘ i` into `X̄`. -/
abbrev closedSpaceι : j.closedSpace i ⟶ j.space := (j.closedImmersion i).imageι

/-- The compactification of a closed subscheme `i : Z ⟶ X` induced by a compactification
`j : X ⟶ X̄` over `Y`: the open immersion of `Z` into the scheme-theoretic image of `j ∘ i`, which
is a closed subscheme of `X̄` and hence proper over `Y`. -/
def restrictClosed : CompactificationOf (Over.mk (i ≫ f)) :=
  ⟨StructuredArrow.mk (Y := Over.mk (j.closedSpaceι i ≫ j.toBase))
      (Over.homMk (U := Over.mk (i ≫ f)) (V := Over.mk (j.closedSpaceι i ≫ j.toBase))
        (j.closedImmersion i).toImage (by simp)),
    ⟨(inferInstance : IsOpenImmersion (j.closedImmersion i).toImage),
      (inferInstance : IsProper (j.closedSpaceι i ≫ j.toBase))⟩⟩

/-- The ambient scheme of the compactification induced on `Z` is the scheme-theoretic image
of `j ∘ i`. -/
@[simp]
lemma restrictClosed_space : (j.restrictClosed i).space = j.closedSpace i := rfl

/-- The open immersion of the compactification induced on `Z` is the map of `Z` into the
scheme-theoretic image of `j ∘ i`. -/
@[simp]
lemma restrictClosed_immersion :
    (j.restrictClosed i).immersion = (j.closedImmersion i).toImage := rfl

/-- The structure morphism of the compactification induced on `Z` is the closed immersion into
`X̄` followed by the structure morphism of `X̄`. -/
@[simp]
lemma restrictClosed_toBase : (j.restrictClosed i).toBase = j.closedSpaceι i ≫ j.toBase := rfl

end Closed

end AlgebraicGeometry.CompactificationOf

end
