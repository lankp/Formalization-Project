/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactlySupportedCohomology/ShriekTrianglesData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Order.Monotone.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Preliminaries.Categories.EssentiallyConstant.ProObject
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ProperPushforwardCoherent

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Modules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenPushforwardAdjunction
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import Mathlib.Algebra.Category.Grp.EpiMono
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Preliminaries.SheavesOfModules.Coherent.HomColimit.SubmoduleKernel
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplay
public import SchemeTheory.Schemes.Duality.ExtensionZeroCoherent.SheafSubmodule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdealPowerSubmoduleArtinRees
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultipleComparison.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.CohomologyOnSites.FilteredColimits.SmallSiteAbelianInstances
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CohomologyOnSites.FilteredColimits.ExtTowerVanishing
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.Hypercoverings.Sites.CechNerveHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.CohomologyOnSites.FilteredColimits.GlobalCohomologyDimensionShift
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionCriteria.BaseAdicCompletion
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplaySurjectivity
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationExtension
public import SchemeTheory.PropertiesOfSchemes.SubmoduleOpen
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeExtNaturality
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import SchemeTheory.CohomologyOfSchemes.Duality.IdealPowerDegreeFiltration
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import Mathlib
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorShortExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.DeligneSystemTriangleExtensionCoherent

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeProper
public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications

/-!
# Inverse systems of distinguished triangles computing compactly supported cohomology

Let `f : X ⟶ Y` be a morphism of `FTS_S` and let `K ⟶ L ⟶ M ⟶ K[1]` be a distinguished
triangle of `D^b_{Coh}(𝒪_X)`. [Stacks, Tag 0G52] produces an inverse system of distinguished
triangles

`K_n ⟶ L_n ⟶ M_n ⟶ K_n[1]`

of `D^b_{Coh}(𝒪_Y)` whose three vertex systems give the pro-objects `Rf_! K`, `Rf_! L` and
`Rf_! M`.

The source's proof is two steps. Choose a compactification `j : X ⟶ X̄` over `Y`, with structure
morphism `f̄ : X̄ ⟶ Y`, so that `Rf_! = Rf̄_* ∘ Rj_!`. First apply [Stacks, Tag 0G4M] to `j` and
the given triangle: it produces an inverse system of distinguished triangles
`K̄_n ⟶ L̄_n ⟶ M̄_n ⟶ K̄_n[1]` of `D^b_{Coh}(𝒪_{X̄})` whose vertex systems give `Rj_! K`, `Rj_! L`
and `Rj_! M`. Then put `K_n = Rf̄_* K̄_n`, and likewise for `L_n` and `M_n`. That these give
`Rf_! K`, `Rf_! L` and `Rf_! M` is, as the source puts it, the very definition of `Rf_!`: the
pro-object of a termwise pushed-forward inverse sequence is the pushforward of the pro-object of
the sequence, which is `CategoryTheory.ProSeq.mapOfIso`.

Both steps are proved here. The second is categorical: for a compactification in the sense of
`CategoryTheory.CompactificationData` — the data one compactification contributes to the
construction of `Rf_!`, as in [Stacks, Tag 0G50] — an inverse system of triangles over `X̄` of the
kind [Stacks, Tag 0G4M] provides, `CategoryTheory.CompactificationData.TriangleExtension`, is
pushed forward termwise. The first is [Stacks, Tag 0G4M] itself,
`AlgebraicGeometry.DeligneTriangle.exists_deligneSystem_distTriang_boundedCoherent`, whose vertex
systems are Deligne systems; such a system satisfies [Stacks, Tag 0G2H] and restricts to the
constant system at its value, so its pro-object is `Rj_!` of that value,
`CategoryTheory.ProSeq.isoExtensionByZero`. For the compactification
`CategoryTheory.CompactificationData.ofOpenImmersion` of an open immersion `j : X ⟶ X̄` into a
scheme `X̄` proper over a Noetherian `Y` this gives `TriangleExtension`, and with it the tag.

## Implementation notes

**What `Rf_!` is.** As in the rest of the section, `Rf_!` is
`CategoryTheory.CompactificationData.shriekImage` of a compactification, here
`CategoryTheory.CompactificationData.ofOpenImmersion j f̄`: the restriction is
`AlgebraicGeometry.restrictBoundedCoherentLift j`, `Rj_!` is the extension by zero
`AlgebraicGeometry.extensionByZeroOpenImmersion j` of [Stacks, Tag 0G4N], and `Rf̄_*` is the
derived direct image `AlgebraicGeometry.properPushforwardBoundedCoherent f̄`, which preserves
`D^b_{Coh}` because `f̄` is proper ([Stacks, Tag 08E2]) and is exact. It is applied to pro-objects
termwise, `CategoryTheory.ProSeq.map`. For a morphism `f : X ⟶ Y` of `FTS_S` and a compactification
`c` of `X` over `Y` this is `AlgebraicGeometry.lowerShriek f c`. By [Stacks, Tag 0G50] the result
does not depend on the compactification.

**Why the vertex systems need no comparison.** The system of triangles produced is the termwise
image `TM ⋙ Rf̄_*.mapTriangle`, and the first vertex of the image of a triangle under
`CategoryTheory.Functor.mapTriangle` is the image of its first vertex; so the vertex systems of
the image system are the termwise images of the vertex systems, on the nose rather than up to
isomorphism. This is what makes `CategoryTheory.ProSeq.mapOfIso` directly applicable.

**Which derived category.** The scheme-level part installs `HasDerivedCategory.standard` as a
local instance at priority 10000, as
`StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemTriangleExtension`
does, so that `D^b_{Coh}` here is the category in which [Stacks, Tag 0G4M] is stated.

## References

* [Stacks Project, Tag 0G52](https://stacks.math.columbia.edu/tag/0G52)
* [Stacks Project, Tag 0G4M](https://stacks.math.columbia.edu/tag/0G4M)
* [Stacks Project, Tag 0G50](https://stacks.math.columbia.edu/tag/0G50)
* [Stacks Project, Tag 0G4N](https://stacks.math.columbia.edu/tag/0G4N)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
* [Stacks Project, Tag 0G2H](https://stacks.math.columbia.edu/tag/0G2H)
* [Stacks Project, Tag 0G4L](https://stacks.math.columbia.edu/tag/0G4L)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

attribute [local instance] CategoryTheory.uliftCategory

universe v u₁ u₂ u₃

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {U X : Scheme.{u}}

variable {X' Y : Scheme.{u}}

/-- The ambient scheme of a compactification of a scheme over a Noetherian base is Noetherian: it
is proper over the base, hence of finite type over it, so locally Noetherian, and quasi-compact
over a quasi-compact scheme. -/
public instance CompactificationOf.isNoetherian_space {B : Scheme.{u}} [IsNoetherian B]
    {X₀ : Over B} (c : CompactificationOf X₀) : IsNoetherian c.space :=
  have : IsLocallyNoetherian c.space := LocallyOfFiniteType.isLocallyNoetherian (Y := B) c.toBase
  have : CompactSpace c.space := QuasiCompact.compactSpace_of_compactSpace (Y := B) c.toBase
  {}

end AlgebraicGeometry

end
