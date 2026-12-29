/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ExtensionZeroCoherent/DeligneSystemTriangleExtensionCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultipleComparison.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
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
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Preliminaries.Categories.EssentiallyConstant.ProObject
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeHom
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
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
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorShortExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence

/-!
# Extending a distinguished triangle of `D^b_Coh(𝒪_U)` to a system of Deligne systems

Let `j : U ⟶ X` be an open immersion of Noetherian schemes and let `K ⟶ L ⟶ M ⟶ K[1]` be a
distinguished triangle of `D^b_{Coh}(𝒪_U)`. [Stacks, Tag 0G4M] produces an inverse system of
distinguished triangles `K_n ⟶ L_n ⟶ M_n ⟶ K_n[1]` of `D^b_{Coh}(𝒪_X)` whose three vertex
systems are Deligne systems and whose restriction to `U` is isomorphic to the triangle one
started with.

The proof has two halves, as in the source. The first produces a *coherent complex model over
`X`* for the morphism `K ⟶ L`, that is a morphism `α^• : 𝓕^• ⟶ 𝓖^•` of bounded complexes of
coherent `𝒪_X`-modules whose image in `D(𝒪_U)` under restriction is the given `K ⟶ L`
(`AlgebraicGeometry.DeligneTriangle.CoherentComplexModel`); the second builds the inverse system
of triangles from it.

## The coherent complex model

`K` and `L` are restrictions of bounded complexes `𝓕^•` and `𝓖^•` of coherent `𝒪_X`-modules,
`AlgebraicGeometry.exists_bounded_isCoherent_complex_restrict_Q_iso` (after [Stacks, Tag 0G48]).
The system `(𝓘^n𝓕^•)` is a Deligne system with value `K`
(`AlgebraicGeometry.DeligneSystem.restrictIsoConst`), so by
[Stacks, Tag 0G2H], in the form `AlgebraicGeometry.DeligneSystem.exists_comp_restrict_eq`, the
morphism `K ⟶ L` is the restriction of a morphism `𝓘^n𝓕^• ⟶ 𝓖^•` of `D(𝒪_X)` for some `n`. That
morphism is a roof `𝓘^n𝓕^• ← 𝓕'^• ⟶ 𝓖^•` of bounded complexes of coherent modules with a
quasi-isomorphism as left leg, `AlgebraicGeometry.exists_isCoherent_roof` (after
[Stacks, Tag 0FDB]), and its right leg is the model.

## The construction

Choose a quasi-coherent sheaf of ideals `𝓘` cutting out `X ∖ U` — the vanishing ideal of the
closed complement of the range of `j` serves. The Deligne system attached to a bounded complex
`𝓕^•` of coherent modules is the system `(𝓘^n𝓕^•)` of its termwise ideal-power subcomplexes; what
has to be checked is that each `𝓘^n𝓕^•` defines an object of `D^b_{Coh}(𝒪_X)`, which is
`AlgebraicGeometry.DeligneTriangle.mem_boundedCoherentDerived_Q_obj` applied to
`AlgebraicGeometry.DeligneTriangle.idealPowerComplex_bounds` and
`AlgebraicGeometry.DeligneTriangle.isCoherent_idealPowerComplex_X`.

The third system is the one the source's identity

`C(α_n)^• = 𝓘^n C(α^•)`

provides: ideal powers are computed termwise, so they are the image of a complex under the
*functor* `AlgebraicGeometry.DeligneTriangle.idealPowerFunctor`, and that functor is additive, so
Mathlib's comparison `CochainComplex.mappingCone.mapHomologicalComplexXIso` for an additive
functor applied to a mapping cone is exactly the displayed identity, in each degree. This is what
makes `𝓘^n C(α^•)` carry an `AlgebraicGeometry.IdealPowerComplexSystem` whose terms are the cones
`C(α_n)^•`, hence what makes the third system a Deligne system rather than merely an inverse
system of cones: the `AlgebraicGeometry.DeligneSystem` structure demands the ideal-power
presentation, and the cone has to be taken at the level of complexes for it to have one.

The inverse system of distinguished triangles is then the system of the cone triangles of the
`α_n`, which is `AlgebraicGeometry.DeligneTriangle.mappingConeTriangleFunctor`; each is
distinguished by `DerivedCategory.mappingCone_triangle_distinguished`. Its restriction to `U` is
the constant system at the cone triangle of `α^•`, because the inclusion `𝓘^n𝓕^• ⟶ 𝓕^•` becomes
an isomorphism on `U` (the ideal is the unit ideal away from its support,
`AlgebraicGeometry.DeligneTriangle.isIso_restrict_idealPowerComplex_inclusion`) and then the
third vertex follows by the five lemma. Finally the restricted triangle is identified with the
given one by `TR3` and the fact that a morphism of distinguished triangles which is invertible on
two vertices is invertible on the third,
`AlgebraicGeometry.DeligneTriangle.nonempty_triangle_iso_of_mor₁`.

These triangles are built in `D(𝒪_X)`; all their vertices lie in `D^b_{Coh}(𝒪_X)`, a full
triangulated subcategory, so the system lifts to an inverse system of distinguished triangles of
`D^b_{Coh}(𝒪_X)` (`AlgebraicGeometry.DeligneTriangle.exists_triangleFunctor_lift`), and the
identifications of its vertex systems and of its restriction to `U` are transported back along
the fully faithful inclusions.

## Main definitions

* `AlgebraicGeometry.DeligneTriangle.idealPowerFunctor`: `M ↦ 𝓘^nM`, as an additive functor.
* `AlgebraicGeometry.DeligneTriangle.deligneSystemOfComplex`: the Deligne system `(𝓘^n𝓕^•)` of a
  bounded complex of coherent modules.
* `AlgebraicGeometry.DeligneTriangle.conePowerSystem`: the ideal-power presentation of `C(α^•)`
  whose `n`-th complex is `C(α_n)^•`.
* `AlgebraicGeometry.DeligneTriangle.deligneSystemOfMappingCone`: the Deligne system of the cone.
* `AlgebraicGeometry.DeligneTriangle.CoherentComplexModel`: a coherent complex model over `X` of
  a morphism of `D^b_{Coh}(𝒪_U)`.

## Main results

* `AlgebraicGeometry.mem_boundedCoherentDerived_restrict`: restriction along an open immersion
  preserves `D^b_{Coh}`, whence the restriction functor
  `AlgebraicGeometry.restrictBoundedCoherentLift : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_U)`.

## Implementation notes

**The third vertex.** The triangle `K ⟶ L ⟶ M ⟶ K[1]` enters only through `TR3`: the third
vertex of the constructed system is the cone of the model, and no particular shape of `M` is
used.

**Which derived category.** There are two `HasDerivedCategory` instances available for
`X.Modules`: the global `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, whose morphisms
live in universe `u`, and `CategoryTheory.HasDerivedCategory.standard`, whose morphisms live in
universe `u + 1`. They are *different* categories, and `AlgebraicGeometry.boundedCoherentDerived`
denotes different things depending on which is ambient. This file is about the second one: it
installs `CategoryTheory.HasDerivedCategory.standard` as a local instance **at priority 10000**,
which beats the global instance's default priority, so that the choice does not depend on whether
the global one happens to be in scope through some import. That is the model of
`SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom`, where
`AlgebraicGeometry.DeligneSystem` and `AlgebraicGeometry.BoundedCoherentDerived` are declared,
and of
`Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated`, whose
triangulatedness instance for `D^b_{Coh}(𝒪_X)` is what this file consumes; a mismatch would be a
type error at every use of `AlgebraicGeometry.DeligneSystem` below rather than a silent change of
statement, because the Deligne systems this file builds are built field by field.

## References

* [Stacks Project, Tag 0G4M](https://stacks.math.columbia.edu/tag/0G4M)
* [Stacks Project, Tag 0G4L](https://stacks.math.columbia.edu/tag/0G4L)
* [Stacks Project, Tag 0G48](https://stacks.math.columbia.edu/tag/0G48)
* [Stacks Project, Tag 0G2H](https://stacks.math.columbia.edu/tag/0G2H)
* [Stacks Project, Tag 0FDB](https://stacks.math.columbia.edu/tag/0FDB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open DCAG.AlgebraicGeometry.IdealPower

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {U X : Scheme.{u}}

/-! ### The value on `U` of a Deligne system -/

/-- **Restriction along an open immersion preserves `D^b_{Coh}`.** Restriction commutes with the
cohomology sheaves of the derived category, preserves vanishing, and carries coherent modules to
coherent modules. -/
public lemma mem_boundedCoherentDerived_restrict (j : U ⟶ X) [IsOpenImmersion j]
    [IsLocallyNoetherian X] (L : DerivedCategory X.Modules) (hL : boundedCoherentDerived X L) :
    boundedCoherentDerived U ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj L) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := hL
  refine ⟨⟨⟨a, fun i hi => ?_⟩, ⟨b, fun i hi => ?_⟩⟩, fun i => ?_⟩
  · exact ((Scheme.Modules.restrictFunctor j).map_isZero (ha i hi)).of_iso
      (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso i).app L)
  · exact ((Scheme.Modules.restrictFunctor j).map_isZero (hb i hi)).of_iso
      (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso i).app L)
  · have : ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsCoherent := hc i
    exact (coherentInModules U).prop_of_iso
      (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso i).app L).symm
      (DCAG.Algebraization.isCoherent_restrict_of_isOpenImmersion j _)

end AlgebraicGeometry

end
