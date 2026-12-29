/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactlySupportedCohomology/ProperPushforwardCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImage
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated

public import Preliminaries.Tags.StacksAttribute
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
public import Mathlib.CategoryTheory.Functor.OfSequence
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
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorShortExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.DeligneSystemTriangleExtensionCoherent

/-!
# Proper pushforward on bounded coherent derived categories

Let `f : X ⟶ Y` be a proper morphism of Noetherian schemes. The derived direct image `Rf_*`
carries `D^b_{Coh}(𝒪_X)` into `D^b_{Coh}(𝒪_Y)` ([Stacks, Tag 08E2], whose input is the coherence
of higher direct images, [Stacks, Tag 02O5]), so it restricts to a triangulated functor

`Rf_* : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_Y)`.

For an open `V ⊆ Y` with `U = f⁻¹(V)` and `g : U ⟶ V` the restriction of `f`, restricting to `V`
commutes with it: `(Rf_* K)|_V ≅ Rg_*(K|_U)`, by [Stacks, Tag 08FE].

## Main definitions

* `AlgebraicGeometry.properPushforwardBoundedCoherent`: `Rf_*` on `D^b_{Coh}`.

## Main results

* `AlgebraicGeometry.hasCoherentBoundedDirectImages_of_isProper`: the higher direct images of a
  coherent module along a proper morphism to a Noetherian scheme are coherent and vanish in large
  degrees.
* `AlgebraicGeometry.mem_boundedCoherentDerived_derivedPushforward`: `Rf_*` preserves
  `D^b_{Coh}`.

## References

* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The higher direct images of a coherent module along a proper morphism** to a Noetherian
scheme are coherent ([Stacks, Tag 02O5]) and vanish in large degrees ([Stacks, Tag 01XJ]). -/
public theorem hasCoherentBoundedDirectImages_of_isProper [IsNoetherian Y] [IsProper f]
    (M : X.Modules) [M.IsCoherent] :
    DCAG.AlgebraicGeometry.ProperSupportCoherent.HasCoherentBoundedDirectImages f M := by
  refine ⟨fun p => ?_, ?_⟩
  · rcases lt_or_ge p 0 with hp | hp
    · exact (coherentInModules Y).prop_of_isZero
        (DCAG.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg f M p hp)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg hp).symm⟩
      exact ProperCoherenceWitness.higherDirectImageIsCoherent X Y f inferInstance
        inferInstance M inferInstance n
  · obtain ⟨N, hN⟩ :=
      DCAG.AlgebraicGeometry.HigherDirectImageQcoh.exists_isZero_rightDerivedPlus_pushforward f
    exact ⟨N, fun p hp => hN p hp M (isQuasicoherent_of_isCoherent M)⟩

/-- **`Rf_*` preserves `D^b_{Coh}`** for a proper morphism to a Noetherian scheme: this is
[Stacks, Tag 08E2], every coherent module having proper support. -/
public theorem mem_boundedCoherentDerived_derivedPushforward [IsNoetherian Y] [IsProper f]
    (E : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E) :
    boundedCoherentDerived Y (derivedPushforwardModules f |>.obj E) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := hE
  have hGE : E.IsGE a := (DerivedCategory.isGE_iff E a).mpr fun i hi => ha i hi
  have hLE : E.IsLE (a + (((b - a).toNat : ℕ) : ℤ)) :=
    (DerivedCategory.isLE_iff E _).mpr fun i hi => hb i (by omega)
  open DCAG.AlgebraicGeometry.ProperSupportCoherent in
  exact derivedCategoryBBounded_derivedPushforward_of_bounded
    f (b - a).toNat a E (fun j _ => by
      have : ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent := hc j
      exact hasCoherentBoundedDirectImages_of_isProper f _) hGE hLE

/-- **`Rf_* : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_Y)`** for a proper morphism `f` to a Noetherian
scheme: the derived direct image, which preserves bounded coherent objects by
`AlgebraicGeometry.mem_boundedCoherentDerived_derivedPushforward`. -/
public abbrev properPushforwardBoundedCoherent [IsNoetherian Y] [IsProper f] :
    BoundedCoherentDerived X ⥤ BoundedCoherentDerived Y :=
  (boundedCoherentDerived Y).lift ((boundedCoherentDerived X).ι ⋙ derivedPushforwardModules f)
    fun E => mem_boundedCoherentDerived_derivedPushforward f E.obj E.property

end AlgebraicGeometry

end
