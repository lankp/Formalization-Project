/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactlySupportedCohomology/ProperPushforwardCoherent.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Modules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.DeligneSystemTriangleExtensionCoherent
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.IdealTimesModule
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# Proper pushforward on bounded coherent derived categories

Let `f : X ⟶ Y` be a proper morphism of Noetherian schemes. The derived direct image restricts to a
triangulated functor `Rf_* : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_Y)` ([Stacks, Tag 08E2]). For an open
`V ⊆ Y` with `U = f⁻¹(V)` and `g : U ⟶ V` the restriction of `f`, `(Rf_* K)|_V ≅ Rg_*(K|_U)`
([Stacks, Tag 08FE]).

## Main definitions

* `AlgebraicGeometry.properPushforwardBoundedCoherent`: `Rf_*` on `D^b_{Coh}`.

## Main results

* `AlgebraicGeometry.hasCoherentBoundedDirectImages_of_isProper`: the higher direct images of a
  coherent module along a proper morphism to a Noetherian scheme are coherent and vanish in large
  degrees.
* `AlgebraicGeometry.mem_boundedCoherentDerived_derivedPushforward`: `Rf_*` preserves `D^b_{Coh}`.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The higher direct images of a coherent module along a proper morphism to a Noetherian scheme are
coherent [Stacks, Tag 02O5] and vanish in large degrees [Stacks, Tag 01XJ]. -/
theorem hasCoherentBoundedDirectImages_of_isProper [IsNoetherian Y] [IsProper f]
    (M : X.Modules) [M.IsCoherent] :
    DCAG.AlgebraicGeometry.ProperSupportCoherent.HasCoherentBoundedDirectImages f M := by
  refine ⟨fun p ↦ ?_, ?_⟩
  · rcases lt_or_ge p 0 with hp | hp
    · exact (coherentInModules Y).prop_of_isZero
        (DCAG.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg f M p hp)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg hp).symm⟩
      exact ProperCoherenceWitness.isCoherent_higherDirectImage f M n
  · obtain ⟨N, hN⟩ :=
      DCAG.AlgebraicGeometry.HigherDirectImageQcoh.exists_isZero_rightDerivedPlus_pushforward f
    exact ⟨N, fun p hp ↦ hN p hp M (SheafOfModules.isQuasicoherent_of_isCoherent M)⟩

/-- For a proper morphism to a Noetherian scheme `Rf_*` preserves `D^b_{Coh}`. -/
theorem mem_boundedCoherentDerived_derivedPushforward [IsNoetherian Y] [IsProper f]
    (E : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E) :
    boundedCoherentDerived Y (derivedPushforwardModules f |>.obj E) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := hE
  have hGE : E.IsGE a := (DerivedCategory.isGE_iff E a).mpr fun i hi ↦ ha i hi
  have hLE : E.IsLE (a + (((b - a).toNat : ℕ) : ℤ)) :=
    (DerivedCategory.isLE_iff E _).mpr fun i hi ↦ hb i (by lia)
  open DCAG.AlgebraicGeometry.ProperSupportCoherent in
  exact derivedCategoryBBounded_derivedPushforward_of_bounded
    f (b - a).toNat a E (fun j _ ↦ by
      have : ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent := hc j
      exact hasCoherentBoundedDirectImages_of_isProper f _) hGE hLE

/-- `Rf_* : D^b_{Coh}(𝒪_X) ⥤ D^b_{Coh}(𝒪_Y)` for a proper morphism `f` to a Noetherian scheme: the
derived direct image, which preserves bounded coherent objects by
`AlgebraicGeometry.mem_boundedCoherentDerived_derivedPushforward`. -/
abbrev properPushforwardBoundedCoherent [IsNoetherian Y] [IsProper f] :
    BoundedCoherentDerived X ⥤ BoundedCoherentDerived Y :=
  (boundedCoherentDerived Y).lift ((boundedCoherentDerived X).ι ⋙ derivedPushforwardModules f)
    fun E ↦ mem_boundedCoherentDerived_derivedPushforward f E.obj E.property

end AlgebraicGeometry
