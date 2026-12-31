/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/ResolutionPostnikov.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleVanishingOnClosedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowDerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessLeray
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSectionsOfTheRingedSite
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatDegreeZeroDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatGlobalSectionsBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentCompactDualizable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.CohomologyGapSplitting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DiagonalCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.FullyFaithfulNegativeExt
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.ShiftSumsVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.TransformedComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.DeligneSystemTriangleExtensionCoherent
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplexFunctor
public import Preliminaries.CohomologyOfSheaves.CompactSubset.ProperBaseChangeAtAPoint
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangeCriteria
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualCanonicalPairing
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RetractOfAPerfectObject
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.BoundedAmplitude
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.DerivedCategories.BoundedWindows
public import Preliminaries.DerivedCategories.CompactObjects.ClassicalGenerator
public import Preliminaries.DerivedCategories.DerivedCategory.KGroup
public import Preliminaries.DerivedCategories.DerivedCategory.PostnikovHeartResolution
public import Preliminaries.DerivedCategories.Resolution.ProjectiveDimensionTruncation
public import Preliminaries.ModulesOnSites.Sheaf.EtaSheafFunctor
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
public import Preliminaries.SheavesOfModules.BlowupAmpleFamily.Coproduct
public import Preliminaries.Topology.Dimension.CoheightClosedSubset
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChangeDegreeOne
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.SymGenSections
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullbackIso
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PushforwardUnit
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.Bundle
public import SchemeTheory.ChowHomologyAndChernClasses.RegularImmersion
public import SchemeTheory.CohomologyOfSchemes.AffineCover.Basic
public import SchemeTheory.CohomologyOfSchemes.ExtFromStructureSheaf
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.ConstructionsOfSchemes.GlobalSectionsOverField.SpecFieldFiniteSums
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafFromAffineFamily
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.DegreeOneCover
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.AffineRestrictTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition
public import SchemeTheory.ConstructionsOfSchemes.Stalk
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.Descent.TrivialModulePullback
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.RelativeProjSituation.QuasiCompact
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.Divisors.Transform.Birational
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
public import SchemeTheory.LimitsOfSchemes.ContractingRationalCurves
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeNeighbourhood
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.QuasiCompactOpenIdeal
public import SchemeTheory.PropertiesOfSchemes.LocallySplitShortExact
public import SchemeTheory.PropertiesOfSchemes.ReducedFiniteLocallyFree
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple

/-!
# The complex of derived external products of a resolution of the diagonal

Let `k` be a field, `X` a `k`-scheme and `⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0` a resolution of the
diagonal by external tensor products. Its terms and differentials are read in `D(𝒪_{X ×_k X})` as
derived external products; this is the complex (0G09) of [Stacks, Section 0G07].

## Main definitions

* `AlgebraicGeometry.DiagonalResolution.origTerm`, `AlgebraicGeometry.DiagonalResolution.origDiff`:
  the terms and the differentials of the complex.

## Main results

* `AlgebraicGeometry.DiagonalResolution.exact_boxDifferential`: the complex of external tensor
  products is exact in positive degrees.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

namespace DiagonalResolution

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} (R : DiagonalResolution A.hom)

/-- The identity functor of `D_perf(𝒪_X)` is `k`-linear. -/
theorem id_linear :
    letI := modulesLinear k A; letI := modulesLinear k A;
    (𝟭 (PerfectDerivedCategory A.left)).Linear k := by
  let := modulesLinear k A
  infer_instance

/-- A second factor of the resolution, placed in degree zero, is perfect. -/
theorem isPerfect_single_right (i : ℕ) :
    IsPerfect (X := A.left.toRingedSpace)
      ((DerivedCategory.singleFunctor A.left.Modules 0).obj (R.right i)) :=
  isPerfect_singleFunctor_of_isFiniteLocallyFree A.left (R.right i) (R.right_finiteLocallyFree i)

/-- **The complex (0G09)** `⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀` of derived external products. -/
abbrev origTerm (i : ℕ) : DerivedCategory (pullback A.hom A.hom).Modules :=
  AlgebraicGeometry.transformedTerm A A R (𝟭 _) R.isPerfect_single_right i

variable [IsProper A.hom]

/-- The differentials of the complex (0G09). -/
abbrev origDiff (i : ℕ) : R.origTerm (i + 1) ⟶ R.origTerm i :=
  AlgebraicGeometry.transformedDifferential A A R (𝟭 _) R.isPerfect_single_right
    (id_linear (A := A)) i

/-! ### The terms are the external tensor products in degree zero -/

variable [Smooth A.hom]

omit [IsProper A.hom] [Smooth A.hom] in
/-- The complex of external tensor products is exact in positive degrees. -/
theorem exact_boxDifferential (n : ℕ) :
    (ShortComplex.mk (R.boxDifferential (n + 1)) (R.boxDifferential n)
      (R.boxDifferential_comp n)).Exact := by
  have h := (R.complex.exactAt_iff' (n + 3) (n + 2) (n + 1) (by simp) (by simp)).1
    (R.acyclic (n + 2))
  let φ : ShortComplex.mk (R.complex.d (n + 3) (n + 2)) (R.complex.d (n + 2) (n + 1))
      (R.complex.d_comp_d _ _ _) ⟶ ShortComplex.mk (R.boxDifferential (n + 1))
        (R.boxDifferential n) (R.boxDifferential_comp n) :=
    { τ₁ := (R.termIso (n + 2)).hom, τ₂ := (R.termIso (n + 1)).hom, τ₃ := (R.termIso n).hom
      comm₁₂ := by simp [boxDifferential]
      comm₂₃ := by simp [boxDifferential] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1 h

/-- `𝒪_Δ`, the structure sheaf of the diagonal. -/
abbrev diagonalModule : (pullback A.hom A.hom).Modules :=
  (Scheme.Modules.pushforward (pullback.diagonal A.hom)).obj (SheafOfModules.unit _)

/-! ### The Postnikov systems -/

omit [IsProper A.hom] [Smooth A.hom] in
/-- A positive shift of an object in degrees `≤ 0` has no morphism to an object in degrees
`≥ 0`. -/
theorem subsingleton_hom_shift_of_isLE_of_isGE {W : Scheme.{u}} {K L : DerivedCategory W.Modules}
    (hK : K.IsLE 0) (hL : L.IsGE 0) (s : ℤ) (hs : 0 < s) : Subsingleton (K⟦s⟧ ⟶ L) := by
  have h : (K⟦s⟧).IsLE (-s) := DerivedCategory.TStructure.t.isLE_shift K 0 s (-s) (by lia)
  exact ⟨fun a b ↦
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE a (-s) 0 (by lia) h hL).trans
      (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE b (-s) 0 (by lia) h hL).symm⟩

end DiagonalResolution

end AlgebraicGeometry
