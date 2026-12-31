/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingComplex.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualExtDepthDimension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.LongExactSequence.Triangulated
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedUniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityCompleteLocal
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.MoreOnAlgebra.LocalCohomology.TopLocalCohomology
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.ClosedPoints
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# The dualizing complex of a scheme of dimension at most one over a field

Let `X` be a proper scheme of dimension at most one over a field `k` and let `ω_X^•` be a dualizing
complex on `X` whose stalk at each closed point is normalized. Then `ω_X^•` has cohomology only in
the degrees `-1` and `0`, and at a point of `X` the degree-zero cohomology of the stalk complex
`ω_{X,x}^•` is nonzero exactly when the local ring `𝒪_{X,x}` has dimension zero, or has dimension
one and is not Cohen--Macaulay.

## Main results

* `Dualizing.isZero_homology_of_isNormalizedDualizingComplex_of_ringKrullDim_le_one`: over a
  Noetherian local ring of dimension at most one a normalized dualizing complex has cohomology only
  in degrees `-1` and `0`.
* `Dualizing.nontrivial_homology_zero_iff_depth_eq_zero`: the degree-zero cohomology of a
  normalized dualizing complex is nonzero exactly when the ring has depth zero.
* `DCAG.Duality.isZero_homology_derivedStalk_of_ne`: [Stacks, Tag 0BS2], clause (1), on the stalk
  complexes and on the cohomology sheaves.
* `DCAG.Duality.isCoherent_homology_neg_one`: the coherence assertion of [Stacks, Tag 0BS2], clause
  (2).
* `DCAG.Duality.nontrivial_homology_zero_derivedStalk_iff`: [Stacks, Tag 0BS2], clause (3).

## References

* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- The `i`-th cohomology of a complex is nontrivial exactly when `Ext^i(A, K)` is. -/
private theorem nontrivial_homology_iff_nontrivial_moduleExtInto {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    Nontrivial ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) ↔
      Nontrivial (moduleExtInto A K i) :=
  (Equiv.nontrivial_congr
    (DCAG.LocalCohomology.extSingleRegularLinearEquivHomology A K i).toEquiv).symm

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- Over a Noetherian local ring of Krull dimension at most one, a normalized dualizing complex
has vanishing cohomology outside the degrees `-1` and `0`. -/
theorem isZero_homology_of_isNormalizedDualizingComplex_of_ringKrullDim_le_one
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsNormalizedDualizingComplex.{u, 0} K)
    (hdim : ringKrullDim A ≤ 1) {i : ℤ} (hi : i ≠ -1) (hi0 : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  by_contra hcon
  have hext : Nontrivial (moduleExtInto A K (-(-i))) := by
    rw [neg_neg]
    exact (nontrivial_homology_iff_nontrivial_moduleExtInto K i).mp
      (not_subsingleton_iff_nontrivial.mp hcon)
  obtain ⟨d, hd, hmem⟩ := moduleExtInto_degree_range K hK (-i) hext
  rw [Module.supportDim_self_eq_ringKrullDim] at hd
  have hd1 : d ≤ 1 := by
    rw [hd] at hdim
    exact_mod_cast hdim
  obtain ⟨hlo, hhi⟩ := hmem
  lia

/-- The degree-zero cohomology of a normalized dualizing complex over a Noetherian local ring is
nonzero exactly when the ring has depth zero. -/
theorem nontrivial_homology_zero_iff_depth_eq_zero
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsNormalizedDualizingComplex.{u, 0} K) :
    Nontrivial ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj K) ↔
      Module.depth A (IsLocalRing.maximalIdeal A) A = 0 := by
  obtain ⟨delta, hleast, hdepth⟩ :=
    depth_eq_least_nonzero_negative_ext (M := A) K hK inferInstance
  rw [nontrivial_homology_iff_nontrivial_moduleExtInto, hdepth]
  refine ⟨fun h0 ↦ by simp [Nat.le_zero.mp (hleast.2 h0)], fun h0 ↦ ?_⟩
  obtain rfl : delta = 0 := by exact_mod_cast h0
  exact hleast.1

/-- A Noetherian local ring of Krull dimension at most one has depth zero exactly when its
dimension is zero, or its dimension is one and it is not Cohen--Macaulay. -/
theorem depth_eq_zero_iff_of_ringKrullDim_le_one (hdim : ringKrullDim A ≤ 1) :
    Module.depth A (IsLocalRing.maximalIdeal A) A = 0 ↔
      ringKrullDim A = 0 ∨ ringKrullDim A = 1 ∧ ¬ IsCohenMacaulayLocalRing A := by
  have hI : IsLocalRing.maximalIdeal A • (⊤ : Submodule A A) ≠ ⊤ := by
    rw [smul_eq_mul, Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  have hcm : IsCohenMacaulayLocalRing A ↔
      ((Module.depth A (IsLocalRing.maximalIdeal A) A : ℕ∞) : WithBot ℕ∞) = ringKrullDim A :=
    isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay A
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim A = ((d : ℕ∞) : WithBot ℕ∞) := by
    rw [← Module.supportDim_self_eq_ringKrullDim]
    exact Module.exists_supportDim_eq_natCast A A
  have hledep : Module.depth A (IsLocalRing.maximalIdeal A) A ≤ (d : ℕ∞) := by
    have h := Module.depth_le_supportDim A (IsLocalRing.maximalIdeal A) A hI
    rw [Module.supportDim_self_eq_ringKrullDim, hd] at h
    exact_mod_cast h
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.depth A (IsLocalRing.maximalIdeal A) A = (n : ℕ∞) :=
    (ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hledep)).imp fun _ h ↦ h.symm
  have hnd : n ≤ d := by
    rw [hn] at hledep
    exact_mod_cast hledep
  have hd1 : d ≤ 1 := by
    have h : ((d : ℕ∞) : WithBot ℕ∞) ≤ 1 := hd ▸ hdim
    exact_mod_cast h
  rw [hcm, hn, hd]
  interval_cases d <;> interval_cases n <;> simp

end Dualizing

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The Krull dimension of a local ring of a scheme is bounded by the dimension of the scheme. -/
private theorem ringKrullDim_stalk_le_topologicalKrullDim (Y : Scheme.{u}) (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) ≤ topologicalKrullDim Y := by
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk Y]
  exact le_iSup (fun z : Y ↦ ringKrullDim (Y.presheaf.stalk z)) y

/-- [Stacks, Tag 0BS2], clause (1), at a point. On a proper scheme of dimension at most one over a
field, a dualizing complex whose stalk at `x` is normalized has vanishing cohomology there outside
the degrees `-1` and `0`. -/
theorem isZero_homology_derivedStalk_of_ne (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (ω : DerivedCategory X.Modules) (x : X)
    (hω : letI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
      _root_.Dualizing.IsNormalizedDualizingComplex.{u, 0} ((derivedStalkFunctor x).obj ω))
    {i : ℤ} (hi : i ≠ -1) (hi0 : i ≠ 0) :
    letI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) i).obj
      ((derivedStalkFunctor x).obj ω)) :=
  let : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  _root_.Dualizing.isZero_homology_of_isNormalizedDualizingComplex_of_ringKrullDim_le_one _ hω
    ((ringKrullDim_stalk_le_topologicalKrullDim X x).trans hdim) hi hi0

/-- [Stacks, Tag 0BS2], clause (2), coherence. The dualizing sheaf `ω_X = H^{-1}(ω_X^•)` of a
dualizing complex on a proper scheme over a field is a coherent `𝒪_X`-module. -/
theorem isCoherent_homology_neg_one (f : X ⟶ Spec (.of k)) [IsProper f]
    (ω : DerivedCategory X.Modules)
    (hω : letI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
      IsDualizingComplex ω) :
    _root_.SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor X.Modules (-1)).obj ω) :=
  let : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  isCoherent_homology_of_isDualizingComplex hω (-1)

/-- [Stacks, Tag 0BS2], clause (3). On a proper scheme of dimension at most one over a field, the
degree-zero cohomology of the stalk at `x` of a dualizing complex normalized there is nonzero
exactly when `𝒪_{X,x}` has dimension zero, or has dimension one and is not Cohen--Macaulay. -/
theorem nontrivial_homology_zero_derivedStalk_iff (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (ω : DerivedCategory X.Modules) (x : X)
    (hω : letI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
      _root_.Dualizing.IsNormalizedDualizingComplex.{u, 0} ((derivedStalkFunctor x).obj ω)) :
    letI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
    (Nontrivial ((DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
        ((derivedStalkFunctor x).obj ω)) ↔
      ringKrullDim (X.presheaf.stalk x) = 0 ∨
        ringKrullDim (X.presheaf.stalk x) = 1 ∧
          ¬ IsCohenMacaulayLocalRing (X.presheaf.stalk x)) :=
  let : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  (_root_.Dualizing.nontrivial_homology_zero_iff_depth_eq_zero _ hω).trans
    (_root_.Dualizing.depth_eq_zero_iff_of_ringKrullDim_le_one
      ((ringKrullDim_stalk_le_topologicalKrullDim X x).trans hdim))

end DCAG.Duality
