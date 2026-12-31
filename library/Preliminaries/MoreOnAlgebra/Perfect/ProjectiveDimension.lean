/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension.FiniteResolution
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Perfect.Module

/-!
# Perfect modules and projective dimension

A finite module over a Noetherian ring is perfect if and only if it has finite projective dimension.
A regular ring of finite Krull dimension has finite global dimension (Stacks 00OE).  Hence over such
a ring every complex with bounded and finite cohomology is isomorphic to a bounded complex of finite
projective modules.

## Main results

* `DCAG.Perfect.exists_hasProjectiveDimensionLT_of_isPerfectModule`: over a Noetherian ring a
  finite perfect module has finite projective dimension.
* `DCAG.Perfect.isPerfectModule_of_hasProjectiveDimensionLE`: the converse.
* `IsRegularRing.exists_forall_hasProjectiveDimensionLE`: a regular ring of finite Krull dimension
  has finite global dimension.
* `DCAG.Perfect.isPerfect_of_isRegularRing`: over such a ring a complex with bounded and
  finite cohomology is perfect.

## References

* [Stacks, Tags 00OE, 066Q, 066U]
-/

public section

open CategoryTheory DerivedCategory

universe u

/-- A regular ring of finite Krull dimension has finite global dimension: the projective dimensions
of all modules have a common bound (AxiomMath's `isRegularRing_tfae`, Stacks 00OE). -/
theorem IsRegularRing.exists_forall_hasProjectiveDimensionLE {B : Type u} [CommRing B]
    [IsRegularRing B] (hB : ringKrullDim B ≠ ⊤) :
    ∃ n : ℕ, ∀ M : ModuleCat.{u} B, HasProjectiveDimensionLE M n := by
  cases subsingleton_or_nontrivial B with
  | inl _ =>
    refine ⟨0, fun M ↦ (projectiveDimension_le_iff M 0).1 ?_⟩
    have : Subsingleton M := Module.subsingleton B M
    rw [(projectiveDimension_eq_bot_iff M).2 (ModuleCat.isZero_of_subsingleton M)]
    exact bot_le
  | inr _ =>
    have hB₀ : ringKrullDim B ≠ ⊥ :=
      ne_bot_of_le_ne_bot WithBot.zero_ne_bot ringKrullDim_nonneg_of_nontrivial
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 hB₀
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 fun h : d = ⊤ ↦ hB (by rw [← hd, h]; rfl)
    have h := (isRegularRing_tfae (R := B) n).out 1 2
    exact ⟨n, fun M ↦ (projectiveDimension_le_iff M n).1
      ((le_iSup _ M).trans (h.2 ⟨inferInstance, hd.symm⟩).le)⟩

namespace DCAG.Perfect

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- Over a Noetherian ring a finite module which is perfect has finite projective dimension
(AxiomMath's `isPerfectModule_iff_exists_finite_projective_resolution`, Stacks 066Q, and
`ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite`). -/
lemma exists_hasProjectiveDimensionLT_of_isPerfectModule {B : Type u} [CommRing B]
    [IsNoetherianRing B] {M : Type u} [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hM : IsPerfectModule (R := B) M) :
    ∃ n, HasProjectiveDimensionLT (ModuleCat.of B M) n := by
  obtain ⟨d, F, hF, hd⟩ := (isPerfectModule_iff_exists_finite_projective_resolution M).1 hM
  have := F.quasiIso
  exact ⟨d + 1, (ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite
    (ModuleCat.of B M) d).2 ⟨{
      complex := F.complex
      property := fun n ↦ ⟨(IsProjective.iff_projective _).1 (hF n).2, (hF n).1⟩
      π := F.π }, hd⟩⟩

/-- Over a Noetherian ring a finite module of finite projective dimension has a finite resolution
by finite projective modules, and so it is perfect (AxiomMath's
`ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite` and
`isPerfectModule_iff_exists_finite_projective_resolution`, Stacks 066Q). -/
lemma isPerfectModule_of_hasProjectiveDimensionLE {B : Type u} [CommRing B] [IsNoetherianRing B]
    (M : ModuleCat.{u} B) [Module.Finite B M] (n : ℕ) [HasProjectiveDimensionLE M n] :
    IsPerfectModule (R := B) M := by
  obtain ⟨F, hF⟩ :=
    (ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite M n).1 ‹_›
  exact (isPerfectModule_iff_exists_finite_projective_resolution M).2 ⟨n,
    { complex := F.complex
      hasHomology := inferInstance
      π := F.π
      quasiIso := F.quasiIso },
    fun i ↦ ⟨(F.property i).2, (IsProjective.iff_projective _).2 (F.property i).1⟩, hF⟩

/-- Over a regular ring of finite Krull dimension, a complex with bounded and finite cohomology is
isomorphic to a bounded complex of finite projective modules.  This follows from AxiomMath's
`isPerfect_of_bounded_of_cohomology_isPerfect` (Stacks 066U). -/
theorem isPerfect_of_isRegularRing {B : Type u} [CommRing B] [IsRegularRing B]
    (hB : ringKrullDim B ≠ ⊤) {K : DerivedCategory (ModuleCat.{u} B)}
    (hK : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} B ↦ Module.Finite B X) K) : IsPerfect K := by
  obtain ⟨n, hn⟩ := IsRegularRing.exists_forall_hasProjectiveDimensionLE hB
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hfin⟩ := hK
  refine isPerfect_of_bounded_of_cohomology_isPerfect K
    ⟨⟨a, (isGE_iff K a).2 ha⟩, ⟨b, (isLE_iff K b).2 hb⟩⟩ fun i ↦ ?_
  have := hfin i
  exact isPerfectModule_of_hasProjectiveDimensionLE _ n

end DCAG.Perfect
