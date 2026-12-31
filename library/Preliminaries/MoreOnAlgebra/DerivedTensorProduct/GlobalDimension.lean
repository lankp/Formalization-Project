/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.CommutativeAlgebra.GlobalDimension.Defs
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor
import Preliminaries.MoreOnAlgebra.TorAmplitude.GlobalDimension

/-!
# Derived extension of scalars over a regular ring of finite dimension

Let `f : R →+* R'` be a homomorphism of commutative rings and `M` an `R`-module of projective
dimension at most `d`.  Then `Tor_i^R(R', M) = 0` for `i > d`, that is, `M ⊗ᴸ_R R'` has no
cohomology in degrees below `-d`.  A regular Noetherian ring of dimension at most `d` has global
dimension at most `d` (Stacks, Tag 00OE), so the bound holds for all its modules.

## Main results

* `RingTheory.TorIndependence.isGE_totalDerivedExtensionScalars_single`: the bound for a module of
  projective dimension at most `d`.
* `ringGlobalDimension_le_of_isRegularRing`: the global dimension of a regular ring.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 00O5, 00OE.

## Tags

Tor, projective dimension, global dimension, regular ring
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u

attribute [local instance] HasDerivedCategory.standard

/-- The global dimension of a regular Noetherian ring of dimension at most `d` is at most `d`
(Stacks, Tag 00OE, AxiomMath's `isRegularRing_tfae`). -/
theorem ringGlobalDimension_le_of_isRegularRing (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsRegularRing R] (d : ℕ) (h : ringKrullDim R ≤ d) : ringGlobalDimension R ≤ d := by
  cases subsingleton_or_nontrivial R with
  | inl _ =>
    refine iSup_le fun M ↦ ?_
    have := Module.subsingleton R M
    rw [(projectiveDimension_eq_bot_iff M).2 (ModuleCat.isZero_of_subsingleton M)]
    exact bot_le
  | inr _ =>
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim R = n := by
      have h₀ := ringKrullDim_nonneg_of_nontrivial (R := R)
      generalize ringKrullDim R = k at h h₀
      induction k with
      | bot => simp at h₀
      | coe k =>
        have hk : k ≤ d := by exact_mod_cast h
        exact ⟨k.toNat, by
          rw [← ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hk)]; rfl⟩
    have h₁ : IsRegularRing R ∧ ringKrullDim R = n := ⟨inferInstance, hn⟩
    have h₂ : ringGlobalDimension R = n := ((isRegularRing_tfae n).out 1 2).2 h₁
    exact h₂.trans_le (hn ▸ h)

namespace RingTheory.TorIndependence

/-- For a homomorphism `f : R →+* R'` of commutative rings and an `R`-module `M` of projective
dimension at most `d`, the cohomology of `M ⊗ᴸ_R R'` vanishes in degrees below `-d`:
`Tor_i^R(R', M) = 0` for `i > d`. -/
theorem isGE_totalDerivedExtensionScalars_single {R R' : Type u} [CommRing R] [CommRing R']
    (f : R →+* R') (M : ModuleCat.{u} R) (d : ℕ) (hM : HasProjectiveDimensionLE M d) :
    ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)).IsGE (-(d : ℤ)) := by
  obtain ⟨P, hP⟩ : ∃ P : ObjectProperty.LeftResolution (isProjective _) M,
      ∀ i, d < i → IsZero (P.complex.X i) :=
    ((hasProjectiveDimensionLE_tfae_leftResolution M d).out 1 2).1 hM
  refine (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by lia⟩
  let F := ModuleCat.extendScalars.{u, u, u} f
  exact ((ShortComplex.isZero_homology_of_isZero_X₂ _ (F.map_isZero (hP n (by lia)))).of_iso
    ((P.toProjectiveResolution P.property).isoLeftDerivedObj F n)).of_iso
      ((derivedExtensionSingleIsoLeftDerived f n).app M)

end RingTheory.TorIndependence
