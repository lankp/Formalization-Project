/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
import Mathlib.Data.ENat.BigOperators
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.Tactic
import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
import SchemeTheory.Divisors.DivisorPicardClass
import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
import SchemeTheory.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import SchemeTheory.Divisors.ReducedSubschemeStalkInf
import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
import SchemeTheory.MoreOnMorphisms.Basic
import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
import SchemeTheory.Varieties.ComponentMultiplicity.Basic
import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
import SchemeTheory.Varieties.Defs.Dimension.Components

/-!
# The ideals of integral closed subschemes in a local ring

An integral closed subscheme of a scheme `Y` is given by its generic point `t`.  Its ideal in the
local ring at a point `y` is a prime ideal if `t` specializes to `y`, and the unit ideal if not.
The ideal of a finite union of such subschemes is the intersection.

## Main results

* `AlgebraicGeometry.isPrime_stalk_vanishingIdeal_closure`: the ideal is prime.
* `AlgebraicGeometry.specializes_of_stalk_vanishingIdeal_closure_le`: an inclusion of the ideals
  gives a specialization of the generic points.
* `AlgebraicGeometry.stalk_vanishingIdeal_closure_eq_comap`: the ideal consists of the functions
  which vanish at `t`.
* `AlgebraicGeometry.stalk_vanishingIdeal_eq_iInf`: the ideal of a finite union.
-/

public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} {t t' y : Y}

/-- On an affine neighbourhood of `y` the ideal is the extension of the prime ideal of `t`, which is
its preimage. -/
private theorem comap_stalk_vanishingIdeal_closure {U : Y.Opens} (hU : IsAffineOpen U)
    (hy : y ∈ U) (ht : t ∈ U) (h : t ⤳ y) :
    (IdealSheafData.stalk (vanishingIdeal ⟨closure {t}, isClosed_closure⟩) y).IsPrime ∧
      (IdealSheafData.stalk (vanishingIdeal ⟨closure {t}, isClosed_closure⟩) y).comap
        (Y.presheaf.germ U y hy).hom = (hU.primeIdealOf ⟨t, ht⟩).asIdeal := by
  let : Algebra Γ(Y, U) (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) (hU.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hy⟩
  have e := (IdealSheafData.stalk_eq_map_germ (vanishingIdeal ⟨closure {t}, isClosed_closure⟩) y
    ⟨U, hU⟩ hy).trans (congrArg (Ideal.map (algebraMap Γ(Y, U) (Y.presheaf.stalk y)))
      (DCAG.Divisors.ideal_vanishingIdeal_closure_singleton t ⟨U, hU⟩ hU ht))
  have hle : (hU.primeIdealOf ⟨t, ht⟩).asIdeal ≤ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
    refine (PrimeSpectrum.le_iff_specializes _ _).2
      (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 ?_)
    rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf]
  have hd : Disjoint ((hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl : Set Γ(Y, U))
      (hU.primeIdealOf ⟨t, ht⟩).asIdeal :=
    Set.disjoint_left.2 fun a ha ha' ↦ ha (hle ha')
  rw [e]
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint _ _ _ (hU.primeIdealOf ⟨t, ht⟩).2 hd,
    IsLocalization.under_map_of_isPrime_disjoint _ _ (hU.primeIdealOf ⟨t, ht⟩).2 hd⟩

/-- **The ideal of an integral closed subscheme in a local ring is prime.** -/
theorem isPrime_stalk_vanishingIdeal_closure (h : t ⤳ y) :
    (IdealSheafData.stalk (vanishingIdeal ⟨closure {t}, isClosed_closure⟩) y).IsPrime := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  exact (comap_stalk_vanishingIdeal_closure hU hy (h.mem_open U.isOpen hy) h).1

/-- The ideal of the closure of `t` in the local ring at `y` is the prime ideal of the
functions which vanish at `t`. -/
theorem stalk_vanishingIdeal_closure_eq_comap (h : t ⤳ y) :
    IdealSheafData.stalk (vanishingIdeal ⟨closure {t}, isClosed_closure⟩) y =
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk t)).comap
        (Y.presheaf.stalkSpecializes h).hom := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have ht := h.mem_open U.isOpen hy
  let : Algebra Γ(Y, U) (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have : IsLocalization.AtPrime (Y.presheaf.stalk y) (hU.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hy⟩
  have e : (IdealSheafData.stalk (vanishingIdeal ⟨closure {t}, isClosed_closure⟩) y).comap
      (algebraMap Γ(Y, U) (Y.presheaf.stalk y)) = ((IsLocalRing.maximalIdeal
        (Y.presheaf.stalk t)).comap (Y.presheaf.stalkSpecializes h).hom).comap
          (algebraMap Γ(Y, U) (Y.presheaf.stalk y)) := by
    refine (comap_stalk_vanishingIdeal_closure hU hy ht h).2.trans ?_
    rw [hU.primeIdealOf_eq_map_closedPoint, Ideal.comap_comap]
    exact congrArg (fun f ↦ Ideal.comap (CommRingCat.Hom.hom f) _)
      (Y.presheaf.germ_stalkSpecializes hy h).symm
  let M := (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
  exact (IsLocalization.map_under M _ _).symm.trans
    ((congrArg (Ideal.map _) e).trans (IsLocalization.map_under M _ _))

/-- If the ideal of the closure of `t` in the local ring at `y` is contained in the one of the
closure of `t'`, then `t` specializes to `t'`. -/
theorem specializes_of_stalk_vanishingIdeal_closure_le (h : t ⤳ y) (h' : t' ⤳ y)
    (hle : IdealSheafData.stalk (vanishingIdeal ⟨closure {t}, isClosed_closure⟩) y ≤
      IdealSheafData.stalk (vanishingIdeal ⟨closure {t'}, isClosed_closure⟩) y) : t ⤳ t' := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have ht := h.mem_open U.isOpen hy
  have ht' := h'.mem_open U.isOpen hy
  have e := Ideal.comap_mono (f := (Y.presheaf.germ U y hy).hom) hle
  rw [(comap_stalk_vanishingIdeal_closure hU hy ht h).2,
    (comap_stalk_vanishingIdeal_closure hU hy ht' h').2] at e
  have := ((PrimeSpectrum.le_iff_specializes _ _).1 e).map hU.fromSpec.continuous
  rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at this

/-- **The ideal of a finite union of integral closed subschemes** in the local ring at `y` is the
intersection of the prime ideals of those which contain `y`. -/
theorem stalk_vanishingIdeal_eq_iInf [IsLocallyNoetherian Y] {T : Set Y} (hT : T.Finite)
    {Z : Closeds Y} (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) (y : Y) :
    IdealSheafData.stalk (vanishingIdeal Z) y = ⨅ t : {t : T // t.1 ⤳ y},
      IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y := by
  have := hT.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  have hZ' : Z = ⨆ j : Fin m, (⟨closure {(e.symm j).1}, isClosed_closure⟩ : Closeds Y) := by
    refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun j x hx ↦ ?_)
    · rw [← SetLike.mem_coe, hZ] at hx
      obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.1 hx
      refine le_iSup (fun j : Fin m ↦ (⟨closure {(e.symm j).1}, isClosed_closure⟩ : Closeds Y))
        (e ⟨t, ht⟩) ?_
      rwa [← SetLike.mem_coe, e.symm_apply_apply]
    · rw [← SetLike.mem_coe, hZ]
      exact Set.mem_biUnion (e.symm j).2 hx
  rw [hZ', Scheme.IdealSheafData.vanishingIdeal_iSup, IdealSheafData.stalk_iInf_fin]
  refine le_antisymm (le_iInf fun t ↦ iInf_le_of_le (e t.1) ?_) (le_iInf fun j ↦ ?_)
  · rw [e.symm_apply_apply]
  · by_cases hj : (e.symm j).1 ⤳ y
    · exact iInf_le_of_le ⟨e.symm j, hj⟩ le_rfl
    · refine le_top.trans ((DCAG.Divisors.stalk_eq_top_iff_notMem_support _ _).2 fun hy ↦ hj ?_).ge
      rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hy
      exact specializes_iff_mem_closure.2 hy

end AlgebraicGeometry
