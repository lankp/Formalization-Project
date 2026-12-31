/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.Equidimensional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularFibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOver
public import Mathlib.RingTheory.FiniteType
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.NoetherNormalization.Basic
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.LocalCohomology.LocalCohomology.CoherentPushforwardCriterion
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic
public import TopicsForDerivedCategoriesInGeometry.Perfectness.ClassicalGenerators

/-!
# The cuspidal cubic

Let `k` be a field.  The curve `X = Spec k[t², t³]` is an integral scheme of finite type over `k`,
quasi-excellent, regular at its generic point, and not regular.  It is Cohen–Macaulay and
equidimensional of dimension one.

## Main definitions

* `DCAG.Examples.cuspRing`: the subring `k[t², t³]` of `k[t]`.
* `DCAG.Examples.cuspObject`: its spectrum, as an object of the site.

## Main results

* `DCAG.Examples.not_isIntegrallyClosed_cuspRing`: `k[t², t³]` is not integrally closed.
* `DCAG.Examples.isQuasiExcellentSpace_cuspObject`: `X` is quasi-excellent.
* `DCAG.Examples.regularLocus_cuspObject_nonempty_and_ne_univ`: the regular locus of `X` is
  neither empty nor everything.
* `DCAG.Examples.exists_specializes_mem_regularLocus_and_notMem`: a point at which `X` is
  regular specializes to one at which it is not.
* `DCAG.Examples.isCohenMacaulay_yonedaSpace`: a Noetherian scheme with Cohen–Macaulay local
  rings is Cohen–Macaulay as an algebraic space.
* `DCAG.Examples.isCohenMacaulay_cuspObject` and
  `DCAG.Examples.dimension_cuspObject_and_isEquidimensional`: `X` is Cohen–Macaulay, and
  equidimensional of dimension one.

### Hypotheses shown to hold together

* [Lan26g, Definition 3.12, Remark 3.13, Corollary 3.10, Lemma 3.6]: a quasi-excellent space, hence
  J-2, whose regular locus is neither empty nor everything.
* [GL26b, Remark 5.5]: a regular point that specializes to a singular one.
* [Lan26k, Definitions 2.2 and 6.1, Remark 6.2, Lemmas 6.3, 6.13 and 6.14]: a space of finite type
  over a field that is Cohen–Macaulay, equidimensional of positive dimension, and not regular.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*.
* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*, Remark 5.5.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)
open scoped Polynomial
open DCAG.AlgebraicSpace DCAG.Perfectness

namespace DCAG.Examples

universe u

attribute [local instance] pointTopology

variable (k : Type u) [Field k]

/-- The ring `k[t², t³]` of the cuspidal cubic. -/
def cuspRing : Subalgebra k k[X] := Algebra.adjoin k {Polynomial.X ^ 2, Polynomial.X ^ 3}

/-- The linear coefficient of an element of `k[t², t³]` is zero. -/
theorem coeff_one_eq_zero_of_mem_cuspRing {f : k[X]} (hf : f ∈ cuspRing k) : f.coeff 1 = 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => rcases hf with rfl | rfl <;> simp [Polynomial.coeff_X_pow]
  | algebraMap a => simp
  | add f g _ _ hf hg => simp [hf, hg]
  | mul f g _ _ hf hg => simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, hf, hg]

instance : Algebra.FiniteType k (cuspRing k) :=
  (Subalgebra.fg_iff_finiteType _).1
    (Subalgebra.fg_def.2 ⟨{Polynomial.X ^ 2, Polynomial.X ^ 3}, Set.toFinite _, rfl⟩)

instance : IsNoetherianRing (cuspRing k) := Algebra.FiniteType.isNoetherianRing k _

/-- The ring `k[t², t³]` is not integrally closed: `t = t³ / t²` is integral over it. -/
theorem not_isIntegrallyClosed_cuspRing : ¬ IsIntegrallyClosed (cuspRing k) := by
  intro h
  let a : cuspRing k := ⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩
  let b : cuspRing k := ⟨Polynomial.X ^ 3, Algebra.subset_adjoin (by simp)⟩
  have hab : a ^ 2 ∣ b ^ 2 := ⟨a, Subtype.ext (by simp [a, b]; ring)⟩
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 hab
  have hX : (c : k[X]) = Polynomial.X := by
    refine mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) ?_
    have := congrArg Subtype.val hc
    simp only [a, b, MulMemClass.coe_mul] at this
    rw [← this]; ring
  have := coeff_one_eq_zero_of_mem_cuspRing k c.2
  simp [hX] at this

/-- The ring `k[t², t³]` is not regular. -/
theorem not_isRegularRing_cuspRing : ¬ IsRegularRing (cuspRing k) := fun _ ↦
  not_isIntegrallyClosed_cuspRing k (IsRegularRing.isIntegrallyClosed _)

/-- The Krull dimension of `k[t², t³]` is one: `k[t]` is integral over it. -/
theorem ringKrullDim_cuspRing : ringKrullDim (cuspRing k) = 1 := by
  have hX : IsIntegral (cuspRing k) (Polynomial.X : k[X]) := .of_pow two_pos
    (isIntegral_algebraMap
      (x := (⟨Polynomial.X ^ 2, Algebra.subset_adjoin (by simp)⟩ : cuspRing k)))
  have h (f : k[X]) : IsIntegral (cuspRing k) f := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => exact hf.add hg
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact (isIntegral_algebraMap (x := algebraMap k (cuspRing k) a)).mul (hX.pow n)
  rw [ringKrullDim_eq_of_injective_isIntegral (algebraMap (cuspRing k) k[X])
    Subtype.val_injective h]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k)

/-- A local domain of dimension at most one is Cohen–Macaulay: its depth is its dimension. -/
theorem isMaximalCohenMacaulay_of_ringKrullDim_le_one (A : Type u) [CommRing A] [IsDomain A]
    [IsLocalRing A] (h : ringKrullDim A ≤ 1) :
    Module.IsMaximalCohenMacaulay A A := by
  by_cases hm : IsLocalRing.maximalIdeal A = ⊥
  · exact Module.isMaximalCohenMacaulay_self_of_ringKrullDim_eq_zero
      (ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.2 hm))
  · refine le_antisymm (Module.depth_le_ringKrullDim A) (h.trans ?_)
    exact_mod_cast DCAG.LocalCohomology.one_le_depth_of_maximalIdeal_ne_bot hm

variable {k} {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

variable (k) in
/-- The structure morphism `Spec k[t², t³] ⟶ Spec k`. -/
abbrev cuspHom : Spec (.of (cuspRing k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (cuspRing k)))

instance : LocallyOfFiniteType (cuspHom k) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    ((RingHom.finiteType_algebraMap (A := k) (B := cuspRing k)).2 inferInstance)

variable (hS) in
/-- The cuspidal cubic `Spec k[t², t³]`, as an object of the site; the site contains it because it
contains `Spec k`. -/
def cuspObject : BigFppfOver B S hS :=
  BigFppfOver.siteObjectOver B S hS (AlgebraicSpace.fieldObject hS hk σ)
    (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (cuspHom k) hk) (cuspHom k)

instance : _root_.AlgebraicGeometry.IsNoetherian
    ((BigFppfOver.toScheme B S hS).obj (cuspObject hS hk σ)) :=
  inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of (cuspRing k))))

/-- The cuspidal cubic is quasi-excellent. -/
theorem isQuasiExcellentSpace_cuspObject :
    AlgebraicSpace.IsQuasiExcellentSpace (yonedaSpace B S hS (cuspObject hS hk σ)) :=
  (AlgebraicSpace.isQuasiExcellentSpace_yonedaSpace_iff _).2 fun x ↦
    have ⟨U, hx, hU⟩ := isExcellentScheme_of_locallyOfFiniteType_over_field k (cuspHom k) x
    ⟨U, hx, hU.1⟩

/-- The cuspidal cubic is regular at some point, and not at every point. -/
theorem regularLocus_cuspObject_nonempty_and_ne_univ :
    (AlgebraicSpace.regularLocus (yonedaSpace B S hS (cuspObject hS hk σ))).Nonempty ∧
      AlgebraicSpace.regularLocus (yonedaSpace B S hS (cuspObject hS hk σ)) ≠ Set.univ := by
  constructor
  · have : IsReduced ((BigFppfOver.toScheme B S hS).obj (cuspObject hS hk σ)) :=
      inferInstanceAs (IsReduced (Spec (.of (cuspRing k))))
    obtain ⟨x, hx⟩ := AlgebraicGeometry.exists_mem_regularLocus
      ((BigFppfOver.toScheme B S hS).obj (cuspObject hS hk σ))
      (Classical.arbitrary (Spec (.of (cuspRing k))))
    exact ⟨(schemePointsHomeomorph B S hS _).symm x, (mem_regularLocus_yonedaSpace_iff _ _).2
      (by rwa [Homeomorph.apply_symm_apply])⟩
  · intro h
    have hr : IsRegular (Spec (.of (cuspRing k))) := (isRegularSpace_yonedaSpace_iff _).1
      (isRegularSpace_of_regularLocus_eq_univ
        (isNoetherian_yoneda_of_isNoetherian (cuspObject hS hk σ)) h)
    exact not_isRegularRing_cuspRing k ((isRegular_spec_iff _).1 hr)

/-- On the cuspidal cubic, a point at which it is regular specializes to a point at which it is not
regular. -/
theorem exists_specializes_mem_regularLocus_and_notMem :
    ∃ p q : Pts (yonedaSpace B S hS (cuspObject hS hk σ)), p ⤳ q ∧
      p ∈ AlgebraicSpace.regularLocus (yonedaSpace B S hS (cuspObject hS hk σ)) ∧
      q ∉ AlgebraicSpace.regularLocus (yonedaSpace B S hS (cuspObject hS hk σ)) := by
  obtain ⟨⟨x, hx⟩, hne⟩ := regularLocus_cuspObject_nonempty_and_ne_univ (hS := hS) hk σ
  obtain ⟨q, hq⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  let e := schemePointsHomeomorph B S hS (cuspObject hS hk σ)
  let η : Spec (.of (cuspRing k)) := (⊥ : PrimeSpectrum (cuspRing k))
  have hη (y : Pts (yonedaSpace B S hS (cuspObject hS hk σ))) : e.symm η ⤳ y := by
    have : η ⤳ e y := (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
    simpa using this.map e.symm.continuous
  exact ⟨e.symm η, q, hη q, AlgebraicSpace.isRegularAt_of_specializes
    (AlgebraicSpace.isDecentSpace_of_isNoetherianSpace
      (isNoetherian_yoneda_of_isNoetherian _)) (hη x) hx, hq⟩

/-- The local rings of `Spec k[t², t³]` have dimension at most one, and dimension one at the closed
points. -/
theorem ringKrullDim_stalk_cusp (x : Spec (.of (cuspRing k))) :
    ringKrullDim ((Spec (.of (cuspRing k))).presheaf.stalk x) ≤ 1 ∧
      (IsClosed {x} → ringKrullDim ((Spec (.of (cuspRing k))).presheaf.stalk x) = 1) := by
  let I : Ideal (cuspRing k) := PrimeSpectrum.asIdeal x
  have hI : I.IsPrime := PrimeSpectrum.isPrime x
  let _ : Algebra (cuspRing k) ((Spec (.of (cuspRing k))).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra (cuspRing k) x
  have : IsLocalization.AtPrime ((Spec (.of (cuspRing k))).presheaf.stalk x) I :=
    StructureSheaf.IsLocalization.to_stalk (cuspRing k) x
  have h : ringKrullDim ((Spec (.of (cuspRing k))).presheaf.stalk x) = I.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height (R := cuspRing k) I _
  have hle : ringKrullDim ((Spec (.of (cuspRing k))).presheaf.stalk x) ≤ 1 := by
    rw [h, ← ringKrullDim_cuspRing k]
    exact Ideal.height_le_ringKrullDim_of_ne_top hI.ne_top
  refine ⟨hle, fun hx ↦ le_antisymm hle ?_⟩
  have hm : I.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hx
  have hne : I ≠ ⊥ := fun h₀ ↦ by
    have : IsField (cuspRing k) := by
      by_contra hf
      exact Ring.ne_bot_of_isMaximal_of_not_isField hm hf h₀
    have h₁ := ringKrullDim_eq_zero_of_isField this
    rw [ringKrullDim_cuspRing] at h₁
    exact one_ne_zero h₁
  rw [h]
  exact_mod_cast Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h₀ ↦
    hne (Ideal.height_eq_zero_iff_eq_bot.1 h₀))

/-- A point of the algebraic space of the cuspidal cubic is the image of a point of the scheme,
under the identity chart. -/
theorem exists_chartPoint_cuspObject (x : Pts (yonedaSpace B S hS (cuspObject hS hk σ))) :
    ∃ u, ChartPoint B S hS (cuspObject hS hk σ) (𝟙 _) u x := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  exact ⟨_, y, rfl, congrFun (pointsMap_id B S hS _) _⟩

/-- A Noetherian scheme all of whose local rings are Cohen–Macaulay is Cohen–Macaulay as an
algebraic space. -/
theorem isCohenMacaulay_yonedaSpace (T : BigFppfOver B S hS)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (h : ∀ t : (BigFppfOver.toScheme B S hS).obj T,
      IsCohenMacaulayLocalRing (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk t)) :
    AlgebraicSpace.IsCohenMacaulay (yonedaSpace B S hS T) := by
  intro x
  obtain ⟨y, rfl⟩ := Quot.exists_rep x
  have hN : HasEtaleLocalProperty B S hS (yonedaSpace B S hS T).1
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) :=
    (isNoetherian_yoneda_of_isNoetherian T).2.2
  have ha := (isEtale_iff_presheaf_of_yoneda B S hS _).1
    (isEtale_of_isIso B S hS (𝟙 (yoneda.obj T)))
  have hu : ChartPoint B S hS T (𝟙 _) _ (Quot.mk _ y) :=
    ⟨y, rfl, congrFun (pointsMap_id B S hS _) _⟩
  exact (AlgebraicSpace.isCohenMacaulayAt_iff_of_chartPoint hN ha hu).2
    ((isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).1 (h _))

/-- The cuspidal cubic is Cohen–Macaulay. -/
theorem isCohenMacaulay_cuspObject :
    AlgebraicSpace.IsCohenMacaulay (yonedaSpace B S hS (cuspObject hS hk σ)) :=
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (cuspObject hS hk σ)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of (cuspRing k))))
  have : IsIntegral ((BigFppfOver.toScheme B S hS).obj (cuspObject hS hk σ)) :=
    inferInstanceAs (IsIntegral (Spec (.of (cuspRing k))))
  isCohenMacaulay_yonedaSpace _ fun u ↦ (isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay _).2
    (isMaximalCohenMacaulay_of_ringKrullDim_le_one _ (ringKrullDim_stalk_cusp (k := k) u).1)

variable (hS) in
/-- The structure morphism of the cuspidal cubic, as a morphism of algebraic spaces. -/
def cuspSpaceHom : yonedaSpace B S hS (cuspObject hS hk σ) ⟶ AlgebraicSpace.fieldSpace hS hk
    σ :=
  representedSpaceMap B S hS (Over.homMk ⟨cuspHom k⟩ rfl)

/-- The cuspidal cubic is equidimensional of dimension one. -/
theorem dimension_cuspObject_and_isEquidimensional :
    dimension B S hS (yonedaSpace B S hS (cuspObject hS hk σ)).1
        (yonedaSpace B S hS (cuspObject hS hk σ)).2 = 1 ∧
      AlgebraicSpace.IsEquidimensional (yonedaSpace B S hS (cuspObject hS hk σ)) := by
  let T := cuspObject hS hk σ
  have hX : IsDecentSpace B S hS (yonedaSpace B S hS T).1 :=
    AlgebraicSpace.isDecentSpace_of_isNoetherianSpace
      (isNoetherian_yoneda_of_isNoetherian _)
  have hf : IsLocallyOfFiniteType B S hS (cuspSpaceHom hS hk σ).hom :=
    holdsOnEveryEtaleChart_yoneda_map B S hS LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget _
      (inferInstanceAs (LocallyOfFiniteType (cuspHom k)))
  have : Nonempty (Pts (yonedaSpace B S hS T)) :=
    (regularLocus_cuspObject_nonempty_and_ne_univ hk σ).1.to_subtype.map Subtype.val
  have ha := (isEtale_iff_presheaf_of_yoneda B S hS _).1
    (isEtale_of_isIso B S hS (𝟙 (yoneda.obj T)))
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj T) :=
    inferInstanceAs (CompactSpace (Spec (.of (cuspRing k))))
  refine AlgebraicSpace.dimension_eq_and_isEquidimensional hX hf (e := 1) fun z hz ↦ ?_
  obtain ⟨u, hu⟩ := exists_chartPoint_cuspObject hk σ z
  refine WithBot.coe_injective ?_
  rw [localRingDimension_eq_of_chartPoint B S hS (yonedaSpace B S hS T).2 T _ ha u z hu]
  exact (ringKrullDim_stalk_cusp (k := k) u).2
    (AlgebraicSpace.isClosed_singleton_of_chartPoint hX ha hu hz)

end DCAG.Examples
