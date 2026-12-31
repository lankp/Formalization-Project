/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
import SchemeTheory.Divisors.FlatBaseChange
import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import Preliminaries.CommutativeAlgebra.KummerAlgebra.Defs
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.StrictNormalCrossings.Defs
public import SchemeTheory.PropertiesOfSchemes.Regular
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Preliminaries.CommutativeAlgebra.RegularLocalRing.LocalEquations
import Preliminaries.CommutativeAlgebra.RegularLocalRing.ParameterProduct
import Preliminaries.CommutativeAlgebra.RegularLocalRing.RegularParameterFactorization
import SchemeTheory.Divisors.DenominatorSupport
import SchemeTheory.Divisors.Descent.LocalOnTarget.RegularImmersion
import SchemeTheory.Divisors.Norm.NonvanishingLocus
import SchemeTheory.Divisors.StalkLocallyPrincipal
import SchemeTheory.Divisors.StrictNormalCrossings.Basic
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# Local equations of a strict normal crossings divisor

Let `Y` be a regular integral Noetherian scheme and let `Z` be the support of a strict normal
crossings divisor, the union of the closures of the points of a set `T` of points of codimension
one.

## Main results

* `AlgebraicGeometry.exists_affineOpens_ideal_eq_span_of_stalk_eq_span`: a local equation at a point
  generates the ideal on an affine open neighbourhood.
* `AlgebraicGeometry.exists_germ_eq_unit_mul_prod_pow`: a function whose divisor is supported in `Z`
  is in the local ring at a point a unit times a monomial in the local equations of the components.
* `AlgebraicGeometry.isPartOfRegularParametersAt_of_ideal_eq_span`: they form at every point part of
  a regular system of parameters.
* `AlgebraicGeometry.exists_affineOpens_eq_unit_mul_prod_pow`: a function whose divisor is supported
  in `Z` is locally a unit times a monomial in them.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.37.
-/

public section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}}

/-- The codimension of a point is the height of its prime ideal on an affine open. -/
theorem IsAffineOpen.height_primeIdealOf {U : Y.Opens} (hU : IsAffineOpen U) {x : Y} (hx : x ∈ U) :
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.height = coheight x := by
  let v : U.toScheme := ⟨x, hx⟩
  have h1 : coheight (hU.isoSpec.hom v) = coheight v :=
    coheight_eq_of_isOpenImmersion hU.isoSpec.hom
  have h2 : coheight (U.ι v) = coheight v := coheight_eq_of_isOpenImmersion U.ι
  exact (idealHeight_eq_coheight (CommRingCat.of Γ(Y, U)) _).trans (h1.trans h2.symm)

/-- If the ideal of a closed subset is generated on an affine open by one section, the closed subset
is the zero locus of this section. -/
theorem notMem_basicOpen_iff_of_ideal_eq_span {Z : Closeds Y} {U : Y.affineOpens} {f : Γ(Y, U)}
    (h : (vanishingIdeal Z).ideal U = Ideal.span {f}) {x : Y} (hx : x ∈ U.1) :
    x ∉ Y.basicOpen f ↔ x ∈ Z := by
  have h1 := mem_support_iff_of_mem (I := vanishingIdeal Z) hx
  rw [h, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff, ← SetLike.mem_coe,
    coe_support_vanishingIdeal] at h1
  simpa using h1.symm

variable [IsIntegral Y] [IsNoetherian Y] {T : Set Y} {Z : Closeds Y}

omit [IsIntegral Y] [IsNoetherian Y] in
/-- A generator of an ideal over an affine open restricts to a generator over a smaller one. -/
private theorem ideal_eq_span_map_of_le {I : Y.IdealSheafData} {V W : Y.affineOpens}
    (hVW : V.1 ≤ W.1) {f : Γ(Y, W)} (hf : I.ideal W = Ideal.span {f}) :
    I.ideal V = Ideal.span {Y.presheaf.map (homOfLE hVW).op f} := by
  rw [← map_ideal I hVW, hf, Ideal.map_span, Set.image_singleton]
  rfl

omit [IsNoetherian Y] in
/-- A generator of the stalk at `y` of a sheaf of ideals is the germ of a section which generates
the ideal over an affine open neighbourhood of `y`. -/
theorem exists_affineOpens_ideal_eq_span_of_stalk_eq_span [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) {y : Y} {ξ : Y.presheaf.stalk y}
    (h : IdealSheafData.stalk I y = Ideal.span {ξ}) :
    ∃ (V : Y.affineOpens) (hy : y ∈ V.1) (f : Γ(Y, V)),
      Y.presheaf.germ V.1 y hy f = ξ ∧ I.ideal V = Ideal.span {f} := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have h1 := (IdealSheafData.stalk_eq_map_germ I y ⟨U, hU⟩ hyU).symm.trans h
  obtain ⟨s, hys, g, hgI, hg, hs⟩ :=
    DCAG.Divisors.exists_basicOpen_forall_mul_mem_span I ⟨U, hU⟩ hyU ⟨ξ, h1⟩
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.1 (hg.symm.trans h1)
  obtain ⟨W, hyW, v', hv'⟩ := Y.presheaf.exists_germ_eq v.1
  have hyv : y ∈ Y.basicOpen v' := (Y.mem_basicOpen v' y hyW).2 (hv' ▸ v.isUnit)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ (Y.basicOpen s ⊓ Y.basicOpen v' : Y.Opens) from ⟨hys, hyv⟩) (Opens.isOpen _)
  have hVs : V ≤ Y.basicOpen s := fun x hx ↦ (hVW hx).1
  have hVv : V ≤ Y.basicOpen v' := fun x hx ↦ (hVW hx).2
  have hVU : V ≤ U := hVs.trans (Y.basicOpen_le s)
  have hVW' : V ≤ W := hVv.trans (Y.basicOpen_le v')
  refine ⟨⟨V, hV⟩, hyV, Y.presheaf.map (homOfLE hVU).op g * Y.presheaf.map (homOfLE hVW').op v',
    ?_, ?_⟩
  · rw [map_mul, Y.presheaf.germ_res_apply, Y.presheaf.germ_res_apply, hv', ← hv]
  · rw [Ideal.span_singleton_mul_right_unit (isUnit_presheaf_map_of_le_basicOpen Y v' hVv hVW')]
    refine (ideal_eq_span_map_of_le (V := ⟨V, hV⟩) hVs
      (DCAG.Divisors.ideal_affineBasicOpen_eq_span I ⟨U, hU⟩ hgI hs dvd_rfl)).trans ?_
    exact congrArg (fun s ↦ Ideal.span {s})
      congr($(Y.presheaf.map_comp (homOfLE (Y.basicOpen_le s)).op (homOfLE hVs).op) g).symm

omit [IsIntegral Y] in
/-- Local equations of the components of a strict normal crossings divisor on an affine open form at
every point part of a regular system of parameters. -/
theorem isPartOfRegularParametersAt_of_ideal_eq_span (hY : IsRegular Y)
    (hT : ∀ t ∈ T, coheight t = 1) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (hD : HasStrictNormalCrossingsSupport Z) {U : Y.affineOpens}
    (a : {t : Y // t ∈ T ∧ t ∈ U.1} → Γ(Y, U)) (u : Γ(Y, U)ˣ)
    (ha : ∀ t, (vanishingIdeal (Closeds.closure {t.1})).ideal U = Ideal.span {a t})
    (p : Ideal Γ(Y, U)) [hp : p.IsPrime] :
    IsPartOfRegularParametersAt (Option.elim · (u : Γ(Y, U)) a) p := by
  obtain ⟨x, hx⟩ := exists_primeIdealOf_eq_of_isAffineOpen U.2 ⟨p, hp⟩
  obtain rfl : (U.2.primeIdealOf x).asIdeal = p := congrArg PrimeSpectrum.asIdeal hx
  obtain ⟨x, hxU⟩ := x
  let := Y.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨rs, e, hrs, he⟩ := (hasStrictNormalCrossingsSupport_iff hY hT hZ).1 hD x
  have h1 (o : {o // Option.elim o (u : Γ(Y, U)) a ∈ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal}) :
      ∃ t : {t : Y // t ∈ T ∧ t ∈ U.1}, o.1 = some t ∧ t.1 ⤳ x := by
    obtain ⟨_ | t, ho⟩ := o
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ ho u.isUnit) (U.2.primeIdealOf _).isPrime.ne_top
    · refine ⟨t, rfl, specializes_iff_mem_closure.2 ?_⟩
      exact (notMem_basicOpen_iff_of_ideal_eq_span (ha t) hxU).1
        ((U.2.mem_basicOpen_iff_notMem_primeIdealOf _ ⟨x, hxU⟩).not_left.2 ho)
  choose t ht1 ht2 using h1
  refine isPartOfRegularParametersAt_of_embedding (C := Y.presheaf.stalk x) _ _ hrs
    ⟨fun o ↦ e ⟨⟨(t o).1, (t o).2.1⟩, ht2 o⟩, fun o o' h ↦ ?_⟩ fun o ↦ ?_
  · have h2 := congrArg (fun s ↦ s.1.1) (e.injective h)
    have h3 : t o = t o' := Subtype.ext h2
    exact Subtype.ext ((ht1 o).trans ((congrArg some h3).trans (ht1 o').symm))
  · refine (he _).symm.trans ?_
    refine (IdealSheafData.stalk_eq_map_germ _ x U hxU).trans ?_
    refine (congrArg (Ideal.map _) (ha (t o))).trans ?_
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun s ↦ Ideal.span {algebraMap Γ(Y, U) (Y.presheaf.stalk x) s})
      (by rw [ht1 o]; rfl)

omit [IsNoetherian Y] in
/-- **The point of a prime element.**  A prime element `q` of $\mathcal{O}_{Y,y}$ is the local
equation of the closure of a point of codimension one which specializes to `y`; a section vanishes
at this point if and only if `q` divides its germ. -/
private theorem exists_specializes_of_prime [IsLocallyNoetherian Y] {U : Y.Opens}
    (hU : IsAffineOpen U) {y : Y} (hy : y ∈ U) {q : Y.presheaf.stalk y} (hq : Prime q) :
    ∃ x ∈ U, x ⤳ y ∧ coheight x = 1 ∧
      ∀ f : Γ(Y, U), x ∉ Y.basicOpen f ↔ q ∣ Y.presheaf.germ U y hy f := by
  let := Y.presheaf.algebra_section_stalk ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨y, hy⟩
  let p := (hU.primeIdealOf ⟨y, hy⟩).asIdeal
  have hq' : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have hq1 : (Ideal.span {q}).height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hq.ne_zero) hq.not_isUnit
  obtain ⟨⟨x, hxU⟩, hx⟩ := exists_primeIdealOf_eq_of_isAffineOpen hU
    ⟨(Ideal.span {q}).comap (algebraMap Γ(Y, U) (Y.presheaf.stalk y)), inferInstance⟩
  have hx' : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal = (Ideal.span {q}).comap (algebraMap _ _) :=
    congrArg PrimeSpectrum.asIdeal hx
  refine ⟨x, hxU, ?_, ?_, fun f ↦ ?_⟩
  · have := ((PrimeSpectrum.le_iff_specializes _ _).1 (show hU.primeIdealOf ⟨x, hxU⟩ ≤
      hU.primeIdealOf ⟨y, hy⟩ from hx'.trans_le ((IsLocalization.AtPrime.orderIsoOfPrime
        (Y.presheaf.stalk y) p) ⟨_, hq'⟩).2.2)).map hU.fromSpec.continuous
    rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at this
  · rw [← hU.height_primeIdealOf hxU, hx']
    exact (IsLocalization.height_under p.primeCompl _).trans hq1
  · rw [(hU.mem_basicOpen_iff_notMem_primeIdealOf f ⟨x, hxU⟩).not_left, hx']
    exact Ideal.mem_comap.trans Ideal.mem_span_singleton

/-- **The factorization in the local ring.**  Let the prime elements $\xi_t$ of
$\mathcal{O}_{Y,y}$ be local equations of the components of `Z` through `y`.  If the points of
codimension one at which `z` vanishes lie in `Z`, then `z` is in $\mathcal{O}_{Y,y}$ a unit times a
monomial in the $\xi_t$.  By `IsRegularLocalRing.uniqueFactorizationMonoid`
([Stacks, Tag 0AG0]). -/
theorem exists_germ_eq_unit_mul_prod_pow (hY : IsRegular Y)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) {y : Y} [Fintype {t : T // t.1 ⤳ y}]
    {ξ : {t : T // t.1 ⤳ y} → Y.presheaf.stalk y} (hξ : ∀ t, Prime (ξ t))
    (hξI : ∀ t, IdealSheafData.stalk (vanishingIdeal (Closeds.closure {t.1.1})) y =
      Ideal.span {ξ t}) {z : Γ(Y, ⊤)} (hz : z ≠ 0)
    (hzZ : ∀ x, coheight x = 1 → x ∉ Y.basicOpen z → x ∈ Z) :
    ∃ (u : (Y.presheaf.stalk y)ˣ) (m : {t : T // t.1 ⤳ y} → ℕ),
      Y.presheaf.germ ⊤ y trivial z = u * ∏ t, ξ t ^ m t := by
  have := ((isRegular_tfae Y).out 1 2 rfl rfl).1 hY |>.2 y
  have := IsRegularLocalRing.uniqueFactorizationMonoid (Y.presheaf.stalk y)
  refine UniqueFactorizationMonoid.exists_eq_unit_mul_prod_pow hξ
    ((map_ne_zero_iff _ (germ_injective_of_isIntegral Y (U := ⊤) y trivial)).2 hz) fun q hq hqz ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  obtain ⟨x, hxU, hxy, hx, hxq⟩ := exists_specializes_of_prime hU hyU hq
  have hxZ : x ∈ (Z : Set Y) := hzZ x hx fun h ↦
    (hxq (Y.presheaf.map (homOfLE le_top).op z)).2
      (hqz.trans (dvd_of_eq (Y.presheaf.germ_res_apply (homOfLE le_top) y hyU z).symm))
      (by rw [Scheme.basicOpen_res]; exact ⟨hxU, h⟩)
  rw [hZ] at hxZ
  obtain ⟨t, ht, htx⟩ := Set.mem_iUnion₂.1 hxZ
  refine ⟨⟨⟨t, ht⟩, (specializes_iff_mem_closure.2 htx).trans hxy⟩, Ideal.mem_span_singleton.1 ?_⟩
  have h1 := (mem_support_iff_of_mem (I := vanishingIdeal (Closeds.closure {t})) (U := ⟨U, hU⟩)
    hxU).1 (by rw [← SetLike.mem_coe, coe_support_vanishingIdeal]; exact htx)
  exact Ideal.map_le_iff_le_comap.2 (fun f hf ↦ Ideal.mem_comap.2 (Ideal.mem_span_singleton.2
    ((hxq f).1 ((Scheme.mem_zeroLocus_iff _ _ _).1 h1 f hf)))) <|
      (IdealSheafData.stalk_eq_map_germ _ y ⟨U, hU⟩ hyU).symm.trans (hξI ⟨⟨t, ht⟩, _⟩) ▸
        Ideal.mem_span_singleton_self _

/-- Near every point a function whose divisor is supported in a strict normal crossings divisor is
the product of a unit and a monomial in local equations of the components. -/
theorem exists_affineOpens_eq_unit_mul_prod_pow (hY : IsRegular Y) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) (hD : HasStrictNormalCrossingsSupport Z)
    {z : Γ(Y, ⊤)} (hz : z ≠ 0) (hzZ : ∀ x, coheight x = 1 → x ∉ Y.basicOpen z → x ∈ Z) (y : Y) :
    ∃ U : Y.affineOpens, y ∈ U.1 ∧ ∃ (_ : Fintype {t : Y // t ∈ T ∧ t ∈ U.1})
      (a : {t : Y // t ∈ T ∧ t ∈ U.1} → Γ(Y, U)) (u : Γ(Y, U)ˣ)
      (m : {t : Y // t ∈ T ∧ t ∈ U.1} → ℕ),
      (∀ t, (vanishingIdeal (Closeds.closure {t.1})).ideal U = Ideal.span {a t}) ∧
        Y.presheaf.map (homOfLE le_top).op z = (u : Γ(Y, U)) * ∏ t, a t ^ m t := by
  have := (finite_of_coe_eq_biUnion_closure hT hZ).to_subtype
  have := Fintype.ofFinite {t : T // t.1 ⤳ y}
  obtain ⟨rs, e, hrs, he⟩ := (hasStrictNormalCrossingsSupport_iff hY hT hZ).1 hD y
  have := ((isRegular_tfae Y).out 1 2 rfl rfl).1 hY |>.2 y
  obtain ⟨u, m, hm⟩ :=
    exists_germ_eq_unit_mul_prod_pow hY hZ (fun t ↦ hrs.prime_get (e t)) he hz hzZ
  choose V hyV f hfξ hf using fun t ↦ exists_affineOpens_ideal_eq_span_of_stalk_eq_span _ (he t)
  obtain ⟨W, hyW, u', hu'⟩ := Y.presheaf.exists_germ_eq u.1
  let O : Set Y := ((⋂ t, (V t).1) ∩ Y.basicOpen u') ∩
    ⋂ t : {t : T // ¬t.1 ⤳ y}, (closure {t.1.1})ᶜ
  have hO : IsOpen O :=
    ((isOpen_iInter_of_finite fun t ↦ (V t).1.isOpen).inter (Y.basicOpen u').isOpen).inter
      (isOpen_iInter_of_finite fun t ↦ isClosed_closure.isOpen_compl)
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, hUO⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ O from ⟨⟨Set.mem_iInter.2 hyV, (Y.mem_basicOpen u' y hyW).2 (hu' ▸ u.isUnit)⟩,
      Set.mem_iInter.2 fun t h ↦ t.2 (specializes_iff_mem_closure.2 h)⟩) hO
  have hUV (t) : U ≤ (V t).1 := fun x hx ↦ Set.mem_iInter.1 (hUO hx).1.1 t
  have hUu : U ≤ Y.basicOpen u' := fun x hx ↦ (hUO hx).1.2
  let g : {t : Y // t ∈ T ∧ t ∈ U} ≃ {t : T // t.1 ⤳ y} :=
    { toFun t := ⟨⟨t.1, t.2.1⟩, by_contra fun h ↦
        Set.mem_iInter.1 (hUO t.2.2).2 ⟨_, h⟩ (subset_closure rfl)⟩
      invFun t := ⟨t.1.1, t.1.2, t.2.mem_open U.isOpen hyU⟩ }
  have hgf : Fintype {t : Y // t ∈ T ∧ t ∈ U} := .ofEquiv _ g.symm
  have hu := isUnit_presheaf_map_of_le_basicOpen Y u' hUu (hUu.trans (Y.basicOpen_le u'))
  refine ⟨⟨U, hU⟩, hyU, hgf, fun t ↦ Y.presheaf.map (homOfLE (hUV (g t))).op (f (g t)), hu.unit,
    fun t ↦ m (g t), fun t ↦ ideal_eq_span_map_of_le (V := ⟨U, hU⟩) (hUV (g t)) (hf (g t)),
    germ_injective_of_isIntegral Y y hyU ?_⟩
  simp only [IsUnit.unit_spec, map_mul, map_prod, map_pow, Y.presheaf.germ_res_apply, hfξ, hu']
  exact hm.trans (congrArg _ (g.prod_comp fun t ↦ rs.get (e t) ^ m t).symm)

end AlgebraicGeometry
