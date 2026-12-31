/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.BaseChange
import SchemeTheory.Descent.LocalProperties.Regular
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import SchemeTheory.Schemes.SpecToStalk
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Blowup
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Localization
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.PrimeElement
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Dualizing
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Dominated
import Preliminaries.CommutativeAlgebra.RegularLocalRing.Colimit
import Preliminaries.CommutativeAlgebra.RegularLocalRing.RegularParameterFactorization
import SchemeTheory.Descent.SchemeProperty.Regular
import SchemeTheory.Divisors.Blowup.ClosedPoint
import SchemeTheory.Divisors.Blowup.ClosedPointStalk
import SchemeTheory.EtaleCohomology.Curves.GenericFibreStalk
import SchemeTheory.PropertiesOfSchemes.Excellent
import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr

/-!
# The canonical divisor after the blowup of the centre

Let `R` be an excellent regular local ring of dimension $n + 1 \geq 2$ and
$h \colon Y \to \operatorname{Spec} R$ proper and birational.  A prime divisor of `Y` over the
closed point has a centre on the blowup `X` of this point.  Over the local ring `S` of `X` at the
centre the prime divisor appears again on a proper birational scheme, and the coefficient of the
canonical divisor there is smaller by `n` times the valuation of the exceptional divisor.

## Main results

* `AlgebraicGeometry.exists_canonicalDivisor_eq_add_blowup`.

## References

* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10 and Lemma 2.22.

## Tags

canonical divisor, blowup, centre, regular local ring
-/

public section

open CategoryTheory IsLocalRing Order IsDiscreteValuationRing DCAG.Duality DCAG.Blowup
open AlgebraicGeometry.Scheme.Hom

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {Y : Scheme.{u}} [IsNoetherian Y]
  [IsNormal Y] {ω : quasiCoherentDerivedCategory (Spec (CommRingCat.of R))}

/-- Points with isomorphic local rings have the same codimension. -/
private theorem coheight_eq_of_ringEquiv {X Y : Scheme.{u}} {x : X} {y : Y}
    (e : X.presheaf.stalk x ≃+* Y.presheaf.stalk y) : coheight x = coheight y := by
  have h := ringKrullDim_eq_of_ringEquiv e
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h

/-- The first member of a part of a regular system of parameters is a prime element. -/
private theorem prime_of_isPartOfRegularSystemOfParameters {S : Type u} [CommRing S]
    [IsRegularLocalRing S] {n : ℕ} {z : Fin (n + 1) → maximalIdeal S}
    (hz : IsPartOfRegularSystemOfParameters z) : Prime (z 0).1 := by
  have h := mt (Ideal.toCotangent_eq_zero _ _).2 (hz.ne_zero 0)
  exact IsRegularLocalRing.prime_of_isRegularLocalRing_quotient_span_singleton
    (fun h0 ↦ h (h0 ▸ zero_mem _))
      (DCAG.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton (z 0).2 h)

open scoped Classical in
/-- Let `c` be a point of the blowup `X` over the closed point, and `f` an element of
$\mathfrak{m}_R$ which generates $\mathfrak{m}_R \mathcal{O}_{X,c}$.  If `s` has divisor $0$,
then the divisor of the section on $\operatorname{Spec} \mathcal{O}_{X,c}$ is
$n \operatorname{div}(f)$. -/
private theorem divisor_pullback_fromSpecStalk_apply [IsNormal (Spec (CommRingCat.of R))]
    [IsNoetherian (blowUpSpec (maximalIdeal R))] [IsNormal (blowUpSpec (maximalIdeal R))]
    {n : ℕ} (hn : 0 < n) (hd : ringKrullDim R = n + 1)
    (hb : IsBirational (toSpec (maximalIdeal R))) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (hs : s.divisor hω = 0) {c : blowUpSpec (maximalIdeal R)}
    [IsNormal (Spec ((blowUpSpec (maximalIdeal R)).presheaf.stalk c))]
    (hω₁ : IsDualizingComplex ((pullbackQCoh ((blowUpSpec (maximalIdeal R)).fromSpecStalk c)).obj
      ((properShriek (toSpec (maximalIdeal R))).obj ω)).obj) {f : R} (hf : f ∈ maximalIdeal R)
    (hf' : ∀ a ∈ maximalIdeal R, (toSpec (maximalIdeal R)).specToStalk c f ∣
      (toSpec (maximalIdeal R)).specToStalk c a)
    {z : Spec ((blowUpSpec (maximalIdeal R)).presheaf.stalk c)} (hz : coheight z = 1) :
    ((s.properShriek (toSpec (maximalIdeal R)) hb hω).pullback
      ((blowUpSpec (maximalIdeal R)).fromSpecStalk c)).divisor hω₁ z =
        if (toSpec (maximalIdeal R)).specToStalk c f ∈ z.asIdeal then (n : ℤ) else 0 := by
  let p := (blowUpSpec (maximalIdeal R)).fromSpecStalk c
  have := isIso_stalkMap_of_flat_of_isPreimmersion p z
  have hz' : coheight (p z) = 1 :=
    (coheight_eq_of_ringEquiv (asIso (p.stalkMap z)).commRingCatIsoToRingEquiv).trans hz
  have hp : ∀ a : R, a ∈ (toSpec (maximalIdeal R) (p z)).asIdeal ↔
      (toSpec (maximalIdeal R)).specToStalk c a ∈ z.asIdeal := fun a ↦ by
    have h : toSpec (maximalIdeal R) (p z) =
        Spec.map ((toSpec (maximalIdeal R)).specToStalk c) z := by
      rw [specMap_specToStalk]
      exact (Scheme.Hom.comp_apply ..).symm
    rw [h]
    exact Ideal.mem_comap
  rw [RationalSection.divisor_pullback_apply _
    (isDualizingComplex_properShriek (toSpec (maximalIdeal R)) ω hω)]
  refine (canonicalDivisor_toSpec_maximalIdeal_apply hn hd hb hω s hs hz').trans
    (if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl)
  · exact (hp f).1 (h ▸ hf)
  · refine PrimeSpectrum.ext ((maximalIdeal.isMaximal R).eq_of_le (PrimeSpectrum.isPrime _).ne_top
      fun a ha ↦ (hp a).2 (Ideal.mem_of_dvd _ (hf' a ha) h)).symm

/-- The blowup of the spectrum of a Noetherian ring is Noetherian. -/
private theorem isNoetherian_blowUpSpec {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherian (blowUpSpec I) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (toSpec I)
  have := QuasiCompact.compactSpace_of_compactSpace (toSpec I)
  exact { }

/-- An element which divides the images of generators of an ideal divides the image of the
ideal. -/
private theorem dvd_map_of_mem_span {R S ι : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    {x : ι → R} {f : S} (hf : ∀ i, f ∣ ψ (x i)) {a : R} (ha : a ∈ Ideal.span (Set.range x)) :
    f ∣ ψ a := by
  have h : Ideal.span (Set.range x) ≤ (Ideal.span {f}).comap ψ :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i ↦ Ideal.mem_span_singleton.2 (hf i))
  exact Ideal.mem_span_singleton.1 (h ha)

omit [IsRegularLocalRing R] in
/-- The maximal ideal of a local ring of positive dimension is not zero. -/
private lemma maximalIdeal_ne_bot_of_ringKrullDim_eq [IsLocalRing R] {n : ℕ}
    (hd : ringKrullDim R = n + 1) : maximalIdeal R ≠ ⊥ := fun h0 ↦ by
  have h1 := hd.symm.trans (ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.2 h0))
  norm_cast at h1

/-- If a ring homomorphism maps the generators of an ideal to multiples of the image of one of them,
it maps all elements to such multiples. -/
private lemma dvd_map_of_perm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    {x : Fin (n + 1) → R} (σ : Equiv.Perm (Fin (n + 1))) {t : Fin n → S}
    (ht : ∀ i, f (x (σ i.succ)) = f (x (σ 0)) * t i) {a : R} (ha : a ∈ Ideal.span (Set.range x)) :
    f (x (σ 0)) ∣ f a :=
  dvd_map_of_mem_span f (fun i ↦ by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact Fin.cases dvd_rfl (fun i ↦ ⟨t i, ht i⟩) j) ha

omit [IsRegularLocalRing R] in
/-- At a point over the closed point the elements of the maximal ideal are not units. -/
private lemma specToStalk_mem_maximalIdeal [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) {c : X} (hc : f c = closedPoint R) {a : R}
    (ha : a ∈ maximalIdeal R) : f.specToStalk c a ∈ maximalIdeal (X.presheaf.stalk c) :=
  (mem_maximalIdeal _).2 fun h ↦ (isUnit_specToStalk_iff _ c _).1 h (by
    rw [hc]
    exact ha)

/-- **The blowup of the centre.**  Let `R` be an excellent regular local ring of dimension
$n + 1 \geq 2$ with parameters $x_0, \dots, x_n$, $h \colon Y \to \operatorname{Spec} R$ proper and
birational, and `y` a point of codimension one over the closed point, with valuation `v`.  Let `S`
be the local ring of the blowup of the closed point at the centre of `y`.  Then the prime divisor
appears as a point $y_1$ of a proper birational scheme $Y_1$ over $\operatorname{Spec} S$, over the
closed point and with the same local ring.  One of the parameters, $x_{\sigma(0)}$, generates
$\mathfrak{m}_R S$; it is with the quotients $t_i$ of the others by it which lie in
$\mathfrak{m}_S$ a part of a regular system of parameters.  If `s` has divisor $0$, then there is
a section $s_1$ over `S` with divisor $0$, and $K_Y$ has at `y` the coefficient of $K_{Y_1}$ at
$y_1$ plus $n v(x_{\sigma(0)})$.

See [Kol13, 2.10 and Lemma 2.22]. -/
theorem exists_canonicalDivisor_eq_add_blowup [IsNormal (Spec (CommRingCat.of R))]
    (hR : IsExcellent R) {n : ℕ} (hn : 0 < n)
    (hd : ringKrullDim R = n + 1) {x : Fin (n + 1) → R}
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (h : Y ⟶ Spec (CommRingCat.of R)) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hs : s.divisor hω = 0) {y : Y} (hy : coheight y = 1) (hy' : h y = closedPoint R)
    [IsDiscreteValuationRing (Y.presheaf.stalk y)]
    {m : Fin (n + 1) → ℕ}
    (hm : ∀ i, addVal _ (h.specToStalk y (x i)) = m i) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (_ : IsNormal (Spec (CommRingCat.of S))) (Y₁ : Scheme.{u}) (_ : IsNoetherian Y₁)
      (_ : IsNormal Y₁) (h₁ : Y₁ ⟶ Spec (CommRingCat.of S)) (_ : IsProper h₁)
      (hh₁ : IsBirational h₁) (ω₁ : quasiCoherentDerivedCategory (Spec (CommRingCat.of S)))
      (hω₁ : IsDualizingComplex ω₁.obj) (s₁ : RationalSection ω₁.obj) (y₁ : Y₁) (ψ : R →+* S)
      (e : Y.presheaf.stalk y ≃+* Y₁.presheaf.stalk y₁) (σ : Equiv.Perm (Fin (n + 1)))
      (t : Fin n → S), IsExcellent S ∧ s₁.divisor hω₁ = 0 ∧ coheight y₁ = 1 ∧
        h₁ y₁ = closedPoint S ∧
        (∀ a, h₁.specToStalk y₁ (ψ a) = e (h.specToStalk y a)) ∧
        (∀ i, ψ (x (σ i.succ)) = ψ (x (σ 0)) * t i) ∧
        (∀ a ∈ maximalIdeal R, ψ (x (σ 0)) ∣ ψ a) ∧ ψ (x (σ 0)) ∈ maximalIdeal S ∧
        (∀ {k : ℕ} (τ : Fin k → Fin n), Function.Injective τ → ∀ z : Fin (k + 1) → maximalIdeal S,
          (z 0).1 = ψ (x (σ 0)) → (∀ i, (z i.succ).1 = t (τ i)) →
            IsPartOfRegularSystemOfParameters z) ∧
        canonicalDivisor h hh hω s y =
          canonicalDivisor h₁ hh₁ hω₁ s₁ y₁ + n * m (σ 0) := by
  have := IsRegularLocalRing.isDomain R
  have := isNoetherian_blowUpSpec (maximalIdeal R)
  have hX := isRegular_blowUpSpec_maximalIdeal hd
  have : IsNormal (blowUpSpec (maximalIdeal R)) := isNormal_of_isRegular _ hX
  have hE := isExcellentScheme_spec R hR
  have hb := isBirational_toSpec (maximalIdeal_ne_bot_of_ringKrullDim_eq hd)
  obtain ⟨c, _, Y₁, _, _, h₁, _, hh₁, hω₁, y₁, e, hc, hy₁, he, hK⟩ :=
    exists_canonicalDivisor_eq_fromSpecStalk hE hX h (toSpec (maximalIdeal R)) hh hb hω s hy
  obtain ⟨σ, t, ht, hz⟩ := exists_isPartOfRegularSystemOfParameters_stalk hd hx (hc.trans hy')
  have hreg := ((isRegular_iff_regular_stalks _).1 hX).2 c
  have hf : ∀ i, x i ∈ maximalIdeal R := fun i ↦ hx ▸ Ideal.subset_span ⟨i, rfl⟩
  have hdvd : ∀ a ∈ maximalIdeal R, (toSpec (maximalIdeal R)).specToStalk c (x (σ 0)) ∣
      (toSpec (maximalIdeal R)).specToStalk c a := fun a ha ↦ dvd_map_of_perm _ σ ht (hx ▸ ha)
  have hmem := specToStalk_mem_maximalIdeal (toSpec (maximalIdeal R)) (hc.trans hy') (hf (σ 0))
  have hprime := prime_of_isPartOfRegularSystemOfParameters
    (hz (k := 0) Fin.elim0 (fun i ↦ i.elim0) (fun _ ↦ ⟨_, hmem⟩) rfl fun i ↦ i.elim0)
  have := IsRegularLocalRing.isDomain ((blowUpSpec (maximalIdeal R)).presheaf.stalk c)
  have hy₁' : coheight y₁ = 1 := (coheight_eq_of_ringEquiv e).symm.trans hy
  obtain ⟨s₁, hs₁, hK₁⟩ := exists_divisor_eq_zero_and_canonicalDivisor_eq_add hprime n h₁ hh₁ hω₁ _
    fun w hw ↦ divisor_pullback_fromSpecStalk_apply hn hd hb hω s hs hω₁ (hf _) hdvd hw
  have : IsDiscreteValuationRing (Y₁.presheaf.stalk y₁) :=
    isDiscreteValuationRing_stalk_of_coheight_eq_one hy₁'
  refine ⟨_, inferInstance, hreg, ‹_›, Y₁, ‹_›, ‹_›, h₁, ‹_›, hh₁, _, hω₁, s₁, y₁,
    ((toSpec (maximalIdeal R)).specToStalk c).hom, e, σ, t,
    IsExcellentScheme.isExcellent_stalk ?_ c, hs₁, hy₁', hy₁, he, ht, hdvd, hmem, hz, ?_⟩
  · exact (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType
      (toSpec (maximalIdeal R))).2 hE
  · rw [← hK]
    exact hK₁ y₁ hy₁' (m (σ 0)) ((congrArg _ (he _)).trans ((e.addVal_apply _).trans (hm _)))

end AlgebraicGeometry
