/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.LocalRing
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic

/-!
# Regular presentations of global complete intersections over a field

Let `S ≅ k[x₁, …, xₙ]/(f₁, …, f_c)` be a global complete intersection over a field `k`, with
`dim S = n - c`, and `q` a prime of `S`.  The sequence `f₁, …, f_c` need not be regular in the
polynomial ring, but it is regular in a principal localization `k[x₁, …, xₙ]_g` with `g ∉ q`
([Lan26l, §2.4]).

## Main results

* `IsGlobalCompleteIntersection.height_comap_eq_height_add`: the prime `q'` of the polynomial
  ring under `q` has height `height q + c`.
* `IsGlobalCompleteIntersection.exists_away_regularPresentation`: there are `g ∉ q`, a regular
  `k`-algebra `B` of finite type, a surjection of `k`-algebras `B → S_g` and a regular sequence
  of `B` generating its kernel.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.4.
* [Stacks Project, Tags 00S9, 00SC, 061L](https://stacks.math.columbia.edu)
-/

public section

universe u

open RingTheory.Sequence

/-- A sequence is regular on the localized module `M⁻¹R` if and only if it is regular on the
localized ring `M⁻¹R`. -/
theorem RingTheory.Sequence.isRegular_localizedModule_iff {R : Type*} [CommRing R]
    (M : Submonoid R) (rs : List (Localization M)) :
    IsRegular (LocalizedModule M R) rs ↔ IsRegular (Localization M) rs :=
  LinearEquiv.isRegular_congr ((IsLocalizedModule.iso M
    (Algebra.linearMap R (Localization M))).extendScalarsOfIsLocalization M (Localization M)) rs

namespace IsGlobalCompleteIntersection

variable {k : Type*} [Field k] {S : Type*} [CommRing S] [Algebra k S]

private theorem topologicalKrullDimAt_eq_natCast_sub [Algebra.FiniteType k S] {n c : ℕ}
    (f : Fin c → MvPolynomial (Fin n) k)
    (e : S ≃ₐ[k] MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f))
    (hdim : ringKrullDim S = ((n - c : ℕ) : WithBot ℕ∞)) (x : PrimeSpectrum S) :
    topologicalKrullDimAt (PrimeSpectrum S) x = ((n - c : ℕ) : WithBot ℕ∞) := by
  have hne (g : S) (hg : g ∉ x.asIdeal) : ¬ Subsingleton (Localization.Away g) := fun h ↦ by
    obtain ⟨m, hm⟩ : (0 : S) ∈ Submonoid.powers g :=
      (IsLocalization.subsingleton_iff (S := Localization.Away g)).1 h
    have hm' : g ^ m ∈ x.asIdeal := by
      rw [show g ^ m = 0 from hm]
      exact x.asIdeal.zero_mem
    exact hg (x.isPrime.mem_of_pow_mem m hm')
  refine le_antisymm ?_ (le_iInf fun ⟨U, hx, hU⟩ ↦ ?_)
  · exact (PrimeSpectrum.topologicalKrullDimAt_le_ringKrullDim_of_notMem x (g := 1)
      x.isPrime.one_notMem (Localization.Away (1 : S))).trans
        (ringKrullDim_localizationAway_quotient_span_range k S 1 n c f e hdim
          (hne 1 x.isPrime.one_notMem)).le
  · obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hU
    exact (le_ringKrullDim_localizationAway_quotient_span_range k S g n c f e (hne g hxg)).trans
      ((PrimeSpectrum.ringKrullDim_le_topologicalKrullDim_basicOpen g
        (Localization.Away g)).trans (topologicalKrullDim_le_of_subset hgU))

/-- Let `S ≅ k[x₁, …, xₙ]/(f₁, …, f_c)` be a presentation of an algebra over a field with
`dim S = n - c`.  For a prime `q` of `S` with inverse image `q'` in the polynomial ring,
`height q' = height q + c`: every localization of `S` away from an element has dimension `n - c`
(AxiomMath's `le_ringKrullDim_localizationAway_quotient_span_range`), so the dimension of `Spec S`
at `q` is `n - c`, and the
codimension formula `PrimeSpectrum.topologicalKrullDimAt_add_height_comap_eq_natCard_add_height`
applies. -/
theorem height_comap_eq_height_add {n c : ℕ} (f : Fin c → MvPolynomial (Fin n) k)
    (e : S ≃ₐ[k] MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) (hc : c ≤ n)
    (hdim : ringKrullDim S = ((n - c : ℕ) : WithBot ℕ∞)) (q : Ideal S) [q.IsPrime] :
    (q.comap (e.symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ k (Ideal.span (Set.range f)))).toRingHom).height = q.height + c := by
  set π : MvPolynomial (Fin n) k →ₐ[k] S := e.symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ k (Ideal.span (Set.range f)))
  have hπ : Function.Surjective π := e.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FiniteType k S := Algebra.FiniteType.of_surjective π hπ
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  let x : PrimeSpectrum S := ⟨q, inferInstance⟩
  have hloc := topologicalKrullDimAt_eq_natCast_sub f e hdim x
  have key := PrimeSpectrum.topologicalKrullDimAt_add_height_comap_eq_natCard_add_height k π hπ x
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1
    (Ideal.height_ne_top_of_isPrime (I := (PrimeSpectrum.comap π.toRingHom x).asIdeal))
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := q))
  obtain ⟨d, hd⟩ : ∃ d, d = n - c := ⟨_, rfl⟩
  rw [hloc, ← ha, show x.asIdeal.height = q.height from rfl, ← hb, Nat.card_fin, ← hd] at key
  have hab : d + a = n + b := by exact_mod_cast key
  change (PrimeSpectrum.comap π.toRingHom x).asIdeal.height = _
  rw [← ha, ← hb]
  exact_mod_cast (by lia : a = b + c)

private theorem exists_generators_ker_eq_ofList {n c : ℕ} (f : Fin c → MvPolynomial (Fin n) k)
    (e : S ≃ₐ[k] MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) (hc : c ≤ n)
    (hdim : ringKrullDim S = ((n - c : ℕ) : WithBot ℕ∞)) (q : Ideal S) [q.IsPrime] :
    ∃ P : Algebra.Generators k S (Fin n), Ideal.ofList (List.ofFn f) = P.ker ∧
      (q.comap (algebraMap P.Ring S)).height = q.height + c := by
  let π : MvPolynomial (Fin n) k →ₐ[k] S := e.symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ k (Ideal.span (Set.range f)))
  have hπ : Function.Surjective π := e.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective k _)
  let P : Algebra.Generators k S (Fin n) := Algebra.Generators.ofAlgHom π hπ
  have hP : algebraMap P.Ring S = π.toRingHom := by
    have hP' : IsScalarTower.toAlgHom k P.Ring S = π := MvPolynomial.algHom_ext fun i ↦
      (P.algebraMap_apply (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ i)
    exact congrArg AlgHom.toRingHom hP'
  refine ⟨P, ?_, by
    rw [hP]
    exact height_comap_eq_height_add f e hc hdim q⟩
  have h1 : P.ker = RingHom.ker π.toRingHom :=
    congrArg RingHom.ker hP
  rw [h1, Ideal.ofList_ofFn]
  ext p
  simp [π, Ideal.Quotient.eq_zero_iff_mem]

/-- A surjection `A → S` of `k`-algebras induces a surjection of the localizations away from `g`,
whose kernel is generated by the kernel of `A → S`. -/
private theorem exists_algHom_away (k : Type*) [CommRing k] {A S : Type*} [CommRing A]
    [Algebra k A] [CommRing S] [Algebra k S] [Algebra A S] [IsScalarTower k A S]
    (h : Function.Surjective (algebraMap A S)) (g : A) :
    ∃ φ : Localization.Away g →ₐ[k] Localization.Away (algebraMap A S g),
      Function.Surjective φ ∧ RingHom.ker φ =
        (RingHom.ker (algebraMap A S)).map (algebraMap A (Localization.Away g)) := by
  have : IsLocalization (Submonoid.map (algebraMap A S) (Submonoid.powers g))
      (Localization.Away (algebraMap A S g)) := by
    rw [Submonoid.map_powers]
    infer_instance
  exact ⟨Localization.awayMapₐ (IsScalarTower.toAlgHom k A S) g,
    IsLocalization.map_surjective_of_surjective (Submonoid.powers g) (Localization.Away g)
      (Localization.Away (algebraMap A S g)) h,
    IsLocalization.ker_map (Localization.Away (algebraMap A S g)) (algebraMap A S) rfl⟩

/-- **[Lan26l, §2.4]**.  Let `S` be a global complete intersection over a field `k` and `q` a
prime of `S`.  Then there are `g ∉ q`, a regular `k`-algebra `B` of finite type, a surjection of
`k`-algebras `B → S_g`, and a regular sequence of `B` generating its kernel.

Source statement: "fix a presentation $R\cong k[x_1,\ldots,x_n]/(f_1,\ldots,f_c)$ with
$\dim R=n-c$. […] If $\mathfrak{q}\subseteq k[x_1,\ldots,x_n]$ is the prime corresponding to $x$,
then $f_1,\ldots,f_c$ is a regular sequence in $k[x_1,\ldots,x_n]_\mathfrak{q}$ [Tag 00SC]. By
[Tag 061L], there exists $g\not\in\mathfrak{q}$ such that $f_1,\ldots,f_c$ is a regular sequence
in $B:=k[x_1,\ldots,x_n]_g$."  The two tags are AxiomMath's
`Algebra.Generators.spanFinrank_ker_map_le_iff_exists_isRegular` and
`regular_sequence_localize_away_of_atPrime`. -/
theorem exists_away_regularPresentation {k : Type u} [Field k] {S : Type u} [CommRing S]
    [Algebra k S] (hS : IsGlobalCompleteIntersection k S) (q : Ideal S) [q.IsPrime] :
    ∃ g ∉ q, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (_ : IsRegularRing B) (φ : B →ₐ[k] Localization.Away g) (fs : List B),
      Function.Surjective φ ∧ IsRegular B fs ∧ Ideal.ofList fs = RingHom.ker φ := by
  rcases hS with hsub | ⟨n, c, f, e, hc, hdim⟩
  · exact (‹q.IsPrime›.one_notMem (by rw [Subsingleton.elim (1 : S) 0]; exact q.zero_mem)).elim
  obtain ⟨P, hxs, hQ⟩ := exists_generators_ker_eq_ofList f e hc hdim q
  let Q : Ideal P.Ring := q.comap (algebraMap P.Ring S)
  have hregQ : IsRegular (Localization.AtPrime Q)
      ((List.ofFn f).map (algebraMap P.Ring (Localization.AtPrime Q))) :=
    (Algebra.Generators.spanFinrank_ker_map_le_iff_exists_isRegular k S P q c hQ
      (Localization.AtPrime Q)).2 _ (by simp) (by
        rw [← Ideal.map_ofList, hxs]
        exact sup_eq_left.2 Ideal.mul_le_right)
  obtain ⟨g, hg, hregg⟩ := regular_sequence_localize_away_of_atPrime (M := P.Ring) Q
    (List.ofFn f) ((isRegular_localizedModule_iff _ _).2 hregQ)
  have hreg := (isRegular_localizedModule_iff _ _).1 hregg
  let B := Localization.Away g
  have : Algebra.FinitePresentation P.Ring B := IsLocalization.Away.finitePresentation g
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := P.Ring) inferInstance
    inferInstance
  have : IsRegularRing B := isRegularRing_of_isLocalization (Submonoid.powers g)
  obtain ⟨φ, hφ, hker⟩ := exists_algHom_away k P.algebraMap_surjective g
  exact ⟨_, hg, B, inferInstance, inferInstance, inferInstance, inferInstance, φ,
    (List.ofFn f).map (algebraMap P.Ring B), hφ, hreg,
    ((Ideal.map_ofList _ _).symm.trans (congrArg _ hxs)).trans hker.symm⟩

end IsGlobalCompleteIntersection
