/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/UniqueFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

import Preliminaries.Topology.Sober.Defs
import Preliminaries.Topology.Dimension.SpecializingSurjection
import Preliminaries.DerivedCategories.Resolution.Syzygies
import Preliminaries.CommutativeAlgebra.RegularRing.Defs
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
import Preliminaries.CommutativeAlgebra.RegularLocalRing.GlobalDimension
import Preliminaries.CommutativeAlgebra.RegularLocalRing.MaximalCohenMacaulay
import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
import Preliminaries.MoreOnAlgebra.Projective.Invertible
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# A regular local ring is a unique factorization domain

Let `R` be a regular local ring.  A projective localization of a finite `R`-module is stably free,
because the module has finite projective dimension.  Hence an invertible module over `R_f` is free,
that is, the Picard group of `R_f` is trivial.  Unique factorization follows by induction on the
dimension, with Nagata's criterion for a prime element of the maximal ideal.

## Main results

* `IsRegularLocalRing.pic_subsingleton_localization_away`: the Picard group of a localization of a
  regular local ring at an element is trivial.
* `IsRegularLocalRing.uniqueFactorizationMonoid`: a regular local ring is a unique factorization
  domain.

## References

* [Stacks Project, Tag 0AFZ](https://stacks.math.columbia.edu/tag/0AFZ)
* [Stacks Project, Tag 0AG0](https://stacks.math.columbia.edu/tag/0AG0)
-/

universe u

open CategoryTheory

namespace IsRegularLocalRing

/-! ### The Picard group of a localization at an element -/

/-- If `0 → K → F → M → 0` is exact, `F` is finite free, `M` is projective and `K` is stably free,
then `M` is stably free. -/
private lemma isStablyFree_of_exact {A K F M : Type*} [CommRing A] [AddCommGroup K] [Module A K]
    [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M]
    [Module.Finite A F] [Module.Free A F] [Module.Projective A M] {i : K →ₗ[A] F} {p : F →ₗ[A] M}
    (hi : Function.Injective i) (hip : Function.Exact i p) (hp : Function.Surjective p)
    (hK : Module.Projective A K → Module.Finite A K → Module.IsStablyFree A K) :
    Module.IsStablyFree A M := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property p .id hp
  let e := (hip.splitSurjectiveEquiv hi ⟨l, hl⟩).1
  have : Module.Projective A (K × M) := .of_equiv e
  have : Module.Finite A (K × M) := .equiv e
  have hK := hK (.of_split (LinearMap.inl A K M) (LinearMap.fst A K M) rfl)
    (.of_surjective (LinearMap.fst A K M) LinearMap.fst_surjective)
  obtain ⟨P, _, _, _, _, _⟩ := hK.exist_free_prod
  have : Module.Finite A K := .of_surjective (LinearMap.fst A K M) LinearMap.fst_surjective
  have : Module.Free A (M × K × P) := .of_equiv
    ((e.prodCongr (.refl A P)).trans (((LinearEquiv.prodComm A K M).prodCongr (.refl A P)).trans
      (LinearEquiv.prodAssoc A M K P)))
  exact .of_free_prod A M (K × P)

/-- A projective localization of a finite module of finite projective dimension over a Noetherian
local ring is stably free. -/
private lemma isStablyFree_localizedModule {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (S : Submonoid R) (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : HasProjectiveDimensionLE (ModuleCat.of R M) n)
    [Module.Projective (Localization S) (LocalizedModule S M)] :
    Module.IsStablyFree (Localization S) (LocalizedModule S M) := by
  induction n generalizing M with
  | zero =>
    have : Projective (ModuleCat.of R M) := projective_iff_hasProjectiveDimensionLT_one.mpr hM
    have : Module.Projective R M := (IsProjective.iff_projective M).mpr this
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    have : Module.Free (Localization S) (LocalizedModule S M) :=
      Module.free_of_isLocalizedModule S (LocalizedModule.mkLinearMap S M)
    infer_instance
  | succ n ih =>
    obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' R M
    have hS := LinearMap.shortExact_shortComplexKer hp
    have hK : HasProjectiveDimensionLE (ModuleCat.of R p.ker) n :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) inferInstance hM
    have : Module.Free (Localization S) (LocalizedModule S (Fin k → R)) :=
      Module.free_of_isLocalizedModule S (LocalizedModule.mkLinearMap S _)
    exact isStablyFree_of_exact (i := LocalizedModule.map S p.ker.subtype)
      (p := LocalizedModule.map S p)
      (LocalizedModule.map_injective S p.ker.subtype p.ker.injective_subtype)
      (LocalizedModule.map_exact S _ _ (LinearMap.exact_subtype_ker_map p))
      (LocalizedModule.map_surjective S p hp) fun _ _ ↦ ih p.ker hK

/-- The Picard group of the localization of a regular local ring at an element is trivial. -/
@[stacks 0AFZ]
public theorem pic_subsingleton_localization_away
    (R : Type u) [CommRing R] [IsRegularLocalRing R] (f : R) :
    Subsingleton (CommRing.Pic (Localization.Away f)) := by
  rw [CommRing.Pic.subsingleton_iff]
  intro L _ _ _
  let : Module R L := Module.compHom L (algebraMap R (Localization.Away f))
  have : IsScalarTower R (Localization.Away f) L := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨M, _, _, g, _, hg, -⟩ := Module.exists_finite_isBaseChange_of_surjective_algebraMap
    (.powers f) (Localization.Away f) L (R' := Localization.Away f) Function.surjective_id
  have := (isLocalizedModule_iff_isBaseChange (.powers f) (Localization.Away f) g).mpr hg
  let e : LocalizedModule (.powers f) M ≃ₗ[Localization.Away f] L :=
    IsLocalizedModule.mapEquiv (.powers f) (LocalizedModule.mkLinearMap (.powers f) M) g
      (Localization.Away f) (.refl R M)
  have : Module.Projective (Localization.Away f) (LocalizedModule (.powers f) M) := .of_equiv e.symm
  have hdim : ringKrullDim R ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).ge
  have := isStablyFree_localizedModule (.powers f) _ M
    ((exists_leftResolution_free_finite_and_hasProjectiveDimensionLE hdim).2 _)
  have : Module.IsStablyFree (Localization.Away f) L := .equiv e
  exact Module.free_of_isStablyFree_of_invertible _ L

/-! ### Unique factorization -/

/-- A nonzero principal ideal of a domain is free. -/
private lemma free_of_isPrincipal {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R)
    (hI : I.IsPrincipal) (hne : I ≠ ⊥) : Module.Free R I := by
  obtain ⟨g, rfl⟩ := hI
  have hg : g ≠ 0 := by rintro rfl; simp at hne
  exact .of_equiv (LinearEquiv.toSpanNonzeroSingleton R R g hg)

/-- A nonzero ideal of a Noetherian domain is invertible if it is principal at every maximal
ideal. -/
private lemma invertible_of_isPrincipal_map {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (I : Ideal R) (hne : I ≠ ⊥) (h : ∀ (P : Ideal R) [P.IsMaximal],
      (I.map (algebraMap R (Localization.AtPrime P))).IsPrincipal) : Module.Invertible R I := by
  have : Module.FinitePresentation R I := Module.finitePresentation_of_finite R I
  have : Module.Projective R I := Module.projective_of_localization_maximal fun P _ ↦ by
    have hJ : I.map (algebraMap R (Localization.AtPrime P)) ≠ ⊥ := by
      rwa [ne_eq, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R _)]
    have := free_of_isPrincipal _ (h P) hJ
    have : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl I) := .of_equiv
      (LinearEquiv.ofEq _ _ (Ideal.localized'_eq_map _ P.primeCompl I).symm ≪≫ₗ
        I.localizedEquiv P.primeCompl)
    infer_instance
  have : Nontrivial I := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hI : Module.finrank R I = 1 :=
    le_antisymm ((Submodule.finrank_le I).trans_eq (Module.finrank_self R)) Module.finrank_pos
  refine Module.invertible_of_finite_projective_rankAtStalk_one (funext fun q ↦ ?_)
  rw [Module.rankAtStalk, IsLocalization.finrank_eq _ q.asIdeal.primeCompl
      q.asIdeal.primeCompl_le_nonZeroDivisors (R := R),
    IsLocalizedModule.finrank_eq q.asIdeal.primeCompl (LocalizedModule.mkLinearMap _ I)
      q.asIdeal.primeCompl_le_nonZeroDivisors, hI]
  rfl

/-- A Noetherian domain with trivial Picard group is a unique factorization domain if its
localizations at maximal ideals are. -/
private lemma uniqueFactorizationMonoid_of_localization_maximal {R : Type u} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [Subsingleton (CommRing.Pic R)]
    (h : ∀ (P : Ideal R) [P.IsMaximal], UniqueFactorizationMonoid (Localization.AtPrime P)) :
    UniqueFactorizationMonoid R := by
  refine UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one fun p _ hp ↦ ?_
  have : Module.Invertible R p := by
    refine invertible_of_isPrincipal_map p (p.ne_bot_of_height_eq_one hp) fun P _ ↦ ?_
    by_cases hpP : p ≤ P
    · have := Ideal.isPrime_map_of_isLocalizationAtPrime (S := Localization.AtPrime P) P hpP
      have hd : Disjoint (P.primeCompl : Set R) p := by
        simpa [Ideal.primeCompl, ← le_compl_iff_disjoint_left] using hpP
      have := h P
      exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one
        ((IsLocalization.height_map_of_disjoint P.primeCompl p hd).trans hp)
    · rw [IsLocalization.AtPrime.map_eq_top_of_not_le (S := Localization.AtPrime P) hpP]
      infer_instance
  exact (Submodule.rank_le_one_iff_isPrincipal p).mp
    ((p.subtype.rank_le_of_injective p.injective_subtype).trans_eq (Module.rank_self R))

/-- The maximal ideal of a regular local ring of positive dimension contains a prime element. -/
private lemma exists_prime_mem_maximalIdeal (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R ≠ 0) : ∃ x ∈ IsLocalRing.maximalIdeal R, Prime x := by
  obtain ⟨x, hx, hx2⟩ := Set.exists_of_ssubset
    (IsLocalRing.maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hdim)
  have := (quotient_isRegularLocalRing R x hx hx2).1
  have := isDomain (R ⧸ Ideal.span {x})
  have hx0 : x ≠ 0 := by rintro rfl; exact hx2 (Ideal.zero_mem _)
  exact ⟨x, hx, (Ideal.span_singleton_prime hx0).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp this)⟩

/-- For a maximal ideal `P` of `R_x`, with `x` in the maximal ideal of `R`, the localization of
`R_x` at `P` is one of `R` at a prime ideal of smaller height. -/
private lemma exists_isLocalization_atPrime {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R)
    (P : Ideal (Localization.Away x)) [hP : P.IsMaximal] :
    ∃ (q : Ideal R) (_ : q.IsPrime), q.height < ringKrullDim R ∧
      IsLocalization.AtPrime (Localization.AtPrime P) q := by
  let q := P.comap (algebraMap R (Localization.Away x))
  refine ⟨q, inferInstance, ?_,
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (.powers x) _ P⟩
  have hxq : x ∉ q := fun h ↦ hP.ne_top
    (P.eq_top_of_isUnit_mem h (IsLocalization.Away.algebraMap_isUnit x))
  have hq : q < IsLocalRing.maximalIdeal R :=
    (IsLocalRing.le_maximalIdeal_of_isPrime q).lt_of_ne fun h ↦ hxq (h ▸ hx)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast Ideal.height_strict_mono_of_isPrime_of_isPrime hq

private lemma uniqueFactorizationMonoid_of_ringKrullDim_le (n : ℕ) (R : Type u) [CommRing R]
    [IsRegularLocalRing R] (hn : ringKrullDim R ≤ n) : UniqueFactorizationMonoid R := by
  have := isDomain R
  induction n generalizing R with
  | zero =>
    have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hn
    let := (Ring.KrullDimLE.isField_of_isDomain (R := R)).toField
    infer_instance
  | succ n ih =>
    by_cases hdim : ringKrullDim R = 0
    · exact ih R (hdim.trans_le (by exact_mod_cast n.zero_le)) this
    obtain ⟨x, hx, hxp⟩ := exists_prime_mem_maximalIdeal R hdim
    have : IsRegularRing R := ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).mp ‹_›
    have := IsLocalization.Away.isDomain (Localization.Away x) hxp.ne_zero
    have := pic_subsingleton_localization_away R x
    refine (UniqueFactorizationMonoid.iff_localizationAway_of_prime hxp).mpr
      (uniqueFactorizationMonoid_of_localization_maximal fun P _ ↦ ?_)
    obtain ⟨q, _, hq, _⟩ := exists_isLocalization_atPrime hx P
    have := IsRegularRing.isRegularLocalRing_localization q
    have hqn : ringKrullDim (Localization.AtPrime q) ≤ n := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height q]
      have := hq.trans_le hn
      norm_cast at this ⊢
      exact ENat.lt_natCast_add_one_iff.mp this
    have := ih (Localization.AtPrime q) hqn (isDomain (Localization.AtPrime q))
    exact (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q)
      (Localization.AtPrime P)).toMulEquiv.uniqueFactorizationMonoid inferInstance

/-- A regular local ring is a unique factorization domain. -/
@[stacks 0AG0, ega "IV 21.11.1", sga "2 XI 3.13", sga "6 X 7.8" "more general",
  sga "7 VIII 6.5.1" "special case"]
public theorem uniqueFactorizationMonoid (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    UniqueFactorizationMonoid R :=
  uniqueFactorizationMonoid_of_ringKrullDim_le _ R
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).ge

end IsRegularLocalRing
