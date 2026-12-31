/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/Normalized.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionSurjective
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.MinimalPrimeNonvanishing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Dualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.PolynomialExtension
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.MinimalPrimeNonvanishing
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.MvPolynomial.MaximalIdeal
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTor

/-!
# The upper shriek of a normalized dualizing complex

Let `f : R → A` be a homomorphism of finite type of Noetherian rings with `R` local, `m` a maximal
ideal of `A` over the maximal ideal of `R`, and `ω` a normalized dualizing complex of `R`.  Then
`f^!(ω)_m` is a normalized dualizing complex of `A_m` ([Stacks, Tag 0E9N]).  This rests on a
criterion: a dualizing complex of a Noetherian local ring of dimension `d` is normalized if and only
if its lowest cohomology module is in degree `-d`.

## Main definitions

* `Dualizing.homologyShiftIso`: `Hⁱ(K[n]) ≅ Hⁿ⁺ⁱ(K)`.
* `Dualizing.derivedExtensionScalarsObjIso`: two constructions of the derived extension of scalars.
* `Dualizing.derivedExtensionScalarsHomologyObjIso`: its cohomology along a flat homomorphism.
* `Dualizing.derivedExtensionScalarsShiftIso`: its compatibility with shifts.
* `Dualizing.PolynomialPresentation.homologyDerivedExtensionAtPrimeIso`: the cohomology of
  `(K ⊗_R^L P)_m`.

## Main results

In the namespace `Dualizing`:

* `exists_minimalPrime_ringKrullDim_quotient_eq`: a minimal prime `p` with `dim(A/p) = dim(A)`.
* `isZero_homology_of_lt_neg_ringKrullDim`: vanishing below degree `-d`.
* `nontrivial_homology_neg_ringKrullDim`: nonvanishing in degree `-d`.
* `isNormalizedDualizingComplex_of_homology_bounds`: the converse.
* `ringKrullDim_localizationAtPrime_mvPolynomial_of_comap_isMaximal`: the dimension of
  `R[x_1, …, x_n]_m` for a maximal ideal `m` over a maximal ideal of `R`.
* `ringKrullDim_localizationAtPrime_mvPolynomial`: the case of a local ring `R`.
* `isNormalizedDualizingComplex_shift_of_homologyIso`: ascent of normalized dualizing complexes
  along a faithfully flat homomorphism of local rings.
* `dualizingDimension_shift`: the dimension function of a shift.
* `PolynomialPresentation.dualizingDimension_derivedExtension`: the dimension function of
  `ω ⊗_R^L P` at `m`.
* `PolynomialPresentation.upperShriekFunctor_localization_isNormalizedDualizingComplex`: the
  statement on `f^!(ω)_m`.

## References

* [Stacks Project, Tag 0E9N](https://stacks.math.columbia.edu/tag/0E9N)
* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
* [Stacks Project, Tag 0A7V](https://stacks.math.columbia.edu/tag/0A7V)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- **`Hⁱ(K[n]) ≅ Hⁿ⁺ⁱ(K)`.** -/
noncomputable def homologyShiftIso {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (n i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (K⟦n⟧) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) (n + i)).obj K :=
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso n i (n + i) rfl).app K

/-- A module is nontrivial if and only if it is not a zero object. -/
private theorem not_isZero_iff_nontrivial {A : Type u} [CommRing A] (M : ModuleCat.{u} A) :
    ¬ Limits.IsZero M ↔ Nontrivial M := by
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]

/-- `Hⁱ(K[n]) = 0` if and only if `Hʲ(K) = 0`, for `j = n + i`. -/
private theorem isZero_homology_shift_iff {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (n i j : ℤ) (h : n + i = j) :
    Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (K⟦n⟧)) ↔
      Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj K) := by
  subst h
  exact ⟨fun hz ↦ hz.of_iso (homologyShiftIso K n i).symm,
    fun hz ↦ hz.of_iso (homologyShiftIso K n i)⟩

/-- The maximal ideal of a Noetherian local ring of dimension `d` has height `d`. -/
private theorem height_maximalIdeal_eq_of_ringKrullDim_eq
    {A : Type u} [CommRing A] [IsLocalRing A] (d : ℕ)
    (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    (IsLocalRing.maximalIdeal A).height = (d : ℕ∞) := by
  have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
  rw [hd] at h
  exact_mod_cast h

/-- The lowest prime of a chain of primes is minimal if the length of the chain is the height of its
highest prime. -/
private theorem isMinimalPrime_head_of_height_last_eq {A : Type u} [CommRing A]
    (l : LTSeries (PrimeSpectrum A)) (d : ℕ) (hlen : l.length = d)
    (hheight : Order.height l.last = (d : ℕ∞)) : IsMinimalPrime l.head.asIdeal := by
  rw [IsMinimalPrime.iff_minimal]
  refine ⟨l.head.isPrime, fun q hq hle ↦ ?_⟩
  by_contra hnot
  have hlt : (⟨q, hq⟩ : PrimeSpectrum A) < l.head :=
    lt_of_le_of_ne hle fun h ↦ hnot (le_of_eq (congrArg PrimeSpectrum.asIdeal h).symm)
  have hbound := Order.length_le_height (p := l.cons (⟨q, hq⟩ : PrimeSpectrum A) hlt)
    (x := l.last) (by rw [RelSeries.last_cons])
  rw [hheight] at hbound
  have hbound' : ((l.length + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := by
    simpa [RelSeries.cons_length] using hbound
  have hfin : l.length + 1 ≤ d := by exact_mod_cast hbound'
  lia

/-- **A Noetherian local ring of dimension `d` has a minimal prime `p` with `dim(A/p) = d`.** -/
theorem exists_minimalPrime_ringKrullDim_quotient_eq
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (d : ℕ)
    (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    ∃ p : PrimeSpectrum A, IsMinimalPrime p.asIdeal ∧
      ringKrullDim (A ⧸ p.asIdeal) = (d : WithBot ℕ∞) := by
  have hmp : (IsLocalRing.maximalIdeal A).IsPrime := (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  have hheight := height_maximalIdeal_eq_of_ringKrullDim_eq d hd
  obtain ⟨l, hlast, hlen⟩ := (IsLocalRing.maximalIdeal A).exists_ltSeries_length_eq_height
  have hlend : l.length = d := by
    rw [hheight] at hlen
    exact_mod_cast hlen
  have hheight' : Order.height (⟨IsLocalRing.maximalIdeal A, hmp⟩ : PrimeSpectrum A)
      = (d : ℕ∞) := by
    rwa [← PrimeSpectrum.height_eq_orderHeight]
  refine ⟨l.head, isMinimalPrime_head_of_height_last_eq l d hlend (by rwa [hlast]), ?_⟩
  have hcoh : ringKrullDim (A ⧸ l.head.asIdeal)
      = (Order.coheight l.head : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient,
      show PrimeSpectrum.zeroLocus (R := A) (l.head.asIdeal : Set A) = Set.Ici l.head from rfl,
      Order.coheight_eq_krullDim_Ici]
  have hge : (d : ℕ∞) ≤ Order.coheight l.head := by
    have := Order.length_le_coheight_head (p := l)
    rwa [hlend] at this
  have hle : (Order.coheight l.head : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
    rw [← hd]
    exact Order.coheight_le_krullDim l.head
  rw [hcoh]
  exact le_antisymm hle (by exact_mod_cast hge)

/-- **A normalized dualizing complex of a Noetherian local ring of dimension `d` has no cohomology
in degrees below `-d`.** See also [Stacks, Tag 0A7U]. -/
theorem isZero_homology_of_lt_neg_ringKrullDim
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsNormalizedDualizingComplex.{u, u} K)
    (d : ℕ) (hd : ringKrullDim A = (d : WithBot ℕ∞)) (i : ℤ) (hi : i < -(d : ℤ)) :
    Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := by
  have hfin : Module.Finite A (ULift.{u} A) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := A) (M := A)).symm
  have hnt : Nontrivial (ULift.{u} A) :=
    (ULift.moduleEquiv (R := A) (M := A)).toEquiv.nontrivial_congr.mpr inferInstance
  have hsupp : Module.supportDim A (ULift.{u} A) = (d : WithBot ℕ∞) := by
    rw [Module.supportDim_eq_of_equiv (ULift.moduleEquiv (R := A) (M := A)),
      Module.supportDim_self_eq_ringKrullDim, hd]
  by_contra hcon
  have hExt : Nontrivial (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
        (ModuleCat.of A (ULift.{u} A))) K i) :=
    (extFromUliftRing.{u, u} K i).toEquiv.nontrivial_congr.mpr
      ((not_isZero_iff_nontrivial _).mp hcon)
  have := ext_degree_mem_Icc_of_nontrivial.{u, u} (A := A) (M := ULift.{u} A) K hK d hsupp i hExt
  exact absurd this.1 (by lia)

/-- **A normalized dualizing complex of a Noetherian local ring of dimension `d` has cohomology in
degree `-d`.** See also [Stacks, Tag 0A7V]. -/
theorem nontrivial_homology_neg_ringKrullDim
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsNormalizedDualizingComplex.{u, u} K)
    (d : ℕ) (hd : ringKrullDim A = (d : WithBot ℕ∞)) :
    Nontrivial
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(d : ℤ))).obj K) := by
  obtain ⟨p, hp, hpdim⟩ := exists_minimalPrime_ringKrullDim_quotient_eq d hd
  have hloc : Nontrivial (LocalizedModule p.asIdeal.primeCompl
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(d : ℤ))).obj K)) :=
    (nontrivial_localized_homology_iff_eq_neg_dimension.{u, u} K hK p hp d hpdim
      (-(d : ℤ))).mpr rfl
  by_contra hcon
  have hsub : Subsingleton
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(d : ℤ))).obj K) :=
    not_nontrivial_iff_subsingleton.mp hcon
  exact (not_nontrivial_iff_subsingleton.mpr inferInstance) hloc

/-- If `K[-0]` is a normalized dualizing complex, then so is `K`. -/
private theorem isNormalizedDualizingComplex_of_shift_neg_zero
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{u} A))
    (h : IsNormalizedDualizingComplex.{u, u} (K⟦-(0 : ℤ)⟧)) :
    IsNormalizedDualizingComplex.{u, u} K :=
  (isNormalizedDualizingComplex_congr.{u, u} (K := K⟦-(0 : ℤ)⟧) (L := K)
    ((shiftFunctorZero' (DerivedCategory (ModuleCat.{u} A)) (-(0 : ℤ)) (by simp)).app K)).mp h

/-- **A dualizing complex of a Noetherian local ring of dimension `d` is normalized if its lowest
cohomology module is in degree `-d`.** -/
theorem isNormalizedDualizingComplex_of_homology_bounds
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (L : DerivedCategory (ModuleCat.{u} A)) (hL : IsDualizingComplex L)
    (d : ℕ) (hd : ringKrullDim A = (d : WithBot ℕ∞))
    (hvanish : ∀ i : ℤ, i < -(d : ℤ) →
      Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj L))
    (hnonzero : Nontrivial
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(d : ℤ))).obj L)) :
    IsNormalizedDualizingComplex.{u, u} L := by
  obtain ⟨n, hn⟩ := exists_isNormalizedDualizingComplex_shift.{u, u} L hL
  have hle : n ≤ 0 := by
    by_contra hgt
    have hnt := nontrivial_homology_neg_ringKrullDim.{u} (L⟦-n⟧) hn d hd
    exact (not_isZero_iff_nontrivial _).mpr hnt
      ((isZero_homology_shift_iff L (-n) (-(d : ℤ)) (-n + -(d : ℤ)) rfl).mpr
        (hvanish _ (by lia)))
  have hge : 0 ≤ n := by
    by_contra hlt
    have hz := isZero_homology_of_lt_neg_ringKrullDim.{u} (L⟦-n⟧) hn d hd
      (n + -(d : ℤ)) (by lia)
    exact (not_isZero_iff_nontrivial _).mpr hnonzero
      ((isZero_homology_shift_iff L (-n) (n + -(d : ℤ)) (-(d : ℤ)) (by lia)).mp hz)
  obtain rfl : n = 0 := le_antisymm hle hge
  exact isNormalizedDualizingComplex_of_shift_neg_zero L hn

/-- **The dimension of a polynomial ring at a maximal ideal over a maximal ideal**: for a maximal
ideal `m` of `R[x_1, …, x_n]` over a maximal ideal `q` of the Noetherian ring `R`, of height `d`,
the dimension of `R[x_1, …, x_n]_m` is `d + n`.  See also [EGA IV, 5.5.3]. -/
theorem ringKrullDim_localizationAtPrime_mvPolynomial_of_comap_isMaximal
    {R : Type u} [CommRing R] [IsNoetherianRing R] (n : ℕ) (q : Ideal R) [q.IsMaximal]
    (m : Ideal (MvPolynomial (Fin n) R)) [m.IsMaximal]
    (hlies : m.comap (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) = q)
    (d : ℕ) (hd : q.height = (d : ℕ∞)) :
    ringKrullDim (Localization.AtPrime m) = ((d + n : ℕ) : WithBot ℕ∞) := by
  have halg : (algebraMap R (MvPolynomial (Fin n) R))
      = (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) := MvPolynomial.algebraMap_eq R (Fin n)
  have hliesover : m.LiesOver q := ⟨by rw [Ideal.under_def, halg, hlies]⟩
  have hgd : Algebra.HasGoingDown R (MvPolynomial (Fin n) R) := Algebra.HasGoingDown.of_flat
  have hfibre : (m.map (Ideal.Quotient.mk (Ideal.map
      (algebraMap R (MvPolynomial (Fin n) R)) q))).height = (n : ℕ∞) := by
    rw [halg]
    have hMmax : (m.map (Ideal.Quotient.mk (Ideal.map
        (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) q))).IsMaximal := by
      refine Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_
      rw [Ideal.mk_ker, Ideal.map_le_iff_le_comap, hlies]
    have he : (MvPolynomial (Fin n) R ⧸ Ideal.map
        (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) q) ≃+*
        MvPolynomial (Fin n) (R ⧸ q) :=
      (MvPolynomial.quotientEquivQuotientMvPolynomial q).symm.toRingEquiv
    have hMemax : (Ideal.map he (m.map (Ideal.Quotient.mk (Ideal.map
        (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) q)))).IsMaximal := inferInstance
    rw [← he.height_map]
    exact @height_maximal_ideal_eq (R ⧸ q) (Ideal.Quotient.field _) n _ hMemax
  have hsplit := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (R := R) (S := MvPolynomial (Fin n) R) q m
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m), hsplit,
    hd, hfibre]
  push_cast
  rfl

/-- **The dimension of a polynomial ring over a local ring**: for a maximal ideal `m` of
`R[x_1, …, x_n]` over the maximal ideal of the Noetherian local ring `R`, of dimension `d`, the
dimension of `R[x_1, …, x_n]_m` is `d + n`.  See also [EGA IV, 5.5.3]. -/
theorem ringKrullDim_localizationAtPrime_mvPolynomial
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) R)) [m.IsMaximal]
    (hlies : m.comap (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
      = IsLocalRing.maximalIdeal R)
    (d : ℕ) (hd : ringKrullDim R = (d : WithBot ℕ∞)) :
    ringKrullDim (Localization.AtPrime m) = ((d + n : ℕ) : WithBot ℕ∞) :=
  ringKrullDim_localizationAtPrime_mvPolynomial_of_comap_isMaximal n
    (IsLocalRing.maximalIdeal R) m hlies d (height_maximalIdeal_eq_of_ringKrullDim_eq d hd)

section BaseChange

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Derived extension of scalars is the total left derived functor of extension of scalars. -/
noncomputable def derivedExtensionScalarsObjIso (g : A →+* B)
    (K : DerivedCategory (ModuleCat.{u} A)) :
    (DCAG.PseudoCoherence.derivedExtensionScalars g).obj K ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        g).functor.obj K := by
  unfold DCAG.PseudoCoherence.derivedExtensionScalars
  exact (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    g).functor.mapIso ((uliftSelfIso.{u, u} A).app K)

/-- **`Hⁱ(K ⊗_A^L B) ≅ Hⁱ(K) ⊗_A B`** for a flat homomorphism `A → B`. -/
noncomputable def derivedExtensionScalarsHomologyObjIso (g : A →+* B) (hg : g.Flat)
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj
        ((DCAG.PseudoCoherence.derivedExtensionScalars g).obj K) ≅
      (ModuleCat.extendScalars.{u, u, u} g).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).mapIso
      (derivedExtensionScalarsObjIso g K) ≪≫
    (CochainComplex.DerivedTensor.derivedExtensionScalarsHomologyIso.{u, u, u} g hg i).app K

/-- **`K[n] ⊗_A^L B ≅ (K ⊗_A^L B)[n]`.** -/
noncomputable def derivedExtensionScalarsShiftIso (g : A →+* B)
    (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) :
    (DCAG.PseudoCoherence.derivedExtensionScalars g).obj (K⟦n⟧) ≅
      ((DCAG.PseudoCoherence.derivedExtensionScalars g).obj K)⟦n⟧ := by
  have hcs : (DCAG.PseudoCoherence.derivedExtensionScalars g
      (R := A) (A := B)).CommShift ℤ := by
    unfold DCAG.PseudoCoherence.derivedExtensionScalars
    infer_instance
  exact ((DCAG.PseudoCoherence.derivedExtensionScalars g).commShiftIso n).app K

end BaseChange

/-- **The dimension function of `K[n]` is that of `K` plus `n`.** -/
theorem dualizingDimension_shift {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K)
    (q : PrimeSpectrum A) (n : ℤ) :
    dualizingDimension.{u, u} (K⟦n⟧) q = dualizingDimension.{u, u} K q + n := by
  refine ((dualizingDimension_eq_iff.{u, u} (K⟦n⟧) (isDualizingComplex_shift K hK n) q
    (dualizingDimension.{u, u} K q + n)).mp ?_).symm
  refine (isNormalizedDualizingComplex_congr.{u, u} ?_).mp (dualizingDimension_spec.{u, u} K hK q)
  refine (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} (Localization.AtPrime q.asIdeal)))
    n (-(dualizingDimension.{u, u} K q + n)) (-dualizingDimension.{u, u} K q)
      (by lia)).app _ ≪≫ ?_
  exact (shiftFunctor _ (-(dualizingDimension.{u, u} K q + n))).mapIso
    (derivedExtensionScalarsShiftIso (algebraMap A (Localization.AtPrime q.asIdeal)) K n).symm

/-- **Ascent of a normalized dualizing complex**: let `B → C` be a faithfully flat homomorphism of
Noetherian local rings with `dim(C) = dim(B) + n`, `N` a normalized dualizing complex of `B` and `L`
a dualizing complex of `C` with `Hⁱ(L) ≅ Hⁱ(N) ⊗_B C` for all `i`.  Then `L[n]` is normalized. -/
theorem isNormalizedDualizingComplex_shift_of_homologyIso {B C : Type u} [CommRing B] [CommRing C]
    [IsNoetherianRing B] [IsNoetherianRing C] [IsLocalRing B] [IsLocalRing C] [Algebra B C]
    [Module.FaithfullyFlat B C] (d n : ℕ) (hB : ringKrullDim B = (d : WithBot ℕ∞))
    (hC : ringKrullDim C = ((d + n : ℕ) : WithBot ℕ∞))
    (N : DerivedCategory (ModuleCat.{u} B)) (hN : IsNormalizedDualizingComplex.{u, u} N)
    (L : DerivedCategory (ModuleCat.{u} C)) (hL : IsDualizingComplex L)
    (e : ∀ i : ℤ, (DerivedCategory.homologyFunctor (ModuleCat.{u} C) i).obj L ≅
      (ModuleCat.extendScalars (algebraMap B C)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj N)) :
    IsNormalizedDualizingComplex.{u, u} (L⟦(n : ℤ)⟧) := by
  refine isNormalizedDualizingComplex_of_homology_bounds.{u} _
    (isDualizingComplex_shift _ hL (n : ℤ)) (d + n) hC (fun i hi ↦ ?_) ?_
  · refine Limits.IsZero.of_iso ?_ (homologyShiftIso.{u} L (n : ℤ) i)
    refine Limits.IsZero.of_iso ?_ (e ((n : ℤ) + i))
    refine Functor.map_isZero _ ?_
    exact isZero_homology_of_lt_neg_ringKrullDim.{u} N hN d hB ((n : ℤ) + i) (by lia)
  · have hnt := nontrivial_homology_neg_ringKrullDim.{u} N hN d hB
    have htensor : Nontrivial (TensorProduct B C
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-(d : ℤ))).obj N)) :=
      (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right B C).mpr hnt
    have hext : Nontrivial ((ModuleCat.extendScalars (algebraMap B C)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) (-(d : ℤ))).obj N)) :=
      (extendCarrierEquiv.{u, u} _).toEquiv.nontrivial_congr.mp htensor
    have hLnt := ((e (-(d : ℤ))).toLinearEquiv.toEquiv.nontrivial_congr).mpr hext
    have hidx : (n : ℤ) + (-((d + n : ℕ) : ℤ)) = -(d : ℤ) := by lia
    refine (not_isZero_iff_nontrivial _).mp fun hz ↦ (not_isZero_iff_nontrivial _).mpr hLnt
      ((isZero_homology_shift_iff _ _ _ _ hidx).mp hz)

/-- **`Hⁱ((K ⊗_R^L P)_m) ≅ Hⁱ(K) ⊗_R P_m`** for a prime `m` of the polynomial algebra `P` of a
presentation. -/
noncomputable def PolynomialPresentation.homologyDerivedExtensionAtPrimeIso
    {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A} (p : PolynomialPresentation f)
    (m : Ideal p.Poly) [m.IsPrime] (K : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime m)) i).obj
        ((DCAG.PseudoCoherence.derivedExtensionScalars
          (algebraMap p.Poly (Localization.AtPrime m))).obj (p.derivedExtension.{u, u}.obj K)) ≅
      (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime m))).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K) := by
  have hcomp : (algebraMap p.Poly (Localization.AtPrime m)).comp
      (MvPolynomial.C : R →+* p.Poly) = algebraMap R (Localization.AtPrime m) := by
    ext r
    rfl
  refine derivedExtensionScalarsHomologyObjIso (algebraMap p.Poly (Localization.AtPrime m))
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ m.primeCompl)) _ i ≪≫ ?_
  refine (ModuleCat.extendScalars (algebraMap p.Poly (Localization.AtPrime m))).mapIso
    (p.derivedExtensionHomologyIso.{u, u} K i) ≪≫ ?_
  refine ((ModuleCat.extendScalarsComp (MvPolynomial.C : R →+* p.Poly)
    (algebraMap p.Poly (Localization.AtPrime m))).app
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K)).symm ≪≫ ?_
  exact eqToIso (congrArg (fun φ ↦ (ModuleCat.extendScalars φ).obj
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj K)) hcomp)

/-- For a local ring `R` and a prime `m` of the polynomial algebra `P` of a presentation over the
maximal ideal of `R`, the ring `P_m` is faithfully flat over `R`. -/
private theorem PolynomialPresentation.faithfullyFlat_localizationAtPrime
    {R A : Type u} [CommRing R] [CommRing A] [IsLocalRing R] {f : R →+* A}
    (p : PolynomialPresentation f) (m : Ideal p.Poly) [m.IsPrime]
    (hlies : m.comap (MvPolynomial.C : R →+* p.Poly) = IsLocalRing.maximalIdeal R) :
    Module.FaithfullyFlat R (Localization.AtPrime m) := by
  have : Module.Flat p.Poly (Localization.AtPrime m) :=
    IsLocalization.flat (Localization.AtPrime m) m.primeCompl
  have : Module.Flat R (Localization.AtPrime m) :=
    Module.Flat.trans R p.Poly (Localization.AtPrime m)
  have : IsLocalHom (algebraMap R (Localization.AtPrime m)) := by
    refine ⟨fun r hr ↦ ?_⟩
    by_contra hnu
    have hrm : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).mpr hnu
    have hCm : (MvPolynomial.C r : p.Poly) ∈ m := by
      rwa [← hlies] at hrm
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime m) m
      (MvPolynomial.C r)).mp hr hCm
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- **The dimension function of `K ⊗_R^L P` is `-n` at a maximal ideal over the maximal ideal of
`R`**, for a normalized dualizing complex `K` of the Noetherian local ring `R` and the polynomial
algebra `P` in `n` variables of a presentation. -/
theorem PolynomialPresentation.dualizingDimension_derivedExtension
    {R A : Type u} [CommRing R] [CommRing A] [IsNoetherianRing R] [IsLocalRing R]
    {f : R →+* A} (p : PolynomialPresentation f)
    (m : Ideal p.Poly) [m.IsMaximal]
    (hlies : m.comap (MvPolynomial.C : R →+* p.Poly) = IsLocalRing.maximalIdeal R)
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsNormalizedDualizingComplex.{u, u} K) :
    dualizingDimension.{u, u} (p.derivedExtension.{u, u}.obj K)
        (⟨m, inferInstance⟩ : PrimeSpectrum p.Poly) = -(p.variableCount : ℤ) := by
  obtain ⟨d, hd⟩ := DCAG.RegularLocalRing.KernelRegularity.exists_natCast_eq_ringKrullDim R
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) inferInstance
  have hL : IsDualizingComplex (p.derivedExtension.{u, u}.obj K) :=
    mvPolynomialBaseChange_isDualizingComplex p.variableCount K hK.1
  have := p.faithfullyFlat_localizationAtPrime m hlies
  have hnorm := isNormalizedDualizingComplex_shift_of_homologyIso d p.variableCount hd
    (ringKrullDim_localizationAtPrime_mvPolynomial p.variableCount m hlies d hd) K hK _
    (isDualizingComplex_localization m.primeCompl _ hL)
    (p.homologyDerivedExtensionAtPrimeIso m K)
  refine ((dualizingDimension_eq_iff.{u, u} (p.derivedExtension.{u, u}.obj K) hL
    (⟨m, inferInstance⟩ : PrimeSpectrum p.Poly) (-(p.variableCount : ℤ))).mp ?_).symm
  rwa [neg_neg]

/-- **The localization `f^!(ω)_m` is a normalized dualizing complex of `A_m`** for a homomorphism
`f : R → A` of finite type of Noetherian rings with `R` local, a maximal ideal `m` of `A` over the
maximal ideal of `R`, and a normalized dualizing complex `ω` of `R`. -/
@[stacks 0E9N]
theorem PolynomialPresentation.upperShriekFunctor_localization_isNormalizedDualizingComplex
    {R A : Type u} [CommRing R] [CommRing A] [IsNoetherianRing R] [IsNoetherianRing A]
    [IsLocalRing R] {f : R →+* A} (p : PolynomialPresentation f)
    (m : Ideal A) [m.IsMaximal] (hlies : m.comap f = IsLocalRing.maximalIdeal R)
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : IsNormalizedDualizingComplex.{u, u} K) :
    IsNormalizedDualizingComplex.{u, u}
      ((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap A (Localization.AtPrime m))).obj (p.upperShriekFunctor.{u, u}.obj K)) := by
  have hm' : (m.comap p.toRingHom).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ p.surjective
  have hlies' : (m.comap p.toRingHom).comap (MvPolynomial.C : R →+* p.Poly)
      = IsLocalRing.maximalIdeal R := by
    rwa [Ideal.comap_comap, p.commutes]
  have hL : IsDualizingComplex (p.derivedExtension.{u, u}.obj K) :=
    mvPolynomialBaseChange_isDualizingComplex p.variableCount K hK.1
  have hZ : IsDualizingComplex
      ((derivedHom.{u, u} p.toRingHom).obj (p.derivedExtension.{u, u}.obj K)) :=
    isDualizingComplex_derivedHom_of_finite.{u, u} p.toRingHom p.finite_toRingHom _ hL
  have hdimZ : dualizingDimension.{u, u}
      ((derivedHom.{u, u} p.toRingHom).obj (p.derivedExtension.{u, u}.obj K))
      (⟨m, inferInstance⟩ : PrimeSpectrum A) = -(p.variableCount : ℤ) := by
    rw [dualizingDimension_derivedHom_of_surjective.{u, u} p.toRingHom p.surjective
      (p.derivedExtension.{u, u}.obj K) hL (⟨m, inferInstance⟩ : PrimeSpectrum A)]
    exact p.dualizingDimension_derivedExtension (m.comap p.toRingHom) hlies' K hK
  have hdimY : dualizingDimension.{u, u} (p.upperShriekFunctor.{u, u}.obj K)
      (⟨m, inferInstance⟩ : PrimeSpectrum A) = 0 := by
    rw [p.upperShriekFunctor_obj.{u, u} K,
      dualizingDimension_shift.{u} _ hZ (⟨m, inferInstance⟩ : PrimeSpectrum A)
        (p.variableCount : ℤ), hdimZ]
    lia
  have hY : IsDualizingComplex (p.upperShriekFunctor.{u, u}.obj K) :=
    p.upperShriekFunctor_isDualizingComplex K hK.1
  have hspec := dualizingDimension_spec.{u, u} (p.upperShriekFunctor.{u, u}.obj K) hY
    (⟨m, inferInstance⟩ : PrimeSpectrum A)
  rw [hdimY] at hspec
  exact isNormalizedDualizingComplex_of_shift_neg_zero _ hspec

end Dualizing

end
