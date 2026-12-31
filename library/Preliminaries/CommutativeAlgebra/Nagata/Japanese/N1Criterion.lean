/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Japanese/N1Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Rings over which all domains of finite type are N-1

## Main results

* `isUniversallyJapaneseRing_of_forall_isN1`: if every domain of finite type over `R` is N-1, then
  `R` is universally Japanese.

## References

* [Stacks Project, Tag 0351](https://stacks.math.columbia.edu/tag/0351)
-/

@[expose] public section

universe u

/-- Let `Fr` be the field of fractions of a domain `A`. An element of an extension of `Fr` that is
integral over `Fr` becomes integral over `A` after multiplication by a nonzero element of `A`. -/
theorem exists_integral_smul (A : Type*) [CommRing A] [IsDomain A] (Fr : Type*) [Field Fr]
    [Algebra A Fr] [IsFractionRing A Fr] (LL : Type*) [Field LL] [Algebra Fr LL] [Algebra A LL]
    [IsScalarTower A Fr LL] (x : LL) (hx : IsIntegral Fr x) :
    ∃ d : A, d ≠ 0 ∧ IsIntegral A (algebraMap A LL d * x) := by
  obtain ⟨m, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors A) (Rₘ := Fr) x hx
  refine ⟨(m : A), nonZeroDivisors.coe_ne_zero m, ?_⟩
  rwa [Submonoid.smul_def, Algebra.smul_def] at hm

/-- The integral closure of `A` in `LL` has `LL` as its field of fractions, provided `LL`
is algebraic over the fraction field `Fr` of `A`. -/
@[ega "II 6.3.7" "special case", ega "II 6.3.9" "special case"]
theorem isFractionRing_integralClosure (A : Type*) [CommRing A] [IsDomain A] (Fr : Type*)
    [Field Fr] [Algebra A Fr] [IsFractionRing A Fr] (LL : Type*) [Field LL] [Algebra Fr LL]
    [Algebra A LL] [IsScalarTower A Fr LL] [Algebra.IsAlgebraic Fr LL] :
    IsFractionRing (integralClosure A LL) LL := by
  have : Algebra.IsAlgebraic A Fr := IsLocalization.isAlgebraic Fr (nonZeroDivisors A)
  have : Algebra.IsAlgebraic A LL := Algebra.IsAlgebraic.trans A Fr LL
  have := FaithfulSMul.trans A Fr LL
  exact integralClosure.isFractionRing_of_algebraic fun x hx ↦
    FaithfulSMul.algebraMap_injective A LL (by rwa [map_zero])

open Polynomial in
/-- If `y` is integral over `S` and `g ∈ S`, then `g * y` is a root of a monic polynomial whose
other coefficients are divisible by `g`. -/
private theorem exists_monic_dvd_coeff_aeval_eq_zero {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] (g : S) {y : B} (hy : IsIntegral S y) :
    ∃ Q : S[X],
      Q.Monic ∧ (∀ i < Q.natDegree, g ∣ Q.coeff i) ∧ aeval (algebraMap S B g * y) Q = 0 := by
  obtain ⟨P, hPm, hPe⟩ := hy
  refine
    ⟨P.scaleRoots g, (monic_scaleRoots_iff g).2 hPm, fun j hj ↦ ?_,
      scaleRoots_aeval_eq_zero (by simpa [aeval_def] using hPe)⟩
  rw [natDegree_scaleRoots] at hj
  obtain ⟨k, hk⟩ : ∃ k, P.natDegree - j = k + 1 := ⟨P.natDegree - j - 1, by lia⟩
  exact
    ⟨P.coeff j * g ^ k, by
      rw [coeff_scaleRoots, hk, pow_succ]; ring⟩

open Polynomial in
/-- Let `S` be a domain with field of fractions `K`, let `L / K` be a finite extension and `g ≠ 0`
in `S`. Then `L` is spanned over `K` by finitely many elements, each a root of a monic polynomial
over `S` whose other coefficients are divisible by `g`. -/
theorem exists_finset_monic_dvd_coeff_span_eq_top {S : Type*} [CommRing S] [IsDomain S] {K : Type*}
    [Field K]
    [Algebra S K] [IsFractionRing S K] {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra S L] [IsScalarTower S K L] (g : S) (hg : g ≠ 0) :
    ∃ s : Finset L,
      (∀ x ∈ s, ∃ Q : S[X], Q.Monic ∧ (∀ i < Q.natDegree, g ∣ Q.coeff i) ∧ aeval x Q = 0) ∧
        Submodule.span K (s : Set L) = ⊤ := by
  classical
  have : Algebra.IsIntegral K L := Algebra.IsIntegral.of_finite K L
  set b := Module.finBasis K L
  choose d hd hdint using fun i ↦
    exists_integral_smul S K L (b i) (Algebra.IsIntegral.isIntegral (b i))
  set w : Fin (Module.finrank K L) → Kˣ := fun i ↦
    Units.mk0 (algebraMap S K (g * d i))
      (by simpa using (IsFractionRing.injective S K).ne (mul_ne_zero hg (hd i))) with
    hw
  have hb : ∀ i, (b.unitsSMul w) i = algebraMap S L g * (algebraMap S L (d i) * b i) := by
    intro i
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, hw]
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply S K L, mul_assoc]
  refine ⟨Finset.image (b.unitsSMul w) Finset.univ, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hb i]
    exact exists_monic_dvd_coeff_aeval_eq_zero g (hdint i)
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (b.unitsSMul w).span_eq

/-- Let `K` be the field of fractions of `S`. A field `L` over `K` is the field of fractions of each
`S`-subalgebra that spans it over `K`. -/
theorem isFractionRing_of_span_eq_top {S : Type*} [CommRing S] {K : Type*} [Field K]
    [Algebra S K] [IsFractionRing S K] {L : Type*} [Field L] [Algebra K L] [Algebra S L]
    [IsScalarTower S K L] (B : Subalgebra S L) (hspan : Submodule.span K (B : Set L) = ⊤) :
    IsFractionRing B L := by
  refine IsFractionRing.of_field B L fun z ↦ ?_
  obtain ⟨y, hy, s, rfl⟩ := (IsLocalization.mem_span_iff (nonZeroDivisors S)).mp
    (hspan ▸ Submodule.mem_top : z ∈ Submodule.span K (B : Set L))
  rw [← Subalgebra.coe_toSubmodule, Submodule.span_eq] at hy
  refine ⟨⟨y, hy⟩, ⟨algebraMap S L s, B.algebraMap_mem s⟩, ?_⟩
  change _ = y / algebraMap S L s
  rw [Algebra.smul_def, IsFractionRing.mk'_eq_div, map_one, map_div₀, map_one,
    ← IsScalarTower.algebraMap_apply, one_div_mul_eq_div]

/-- Let `S` be a domain of finite type over `R` with field of fractions `K`, and let the field `L`
be spanned over `K` by a finite set of elements integral over `S`. If every domain of finite type
over `R` is N-1, then the integral closure of `S` in `L` is a finite `S`-module. -/
theorem module_finite_integralClosure_of_forall_isN1 {R : Type*} [CommRing R] {S : Type*}
    [CommRing S] [IsDomain S]
    [Algebra R S] [Algebra.FiniteType R S] {K : Type*} [Field K] [Algebra S K] [IsFractionRing S K]
    {L : Type u} [Field L] [Algebra K L] [Algebra S L] [IsScalarTower S K L]
    (H : ∀ (T : Type u) [CommRing T] [IsDomain T] [Algebra R T] [Algebra.FiniteType R T], IsN1 T)
    (s : Finset L) (hsint : ∀ x ∈ s, IsIntegral S x) (hspan : Submodule.span K (s : Set L) = ⊤) :
    Module.Finite S (integralClosure S L) := by
  classical
  set S' := Algebra.adjoin S (s : Set L) with hS'
  -- (a) `S'` is module-finite over `S`, hence integral over `S`, and of finite type over `R`.
  have : Module.Finite S S' := Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet hsint
  have : Algebra.IsIntegral S S' := Algebra.IsIntegral.of_finite S S'
  let : Algebra R S' := ((algebraMap S S').comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType R S' := .trans (S := S) inferInstance (Module.Finite.finiteType S')
  -- (b) `L` is the fraction field of `S'`, so N-1 applies to `S'` with `K' = L`.
  have : IsFractionRing S' L :=
    isFractionRing_of_span_eq_top S'
      (le_antisymm le_top
        (hspan.symm.trans_le (Submodule.span_mono (Algebra.subset_adjoin (R := S)))))
  have : Module.Finite S' (integralClosure S' L) :=
    (isN1_iff_module_finite_integralClosure L).mp (H S')
  have : Algebra.IsIntegral S (integralClosure S' L) := Algebra.IsIntegral.trans S'
  have : Module.Finite S (integralClosure S' L) := Module.Finite.trans S' _
  have : IsIntegralClosure (integralClosure S' L) S L := IsIntegralClosure.of_isIntegrallyClosedIn
  exact
    Module.Finite.equiv
      (IsIntegralClosure.equiv S (integralClosure S' L) L (integralClosure S L)).toLinearEquiv

/-- If every domain of finite type over `R` is N-1, then `R` is universally Japanese. -/
@[stacks 0351, ega "IV 7.7.1" "N-1 ⇒ univ. Japanese"]
theorem isUniversallyJapaneseRing_of_forall_isN1 (R : Type u) [CommRing R]
    (H : ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra R S] [Algebra.FiniteType R S], IsN1 S) :
    IsUniversallyJapaneseRing R := by
  -- Unfold to: given a finite-type domain `R`-algebra `S` and a finite extension `L` of
  -- `K = Frac S`, show `Module.Finite S (integralClosure S L)`.
  refine { japanese := fun S _ _ _ _ ↦ { finite := fun L _ _ _ _ _ ↦ ?_ } }
  obtain ⟨s, hs, hspan⟩ :=
    exists_finset_monic_dvd_coeff_span_eq_top (K := FractionRing S) (L := L) (1 : S) one_ne_zero
  -- Steps 2–4: build `S' = S[s]`, apply N-1 to `S'`, transport finiteness back to `S`.
  exact
    module_finite_integralClosure_of_forall_isN1 (R := R) H s
      (fun x hx ↦ by
        obtain ⟨Q, hQm, -, hQe⟩ := hs x hx; exact ⟨Q, hQm, hQe⟩)
      hspan
