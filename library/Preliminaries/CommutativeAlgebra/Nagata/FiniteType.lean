/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Nagata.MonogenicN1
public import Preliminaries.CommutativeAlgebra.Nagata.Polynomial
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Algebras of finite type over a Nagata ring

## Main results

* `isNagataRing_tfae`: a ring is a Nagata ring if and only if all algebras of finite type over it
  are, and if and only if it is universally Japanese and Noetherian.

## References

* [Stacks Project, Tag 0334](https://stacks.math.columbia.edu/tag/0334)
* [Stacks Project, Tag 032R](https://stacks.math.columbia.edu/tag/032R)
* [Stacks Project, Tag 032O](https://stacks.math.columbia.edu/tag/032O)
-/

@[expose] public section

universe u

namespace DCAG.Nagata.FiniteTypeTFAE

/-- If `S` is generated over `R` by `x`, a subalgebra of an `S`-algebra `F` containing the image
of `x` contains the image of `S`. -/
private theorem algebraMap_mem_of_adjoin_singleton_eq_top {R S F : Type u} [CommRing R]
    [CommRing S] [CommRing F] [Algebra R S] [Algebra S F] [Algebra R F] [IsScalarTower R S F]
    (x : S) (hx : Algebra.adjoin R ({x} : Set S) = ⊤) (T : Subalgebra R F)
    (hxT : algebraMap S F x ∈ T) (s : S) : algebraMap S F s ∈ T := by
  have hs : s ∈ Algebra.adjoin R ({x} : Set S) := by rw [hx]; exact Algebra.mem_top
  induction hs using Algebra.adjoin_induction with
  | mem z hz => obtain rfl := Set.mem_singleton_iff.1 hz; exact hxT
  | algebraMap r => rw [← IsScalarTower.algebraMap_apply R S F]; exact T.algebraMap_mem r
  | add a b _ _ ha hb => simpa only [map_add] using add_mem ha hb
  | mul a b _ _ ha hb => simpa only [map_mul] using mul_mem ha hb

/-- If the domain `S` is generated over the domain `R` by a single element algebraic over `R`,
then a fraction field of `S` is a finite extension of a fraction field of `R`. -/
private theorem finiteDimensional_of_adjoin_singleton {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] (x : S) (hx : Algebra.adjoin R ({x} : Set S) = ⊤)
    {f : Polynomial R} (hf0 : f ≠ 0) (hfx : Polynomial.aeval x f = 0)
    (K F : Type u) [Field K] [Field F] [Algebra R K] [IsFractionRing R K] [Algebra S F]
    [IsFractionRing S F] [Algebra R F] [IsScalarTower R S F] [Algebra K F]
    [IsScalarTower R K F] : FiniteDimensional K F := by
  have hInt : IsIntegral K (algebraMap S F x) := by
    have hmap : f.map (algebraMap R K) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).2 hf0
    have haev : Polynomial.aeval (algebraMap S F x) (f.map (algebraMap R K)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, hfx, map_zero]
    exact isAlgebraic_iff_isIntegral.mp ⟨_, hmap, haev⟩
  have hmemS : ∀ s : S, algebraMap S F s ∈ (IntermediateField.adjoin K {algebraMap S F x}) :=
    algebraMap_mem_of_adjoin_singleton_eq_top x hx
      ((IntermediateField.adjoin K {algebraMap S F x}).toSubalgebra.restrictScalars R)
      (IntermediateField.mem_adjoin_simple_self K _)
  have htop : (IntermediateField.adjoin K {algebraMap S F x}) = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) z
    rw [← hrs]
    change IsLocalization.mk' F r s ∈ _
    rw [IsFractionRing.mk'_eq_div]
    exact div_mem (hmemS r) (hmemS ↑s)
  have hfd : FiniteDimensional K (⊤ : IntermediateField K F) := by
    rw [← htop]
    exact IntermediateField.adjoin.finiteDimensional hInt
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := F)).toLinearEquiv

/-- Let `S` be generated over `R` by `x`, and contained in a field `L`.  Let `A` be a normal Nagata
`R`-subalgebra of `L`, finite over `R`, with field of fractions `L`.  Then the integral closure of
`S` in `L` is finite over `S`. -/
private theorem module_finite_integralClosure_of_module_finite_subalgebra
    {R S L : Type u} [CommRing R] [CommRing S] [IsNoetherianRing S] [Field L]
    [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L]
    (x : S) (hx : Algebra.adjoin R ({x} : Set S) = ⊤)
    (A : Subalgebra R L) [Module.Finite R A] [IsIntegrallyClosed A] [IsFractionRing A L]
    (hA : IsNagataRing A) : Module.Finite S (integralClosure S L) := by
  set C := Algebra.adjoin A ({algebraMap S L x} : Set L)
  have hmem : ∀ s : S, algebraMap S L s ∈ C :=
    algebraMap_mem_of_adjoin_singleton_eq_top x hx (C.restrictScalars R)
      (Algebra.self_mem_adjoin_singleton A _)
  let : Algebra S C := ((algebraMap S L).codRestrict C hmem).toAlgebra
  have : IsScalarTower S C L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S C :=
    .of_algebraMap_eq fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply R S L r)
  have hgen : Algebra.adjoin A ({algebraMap S C x} : Set C) = ⊤ :=
    MonogenicN1.adjoin_singleton_mk_eq_top (algebraMap S L x)
  have : Module.Finite S C := MonogenicN1.module_finite_adjoin_singleton (A := R) x hgen
  exact module_finite_integralClosure_of_finite C
    (MonogenicN1.module_finite_integralClosure (A := A) hA Subtype.coe_injective _ hgen)

private theorem module_finite_integralClosure_of_adjoin_singleton_eq_top (R S : Type u) [CommRing R]
    [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] (hR : IsNagataRing R) (x : S)
    (hx : Algebra.adjoin R ({x} : Set S) = ⊤) (f : Polynomial R) (hf0 : f ≠ 0)
    (hfx : (Polynomial.aeval x) f = 0) [hJapR : IsJapaneseRing R] (L : Type u) [Field L]
    [Algebra (FractionRing S) L] [Algebra S L] [FiniteDimensional (FractionRing S) L] [Algebra R L]
    [IsScalarTower R S L] [IsScalarTower R (FractionRing S) L]
    (hinjRF : Function.Injective (algebraMap R (FractionRing S))) [Algebra (FractionRing R) L]
    [IsScalarTower R (FractionRing R) L] : Module.Finite S ↥(integralClosure S L) := by
  let : Algebra (FractionRing R) (FractionRing S) := (IsFractionRing.lift hinjRF).toAlgebra
  have : IsScalarTower R (FractionRing R) (FractionRing S) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap hinjRF r).symm
  have : IsScalarTower (FractionRing R) (FractionRing S) L := by
    refine IsScalarTower.of_algebraMap_eq fun k ↦ ?_
    have hEq : (algebraMap (FractionRing R) L)
        = (algebraMap (FractionRing S) L).comp
            (algebraMap (FractionRing R) (FractionRing S)) := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun r ↦ ?_)
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [← IsScalarTower.algebraMap_apply R (FractionRing R) L r,
        ← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing S) r,
        ← IsScalarTower.algebraMap_apply R (FractionRing S) L r]
    exact DFunLike.congr_fun hEq k
  have : FiniteDimensional (FractionRing R) (FractionRing S) :=
    finiteDimensional_of_adjoin_singleton x hx hf0 hfx (FractionRing R) (FractionRing S)
  have : FiniteDimensional (FractionRing R) L := Module.Finite.trans (FractionRing S) L
  have : Module.Finite R (integralClosure R L) := hJapR.finite L
  have : Algebra.FiniteType R (integralClosure R L) := Module.Finite.finiteType _
  have : IsIntegralClosure (integralClosure R L) R L := integralClosure.isIntegralClosure R L
  have : IsFractionRing (integralClosure R L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension R (FractionRing R) L _
  have : IsIntegrallyClosed (integralClosure R L) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)
  have : IsNoetherianRing R := hR.1
  have : IsNoetherianRing S := MonogenicN1.isNoetherianRing_of_adjoin_singleton x hx
  exact module_finite_integralClosure_of_module_finite_subalgebra x hx (integralClosure R L)
    (isNagataRing_of_quasiFinite hR)

/-- Let `S` be a domain generated by one element over a Nagata domain `R` that it contains. If the
generator is algebraic over `R`, then `S` is N-2. -/
private theorem isJapaneseRing_of_monogenic_algebraic (R S : Type u) [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] (hinj : Function.Injective (algebraMap R S))
    (hR : IsNagataRing R) (x : S) (hx : Algebra.adjoin R ({x} : Set S) = ⊤)
    (halg : ∃ f : Polynomial R, f ≠ 0 ∧ Polynomial.aeval x f = 0) :
    IsJapaneseRing S := by
  obtain ⟨f, hf0, hfx⟩ := halg
  have hJapR : IsJapaneseRing R := hR.isJapaneseRing
  refine { finite := fun L _ _ _ _ _ ↦ ?_ }
  -- The towers `R → S → L` and `R → S → Frac S`.
  let : Algebra R L := ((algebraMap S L).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (FractionRing S) L :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R S L, IsScalarTower.algebraMap_apply R S (FractionRing S),
        ← IsScalarTower.algebraMap_apply S (FractionRing S) L]
  have hinjSL : Function.Injective (algebraMap S L) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) L]
    exact (algebraMap (FractionRing S) L).injective.comp (IsFractionRing.injective S _)
  have hinjRL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R S L]
    exact hinjSL.comp hinj
  have hinjRF : Function.Injective (algebraMap R (FractionRing S)) := by
    rw [IsScalarTower.algebraMap_eq R S (FractionRing S)]
    exact (IsFractionRing.injective S (FractionRing S)).comp hinj
  -- `L` and `Frac S` as extensions of `Frac R`; `Frac S / Frac R` is finite because `x` is
  -- algebraic over `R`, so `L / Frac R` is finite.
  let : Algebra (FractionRing R) L := (IsFractionRing.lift hinjRL).toAlgebra
  have : IsScalarTower R (FractionRing R) L :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap hinjRL r).symm
  exact module_finite_integralClosure_of_adjoin_singleton_eq_top R S hR x hx f hf0 hfx L hinjRF

/-- A domain that is generated by one element over a Nagata domain that it contains is N-2. -/
private theorem isJapaneseRing_of_monogenic (R S : Type u) [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] (hinj : Function.Injective (algebraMap R S))
    (hR : IsNagataRing R) (x : S) (hx : Algebra.adjoin R ({x} : Set S) = ⊤) :
    IsJapaneseRing S := by
  by_cases halg : ∃ f : Polynomial R, f ≠ 0 ∧ Polynomial.aeval x f = 0
  · exact isJapaneseRing_of_monogenic_algebraic R S hinj hR x hx halg
  have hsurj : Function.Surjective (Polynomial.aeval x : Polynomial R →ₐ[R] S) := by
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval R x]
  have hinj' : Function.Injective (Polynomial.aeval x : Polynomial R →ₐ[R] S) := by
    intro f g hfg
    by_contra hne
    exact halg ⟨f - g, sub_ne_zero.2 hne, by rw [map_sub, hfg, sub_self]⟩
  exact IsJapaneseRing.of_ringEquiv
    (RingEquiv.ofBijective (Polynomial.aeval x : Polynomial R →ₐ[R] S).toRingHom ⟨hinj', hsurj⟩)
    ((Polynomial.isN1_and_isJapaneseRing R).2 hR.1 hR.isJapaneseRing)

/-- The Nagata condition passes from `R` to the polynomial ring `R[X]`. -/
private theorem isNagataRing_polynomial (R : Type u) [CommRing R] (hR : IsNagataRing R) :
    IsNagataRing (Polynomial R) := by
  have : IsNoetherianRing R := hR.1
  refine ⟨inferInstance, fun q hq ↦ ?_⟩
  have hpp : (q.comap (Polynomial.C : R →+* Polynomial R)).IsPrime := Ideal.comap_isPrime _ q
  let A := R ⧸ q.comap (Polynomial.C : R →+* Polynomial R)
  let B := Polynomial R ⧸ q
  let alg : Algebra A B :=
    (Ideal.quotientMap q (Polynomial.C : R →+* Polynomial R) le_rfl).toAlgebra
  have hinj : Function.Injective (algebraMap A B) := Ideal.quotientMap_injective
  have halg : ∀ a : R, algebraMap A B (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk q
      (Polynomial.C a) := fun _ ↦ Ideal.quotientMap_mk
  set x : B := Ideal.Quotient.mk q Polynomial.X with hxdef
  have key : ∀ f : Polynomial R, (Ideal.Quotient.mk q f : B) ∈ Algebra.adjoin A ({x} : Set B) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simpa only [map_add] using add_mem hf hg
    | monomial n a =>
        have hmono : (Ideal.Quotient.mk q (Polynomial.monomial n a) : B)
            = algebraMap A B (Ideal.Quotient.mk _ a) * x ^ n := by
          rw [halg, hxdef, ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hmono]
        exact mul_mem (Subalgebra.algebraMap_mem _ _)
          (pow_mem (Algebra.self_mem_adjoin_singleton A x) n)
  refine isJapaneseRing_of_monogenic A B hinj (MonogenicN1.isNagataRing_quotient hR _) x
    (eq_top_iff.2 fun y _ ↦ ?_)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact key f

/-- The Nagata condition passes from `R` to a polynomial ring in finitely many variables. -/
private theorem isNagataRing_mvPolynomial (R : Type u) [CommRing R] (hR : IsNagataRing R) :
    ∀ n : ℕ, IsNagataRing (MvPolynomial (Fin n) R)
  | 0 => MonogenicN1.isNagataRing_of_ringEquiv
      (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv hR
  | n + 1 => MonogenicN1.isNagataRing_of_ringEquiv (MvPolynomial.finSuccEquiv R n).symm.toRingEquiv
      (isNagataRing_polynomial _ (isNagataRing_mvPolynomial R hR n))

/-- An algebra of finite type over a Nagata ring is a Nagata ring. -/
private theorem isNagataRing_of_finiteType (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (hR : IsNagataRing R) : IsNagataRing S := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  exact MonogenicN1.isNagataRing_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (f := (f : MvPolynomial (Fin n) R →+* S)) hf)
    (MonogenicN1.isNagataRing_quotient (isNagataRing_mvPolynomial R hR n) _)

/-- Nagata's theorem. For a ring `R` the following are equivalent: `R` is a Nagata ring; every
`R`-algebra of finite type is a Nagata ring; `R` is universally Japanese and Noetherian. -/
@[stacks 0334,
  ega "IV 7.7.2" "a) <=> b)", ega "IV 10.4.10" "more general"]
theorem _root_.isNagataRing_tfae {R : Type u} [CommRing R] :
    List.TFAE
      [ IsNagataRing R,
        ∀ (S : Type u) [CommRing S] [Algebra R S] [Algebra.FiniteType R S], IsNagataRing S,
        IsUniversallyJapaneseRing R ∧ IsNoetherianRing R ] := by
  tfae_have 1 → 2 := fun hR S _ _ _ ↦ isNagataRing_of_finiteType R S hR
  tfae_have 2 → 1 := fun h ↦ h R
  tfae_have 2 → 3 := fun h ↦ by
    refine ⟨{ japanese := fun S _ _ _ _ ↦ ?_ }, (h R).1⟩
    have : (⊥ : Ideal S).IsPrime := Ideal.isPrime_bot
    exact IsJapaneseRing.of_ringEquiv (RingEquiv.quotientBot S) ((h S).2 ⊥)
  tfae_have 3 → 2 := fun ⟨hUJ, hN⟩ S _ _ _ ↦ by
    have : IsNoetherianRing R := hN
    refine ⟨Algebra.FiniteType.isNoetherianRing R S, fun q hq ↦ ?_⟩
    have : Algebra.FiniteType R (S ⧸ q) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R q) Ideal.Quotient.mk_surjective
    exact hUJ.japanese (S ⧸ q)
  tfae_finish

end DCAG.Nagata.FiniteTypeTFAE
