/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/NormalFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent

/-!
# Normality along a flat ring map with normal fibres

## Main results

* `isNormalRing_of_flat_of_isNormalRing_fiber`: for a flat map `R → S` of Noetherian rings, `S` is
  normal if `R` and all fibre rings `κ(𝔭) ⊗[R] S` are.

## References

* [Stacks Project, Tag 031S](https://stacks.math.columbia.edu/tag/031S)
* [Stacks Project, Tag 0339](https://stacks.math.columbia.edu/tag/0339)
* [Stacks Project, Tag 033A](https://stacks.math.columbia.edu/tag/033A)
* [Stacks Project, Tag 0C22](https://stacks.math.columbia.edu/tag/0C22)
-/

@[expose] public section

universe u v

namespace DCAG.Flatness.NormalFibreAscent

open Algebra TensorProduct

/-! ### The fibre ring -/

section Fiber

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The fibre ring of a Noetherian ring is Noetherian: it is a quotient of a localization. -/
theorem isNoetherianRing_fiber {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing S] (p : Ideal R) [p.IsPrime] : IsNoetherianRing (p.Fiber S) := by
  have : IsNoetherianRing (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) :=
    inferInstance
  exact isNoetherianRing_of_ringEquiv _ (Ideal.Fiber.algEquivQuotient p).toRingEquiv.symm

end Fiber

/-- The localization of the fibre ring `κ(𝔭) ⊗_R S` at a prime `Q` contracting to `𝔮 ⊆ S` is the
closed fibre `S_𝔮 / 𝔭 S_𝔮`. -/
theorem nonempty_ringEquiv_localization_fiber {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime]
    (q : Ideal S) [q.IsPrime] (hq : Q.comap (includeRight : S →ₐ[R] p.Fiber S) = q) :
    Nonempty (Localization.AtPrime Q ≃+*
      Localization.AtPrime q ⧸
        Ideal.map (algebraMap S (Localization.AtPrime q)) (Ideal.map (algebraMap R S) p)) := by
  subst hq
  exact ⟨(Ideal.Fiber.algEquivAux₂ p Q).toRingEquiv⟩

/-! ### Serre's condition `(R_k)` for flat ring maps -/

/-- Primes with isomorphic local rings have the same height. -/
private theorem height_eq_of_ringEquiv {A B A' B' : Type*} [CommRing A] [CommRing B] [CommRing A']
    [CommRing B'] [Algebra A A'] [Algebra B B'] (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    [IsLocalization.AtPrime A' P] [IsLocalization.AtPrime B' Q] (e : A' ≃+* B') :
    P.height = Q.height := by
  have h := ringKrullDim_eq_of_ringEquiv e
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P,
    IsLocalization.AtPrime.ringKrullDim_eq_height Q] at h
  exact_mod_cast h

/-- For an ideal `I ⊆ 𝔮`, the quotient `S_𝔮 ⧸ IS_𝔮` is the localization of `S ⧸ I` at `𝔮 ⧸ I`. -/
private theorem isLocalization_atPrime_quotient {S : Type*} [CommRing S] (q : Ideal S) [q.IsPrime]
    {I : Ideal S} (hI : I ≤ q) [(q.map (Ideal.Quotient.mk I)).IsPrime] :
    IsLocalization.AtPrime (Localization.AtPrime q ⧸ I.map (algebraMap S (Localization.AtPrime q)))
      (q.map (Ideal.Quotient.mk I)) := by
  have : (q.map (Ideal.Quotient.mk I)).LiesOver q := by
    refine ⟨?_⟩
    rw [Ideal.under_def, Ideal.Quotient.algebraMap_eq, Ideal.comap_map_quotientMk,
      sup_eq_right.mpr hI]
  rw [IsLocalization.AtPrime, ← Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective _ q
    Ideal.Quotient.mk_surjective]
  infer_instance

/-- Under `(R_k)` for the fibre rings, the closed fibre `S_𝔮/𝔭S_𝔮` over `𝔭 = φ^{-1}(𝔮)` is regular
when `𝔮/𝔭S` has height `≤ k`. -/
private theorem isRegularLocalRing_closedFibre_of_fiber {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] {k : ℕ}
    (hfib : ∀ (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime],
      Q.height ≤ (k : ℕ∞) → IsRegularLocalRing (Localization.AtPrime Q))
    (q : Ideal S) [q.IsPrime]
    (hfk : (Ideal.map (Ideal.Quotient.mk
      (Ideal.map (algebraMap R S) (q.comap (algebraMap R S)))) q).height ≤ (k : ℕ∞)) :
    IsRegularLocalRing
      ((Localization.AtPrime q) ⧸
        Ideal.map (algebraMap S (Localization.AtPrime q))
          (Ideal.map (algebraMap R S) (q.comap (algebraMap R S)))) := by
  set p : Ideal R := q.comap (algebraMap R S)
  have : q.LiesOver p := ⟨rfl⟩
  have hq : q ∈ p.primesOver S := ⟨‹_›, ‹q.LiesOver p›⟩
  let P : PrimeSpectrum (p.Fiber S) := PrimeSpectrum.primesOverOrderIsoFiber R S p ⟨q, hq⟩
  have : P.asIdeal.IsPrime := P.isPrime
  have hP : P.asIdeal.comap (includeRight : S →ₐ[R] p.Fiber S) = q := by
    refine SetLike.ext' ?_
    rw [Ideal.coe_comap,
      ← PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply_coe (R := R) (S := S) (p := p) P]
    exact congrArg (fun x : p.primesOver S ↦ ((x : Ideal S) : Set S))
      ((PrimeSpectrum.primesOverOrderIsoFiber R S p).symm_apply_apply ⟨q, hq⟩)
  obtain ⟨e⟩ := nonempty_ringEquiv_localization_fiber p P.asIdeal q hP
  have hpq : p.map (algebraMap R S) ≤ q := Ideal.map_comap_le
  have : (q.map (Ideal.Quotient.mk (p.map (algebraMap R S)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have := isLocalization_atPrime_quotient q hpq
  exact (hfib p P.asIdeal ((height_eq_of_ringEquiv _ _ e).trans_le hfk)).of_ringEquiv e

/-- Let `R → S` be flat and `𝔭 = φ^{-1}(𝔮)`. If `R_𝔭` and the closed fibre `S_𝔮/𝔭S_𝔮` are regular,
then so is `S_𝔮`. -/
private theorem isRegularLocalRing_atPrime_of_regular_closedFibre {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S] (q : Ideal S) [q.IsPrime]
    (hRp : IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap R S))))
    (hClosedFibreReg : IsRegularLocalRing
      ((Localization.AtPrime q) ⧸
        Ideal.map (algebraMap S (Localization.AtPrime q))
          (Ideal.map (algebraMap R S) (q.comap (algebraMap R S))))) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  set p : Ideal R := q.comap (algebraMap R S) with hp
  let algRpSq : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (Localization.localRingHom p q (algebraMap R S) hp).toAlgebra
  have hAM : algebraMap (Localization.AtPrime p) (Localization.AtPrime q)
      = Localization.localRingHom p q (algebraMap R S) hp := rfl
  have hST : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [hAM, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  have hFlat : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    inferInstance
  have hLocalHom : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    rw [hAM]
    infer_instance
  have hST2 : IsScalarTower R S (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have hidealeq :
      Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))
        (IsLocalRing.maximalIdeal (Localization.AtPrime p))
      = Ideal.map (algebraMap S (Localization.AtPrime q)) (Ideal.map (algebraMap R S) p) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq R (Localization.AtPrime p) (Localization.AtPrime q),
      IsScalarTower.algebraMap_eq R S (Localization.AtPrime q),
      ← Ideal.map_map]
  rw [← hidealeq] at hClosedFibreReg
  exact isRegularLocalRing_of_flat_of_regular_closedFibre
    (Localization.AtPrime p) (Localization.AtPrime q) hRp hClosedFibreReg

/-- Stacks Tag 033A, in the form needed here: let `R → S` be a flat ring map of Noetherian rings and
`k ≥ 0`. If every fibre ring `κ(𝔭) ⊗_R S` has property `(R_k)` and `R` has `(R_k)`, then `S` has
`(R_k)`. -/
private theorem isRegularLocalRing_atPrime_of_flat_of_fiber {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S] {k : ℕ}
    (hfib : ∀ (p : Ideal R) [p.IsPrime] (Q : Ideal (p.Fiber S)) [Q.IsPrime],
      Q.height ≤ (k : ℕ∞) → IsRegularLocalRing (Localization.AtPrime Q))
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      p.height ≤ (k : ℕ∞) → IsRegularLocalRing (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] (hq : q.height ≤ (k : ℕ∞)) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  set p : Ideal R := q.comap (algebraMap R S)
  have : p.IsPrime := inferInstance
  have : q.LiesOver p := ⟨rfl⟩
  have hform := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q
  exact isRegularLocalRing_atPrime_of_regular_closedFibre q (hR p (hq.trans' (hform ▸ le_self_add)))
    (isRegularLocalRing_closedFibre_of_fiber hfib q (hq.trans' (hform ▸ le_add_self)))

/-! ### The main statement -/

/-- Serre's criterion for normality (Lemma 031S) read through the library's `IsNormalRing`: that
predicate is by definition the "every localization at a prime is an integrally closed domain"
condition which 031S writes out, so this is 031S itself. See also [SGA, 2 XI 3.11]. -/
private theorem isNormalRing_iff_isRegularLocalRing_and_min_two_le_depth
    {A : Type*} [CommRing A] [IsNoetherianRing A] :
    IsNormalRing A ↔
      (∀ (p : Ideal A) [p.IsPrime], p.height ≤ 1 →
          IsRegularLocalRing (Localization.AtPrime p)) ∧
        ∀ (p : Ideal A) [p.IsPrime],
          min 2 (ringKrullDim (Localization.AtPrime p)) ≤
            (Module.depth (Localization.AtPrime p)
              (IsLocalRing.maximalIdeal (Localization.AtPrime p))
              (Localization.AtPrime p) : WithBot ℕ∞) :=
  isNormalRing_iff.trans
    isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth

/-- Let `R → S` be a flat ring map of Noetherian rings. If `R` is a normal ring and every fibre ring
`κ(𝔭) ⊗_R S` is a normal ring, then `S` is a normal ring. See also [EGA, IV 6.5.4]. -/
@[stacks 0C22]
theorem _root_.isNormalRing_of_flat_of_isNormalRing_fiber {R : Type u} {S : Type v}
    [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    (hR : IsNormalRing R) (hfibre : ∀ (p : Ideal R) [p.IsPrime], IsNormalRing (p.Fiber S)) :
    IsNormalRing S := by
  obtain ⟨hR1, hR2⟩ := isNormalRing_iff_isRegularLocalRing_and_min_two_le_depth.mp hR
  have hfib (p : Ideal R) [p.IsPrime] :=
    have := isNoetherianRing_fiber (S := S) p
    isNormalRing_iff_isRegularLocalRing_and_min_two_le_depth.mp (hfibre p)
  refine isNormalRing_iff_isRegularLocalRing_and_min_two_le_depth.mpr
    ⟨fun q _ hq ↦ ?_, fun q _ ↦ ?_⟩
  · -- `(R_1)` for `S`, by Lemma 033A at `k = 1`.
    refine isRegularLocalRing_atPrime_of_flat_of_fiber (k := 1) (fun p _ Q _ hQ ↦ ?_)
      (fun p _ hp ↦ hR1 p (by simpa using hp)) q (by simpa using hq)
    exact (hfib p).1 Q (by simpa using hQ)
  · -- `(S_2)` for `S`, by Lemma 0339 at `k = 2`.
    simpa using min_le_depth_atPrime_of_flat (R := R) (S := S) (k := 2)
      (fun p _ Q _ ↦ by simpa using (hfib p).2 Q)
      (fun p _ ↦ by simpa using hR2 p) q

end DCAG.Flatness.NormalFibreAscent
