/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/NormalFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
import Preliminaries.Tags.EgaSgaAttribute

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

@[expose] public section

namespace DCAG.Flatness.NormalFibreAscent

open Algebra TensorProduct

/-! ### Regularity ascent along a flat local homomorphism -/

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

/-! ### Serre's condition `(R_k)` ascends along a flat ring map (Stacks 033A) -/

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
  classical
  set p : Ideal R := q.comap (algebraMap R S)
  have : p.IsPrime := inferInstance
  have : q.LiesOver p := ⟨rfl⟩
  have hq_mem : q ∈ p.primesOver S := ⟨‹_›, ‹q.LiesOver p›⟩
  set P : PrimeSpectrum (p.Fiber S) :=
    PrimeSpectrum.primesOverOrderIsoFiber R S p ⟨q, hq_mem⟩ with hP_def
  have : P.asIdeal.IsPrime := P.isPrime
  have hrq : P.asIdeal.comap (includeRight : S →ₐ[R] p.Fiber S) = q := by
    refine SetLike.ext' ?_
    rw [Ideal.coe_comap,
      ← PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply_coe (R := R) (S := S) (p := p) P]
    exact congrArg (fun (x : p.primesOver S) => ((x : Ideal S) : Set S))
      ((PrimeSpectrum.primesOverOrderIsoFiber R S p).symm_apply_apply ⟨q, hq_mem⟩)
  obtain ⟨hiso⟩ := nonempty_ringEquiv_localization_fiber p P.asIdeal q hrq
  set pS : Ideal S := Ideal.map (algebraMap R S) p with hpS_def
  have hpSq : pS ≤ q := by
    rw [hpS_def, Ideal.map_le_iff_le_comap]
  set qbar : Ideal (S ⧸ pS) := Ideal.map (Ideal.Quotient.mk pS) q with hqbar_def
  have hqbar_prime : qbar.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have : IsLocalization (algebraMapSubmonoid (S ⧸ pS) q.primeCompl)
      ((Localization.AtPrime q) ⧸ pS.map (algebraMap S (Localization.AtPrime q))) :=
    IsLocalization.instQuotientIdealAlgebraMapSubmonoidMapRingHomAlgebraMap
      q.primeCompl (Localization.AtPrime q) pS
  have hqbar_lo : qbar.LiesOver q := by
    refine ⟨?_⟩
    rw [hqbar_def, Ideal.under_def, Ideal.Quotient.algebraMap_eq,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact (sup_eq_left.mpr hpSq).symm
  have hsubmonoid : algebraMapSubmonoid (S ⧸ pS) q.primeCompl = qbar.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective qbar q
      Ideal.Quotient.mk_surjective
  have : IsLocalization.AtPrime
      ((Localization.AtPrime q) ⧸ pS.map (algebraMap S (Localization.AtPrime q))) qbar := by
    rw [IsLocalization.AtPrime, ← hsubmonoid]
    infer_instance
  have hheight : P.asIdeal.height ≤ (k : ℕ∞) := by
    have h1 : (ringKrullDim (Localization.AtPrime P.asIdeal) : WithBot ℕ∞)
        = (P.asIdeal.height : ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (Localization.AtPrime P.asIdeal)
    have h2 : ringKrullDim (Localization.AtPrime P.asIdeal)
        = ringKrullDim ((Localization.AtPrime q) ⧸
            pS.map (algebraMap S (Localization.AtPrime q))) :=
      ringKrullDim_eq_of_ringEquiv hiso
    have h3 : (ringKrullDim ((Localization.AtPrime q) ⧸
          pS.map (algebraMap S (Localization.AtPrime q))) : WithBot ℕ∞)
        = (qbar.height : ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height qbar _
    have heq : (P.asIdeal.height : WithBot ℕ∞) = (qbar.height : ℕ∞) := by
      rw [← h1, h2, h3]
    have hcast : (P.asIdeal.height : ℕ∞) = qbar.height := by exact_mod_cast heq
    exact hcast ▸ hfk
  exact (hfib p P.asIdeal hheight).of_ringEquiv hiso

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
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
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

/-- **Stacks Tag 033A**, in the form needed here: let `R → S` be a flat ring map of Noetherian
rings and `k ≥ 0`. If every fibre ring `κ(𝔭) ⊗_R S` has property `(R_k)` and `R` has `(R_k)`,
then `S` has `(R_k)`. -/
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
condition which 031S writes out, so this is 031S itself. -/
@[sga "2 XI 3.11" "more general"]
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

/-- **Stacks Tag 0C22.** Let `R → S` be a flat ring map of Noetherian rings. If `R` is a normal
ring and every fibre ring `κ(𝔭) ⊗_R S` is a normal ring, then `S` is a normal ring. -/
@[stacks 0C22 "The ring map is an `Algebra R S` instance with `Module.Flat R S`, and the fibre \
  ring `S ⊗_R κ(𝔭)` is Mathlib's `Ideal.Fiber 𝔭 S`, as in the companion statements 0C21 and 0339. \
  Normality is the library's `IsNormalRing` (Definition 00GV), definitionally the `IsDomain` plus \
  `IsIntegrallyClosed` condition on `Localization.AtPrime 𝔮` that tags 030C(1), 031S and 033G \
  write out, and the fibre hypothesis is normality, not geometric normality. Mathlib has neither \
  a normal-ring predicate nor this ascent.", ega "IV 6.5.4"
    "(ii), affine case"]
public theorem _root_.isNormalRing_of_flat_of_isNormalRing_fiber {R : Type u} {S : Type v}
    [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    (hR : IsNormalRing R) (hfibre : ∀ (p : Ideal R) [p.IsPrime], IsNormalRing (p.Fiber S)) :
    IsNormalRing S := by
  obtain ⟨hR1, hR2⟩ := isNormalRing_iff_isRegularLocalRing_and_min_two_le_depth.mp hR
  have hfib (p : Ideal R) [p.IsPrime] :=
    have := isNoetherianRing_fiber (S := S) p
    isNormalRing_iff_isRegularLocalRing_and_min_two_le_depth.mp (hfibre p)
  refine isNormalRing_iff_isRegularLocalRing_and_min_two_le_depth.mpr
    ⟨fun q _ hq => ?_, fun q _ => ?_⟩
  · -- `(R_1)` for `S`, by Lemma 033A at `k = 1`.
    refine isRegularLocalRing_atPrime_of_flat_of_fiber (k := 1) (fun p _ Q _ hQ => ?_)
      (fun p _ hp => hR1 p (by simpa using hp)) q (by simpa using hq)
    exact (hfib p).1 Q (by simpa using hQ)
  · -- `(S_2)` for `S`, by Lemma 0339 at `k = 2`.
    simpa using min_le_depth_atPrime_of_flat (R := R) (S := S) (k := 2)
      (fun p _ Q _ => by simpa using (hfib p).2 Q)
      (fun p _ => by simpa using hR2 p) q

end DCAG.Flatness.NormalFibreAscent

end

@[expose] public section

end
