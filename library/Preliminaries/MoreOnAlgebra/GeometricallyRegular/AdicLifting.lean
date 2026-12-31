/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
import Preliminaries.Topology.Algebra.AdicTopology.QuotientAdic

/-!
# Lifting to complete local rings

## Main results

* `RingHom.FormallySmoothNAdic.exists_isLocalHom_lift`: homomorphisms from an algebra which is
  formally smooth for the topology of the maximal ideal lift from a quotient of a Noetherian
  complete local ring to the ring
* `RingHom.FormallySmoothNAdic.of_max`: formal smoothness for an adic topology in one universe
  implies it in a smaller one
* `AdicCompletion.exists_comp_algebraMap_eq`: a homomorphism to a complete ring extends to the
  completion

## References

* [Stacks Project, Tag 07NI](https://stacks.math.columbia.edu/tag/07NI)
-/

public section

open IsLocalRing

universe t u v w

namespace RingHom.FormallySmoothNAdic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Lifts of homomorphisms from an algebra which is formally smooth for the `n`-adic topology exist
along each surjection with kernel of square zero. -/
theorem exists_lift_of_surjective {φ : R →+* S} {n : Ideal S}
    (h : RingHom.FormallySmoothNAdic.{t} φ n) {B : Type t} {C : Type*} [CommRing B] [CommRing C]
    {π : B →+* C} (hπ : Function.Surjective π) (hsq : RingHom.ker π ^ 2 = ⊥)
    {f : R →+* B} {g : S →+* C} (hcomm : g.comp φ = π.comp f)
    (hker : ∃ m : ℕ, 1 ≤ m ∧ n ^ m ≤ RingHom.ker g) :
    ∃ g' : S →+* B, π.comp g' = g ∧ g'.comp φ = f := by
  let e := π.quotientKerEquivOfSurjective hπ
  obtain ⟨m, hm, hmk⟩ := hker
  obtain ⟨g', hq, hf⟩ := h B (RingHom.ker π) hsq f (e.symm.toRingHom.comp g)
    (by
      rw [RingHom.comp_assoc, hcomm, ← RingHom.comp_assoc]
      exact congrArg (·.comp f) (RingHom.quotientKerEquivOfSurjective_symm_comp hπ))
    ⟨m, hm, fun x hx ↦ (congrArg e.symm (hmk hx)).trans (map_zero _)⟩
  exact ⟨g', RingHom.ext fun x ↦ (congrArg e (RingHom.congr_fun hq x)).trans
    (e.apply_symm_apply _), hf⟩

/-- Formal smoothness for an adic topology does not change under an isomorphism of the source. -/
theorem comp_of_bijective {T : Type*} [CommRing T] {g : S →+* T} {n : Ideal T}
    (hg : RingHom.FormallySmoothNAdic.{t} g n) {f : R →+* S} (hf : Function.Bijective f) :
    RingHom.FormallySmoothNAdic.{t} (g.comp f) n := by
  let e : R ≃+* S := RingEquiv.ofBijective f hf
  intro A _ J hJ α ψ hcomm hk
  have hα : (α.comp e.symm.toRingHom).comp f = α :=
    RingHom.ext fun r ↦ congrArg α (e.symm_apply_apply r)
  obtain ⟨γ, hγ, hγg⟩ := hg A J hJ (α.comp e.symm.toRingHom) ψ
    ((RingHom.cancel_right hf.2).1 (by rw [RingHom.comp_assoc, hcomm, RingHom.comp_assoc, hα])) hk
  exact ⟨γ, hγ, by rw [← RingHom.comp_assoc, hγg, hα]⟩

/-- Formal smoothness for the topology of the maximal ideal does not change under an isomorphism of
local algebras. -/
theorem of_algEquiv {C D : Type*} [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
    [IsLocalRing C] [IsLocalRing D] (e : C ≃ₐ[R] D)
    (h : RingHom.FormallySmoothNAdic.{t} (algebraMap R C) (maximalIdeal C)) :
    RingHom.FormallySmoothNAdic.{t} (algebraMap R D) (maximalIdeal D) := by
  intro E _ J hJ a ψ hcomm ⟨n, hn, hk⟩
  have he : e.toRingHom.comp (algebraMap R C) = algebraMap R D := RingHom.ext e.commutes
  have hk' : maximalIdeal C ^ n ≤ RingHom.ker (ψ.comp e.toRingHom) := fun x hx ↦ hk <| by
    rw [← map_maximalIdeal_of_surjective e.toRingHom e.surjective, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨d, hd, hda⟩ := h E J hJ a (ψ.comp e.toRingHom)
    (by rw [RingHom.comp_assoc, he, hcomm]) ⟨n, hn, hk'⟩
  refine ⟨d.comp e.symm.toRingHom, RingHom.ext fun x ↦ ?_, RingHom.ext fun r ↦ ?_⟩
  · exact (RingHom.congr_fun hd (e.symm x)).trans (congrArg ψ (e.apply_symm_apply x))
  · exact (congrArg d (e.symm.commutes r)).trans (RingHom.congr_fun hda r)

/-- Formal smoothness for an adic topology in one universe implies it in a smaller one. -/
theorem of_max {φ : R →+* S} {n : Ideal S} (h : RingHom.FormallySmoothNAdic.{max t u} φ n) :
    RingHom.FormallySmoothNAdic.{t} φ n := by
  intro T _ J hJ a ψ hcomm hk
  let e : ULift.{u} T ≃+* T := ULift.ringEquiv
  have hker : RingHom.ker ((Ideal.Quotient.mk J).comp e.toRingHom) = J.map e.symm := by
    rw [Ideal.map_symm]
    exact (RingHom.comap_ker _ _).symm.trans (congrArg (Ideal.comap e) Ideal.mk_ker)
  obtain ⟨g, hg, hga⟩ := h.exists_lift_of_surjective
    (π := (Ideal.Quotient.mk J).comp e.toRingHom) (f := e.symm.toRingHom.comp a)
    (Ideal.Quotient.mk_surjective.comp e.surjective)
    (by rw [hker, ← Ideal.map_pow, hJ, Ideal.map_bot]) (hcomm.trans (RingHom.ext fun _ ↦ rfl)) hk
  exact ⟨e.toRingHom.comp g, hg, by rw [RingHom.comp_assoc, hga]; exact RingHom.ext fun _ ↦ rfl⟩

/-- Let `S` be a local `R`-algebra which is formally smooth for the topology of the maximal ideal,
`T` a Noetherian complete local ring, and `J` a proper ideal of `T`.  Then local homomorphisms from
`S` to `T ⧸ J` over `R` lift to `T`. -/
theorem exists_isLocalHom_lift [IsLocalRing S] {T : Type t} [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] [IsAdicComplete (maximalIdeal T) T] {f : R →+* S}
    (h : RingHom.FormallySmoothNAdic.{t} f (maximalIdeal S)) (a : R →+* T) {J : Ideal T}
    [IsLocalRing (T ⧸ J)] (ψ : S →+* T ⧸ J) [IsLocalHom ψ]
    (hc : ψ.comp f = (Ideal.Quotient.mk J).comp a) :
    ∃ b : S →+* T, IsLocalHom b ∧ b.comp f = a ∧ (Ideal.Quotient.mk J).comp b = ψ := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let : TopologicalSpace S := (maximalIdeal S).adicTopology
  have : IsTopologicalRing S := (maximalIdeal S).ringFilterBasis.isTopologicalRing
  have : IsLinearTopology S S := (maximalIdeal S).isLinearTopology
  let : TopologicalSpace T := (maximalIdeal T).adicTopology
  have : IsTopologicalRing T := (maximalIdeal T).ringFilterBasis.isTopologicalRing
  have hT : IsAdic (maximalIdeal (T ⧸ J)) := by
    rw [← map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := J))]
    exact isAdic_map_quotient_mk (maximalIdeal T) J rfl
  have hJ : IsClosed (J : Set T) := by
    have : T2Space (T ⧸ J) := hT.isHausdorff_iff.mp inferInstance
    have hmk : Continuous (Ideal.Quotient.mk J) := continuous_quot_mk
    have h := (isClosed_singleton (x := (0 : T ⧸ J))).preimage hmk
    rwa [show (Ideal.Quotient.mk J) ⁻¹' {0} = J from
      Set.ext fun _ ↦ Ideal.Quotient.eq_zero_iff_mem] at h
  have hψ : Continuous ψ := by
    refine (congrArg (fun t ↦ @Continuous S (T ⧸ J) _ t ψ) hT).mpr
      ((RingHom.continuous_adic_iff _ _ _).mpr ⟨1, le_rfl, fun x hx ↦ ?_⟩)
    exact map_nonunit ψ x (by simpa using hx)
  obtain ⟨b, _, hb, hbψ⟩ := exists_continuous_lift_of_isFormallySmooth_of_isAdic
    f (maximalIdeal S) rfl ((isFormallySmooth_iff_formallySmoothNAdic f _ rfl).mpr h)
    (maximalIdeal T) rfl J hJ 1 le_rfl
    (by simpa using le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp inferInstance))
    a continuous_of_discreteTopology ψ hψ hc
  have : IsLocalHom ((Ideal.Quotient.mk J).comp b) := hbψ.symm ▸ inferInstance
  exact ⟨b, isLocalHom_of_comp b (Ideal.Quotient.mk J), hb, hbψ⟩

end RingHom.FormallySmoothNAdic

/-- A local ring which is a quotient of a Noetherian complete local ring is complete. -/
theorem isAdicComplete_maximalIdeal_of_surjective {R S : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) (hf : Function.Surjective f) : IsAdicComplete (maximalIdeal S) S := by
  let := f.toAlgebra
  have := isNoetherianRing_of_surjective R S f hf
  have : IsPrecomplete (maximalIdeal S) S := by
    rw [← map_maximalIdeal_of_surjective f hf]
    refine (IsPrecomplete.map_algebraMap_iff (S := S)).mpr
      (AdicCompletion.of_surjective_iff.mp fun y ↦ ?_)
    obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective (maximalIdeal R)
      (f := Algebra.linearMap R S) hf y
    obtain ⟨m, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R x
    exact ⟨f m, (AdicCompletion.map_of _ (Algebra.linearMap R S) m).symm⟩
  exact ⟨⟩

/-- A homomorphism `f : R → S` to a `J`-adically complete ring extends to the `I`-adic completion of
`R` if `f` maps `I` into `J`. -/
theorem AdicCompletion.exists_comp_algebraMap_eq {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) [IsAdicComplete J S] (f : R →+* S) (hf : I ≤ J.comap f) :
    ∃ q : AdicCompletion I R →+* S, q.comp (algebraMap R (AdicCompletion I R)) = f := by
  let q (n : ℕ) : AdicCompletion I R →+* S ⧸ J ^ n :=
    (Ideal.quotientMap (J ^ n) f (by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact pow_le_pow_left' (Ideal.map_le_iff_le_comap.mpr hf) n)).comp
      (AdicCompletion.evalₐ I n).toRingHom
  have hq {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (q n) = q m := by
    refine RingHom.ext fun z ↦ ?_
    induction z using AdicCompletion.induction_on with
    | h x =>
      have hx : x m - x n ∈ I ^ m := by
        simpa [SModEq.sub_mem] using x.property hmn
      have h : f (x n) - f (x m) ∈ J ^ m := by
        rw [← map_sub, ← neg_mem_iff, ← map_neg, neg_sub, ← Ideal.mem_comap]
        refine Ideal.map_le_iff_le_comap.mp ?_ hx
        rw [Ideal.map_pow]
        exact pow_le_pow_left' (Ideal.map_le_iff_le_comap.mpr hf) m
      simpa [q] using Ideal.Quotient.eq.mpr h
  refine ⟨IsAdicComplete.liftRingHom J q hq, DFunLike.coe_injective (IsHausdorff.funext' J ?_)⟩
  refine fun n r ↦ (IsAdicComplete.mk_liftRingHom J q hq n _).trans ?_
  simp [q]
