/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/KrullDimension/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.KrullDimension.IntegralExtension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ENatToNat

public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Codimension

/-!
# Dimension and extension of the base field

Let `K/k` be a field extension and `S` a `k`-algebra of finite type.

## Main results

* `Algebra.IsPushout.ringKrullDim_eq`: `K ⊗[k] S` and `S` have the same dimension.
* `Algebra.IsPushout.topologicalKrullDimAt_comap_eq`: the local dimensions at a point of
  `Spec (K ⊗[k] S)` and at its image in `Spec S` agree.

## References

* [Stacks Project, Tag 00P1](https://stacks.math.columbia.edu/tag/00P1)
* [Stacks Project, Tag 00P2](https://stacks.math.columbia.edu/tag/00P2)
* [Stacks Project, Tag 00P3](https://stacks.math.columbia.edu/tag/00P3)
* [Stacks Project, Tag 00P4](https://stacks.math.columbia.edu/tag/00P4)
-/

@[expose] public section

section

namespace DCAG.KrullDimension.FieldBaseChange

open MvPolynomial

section IsPushout

variable (R S R' S' : Type*) [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S]
  [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S'] [IsScalarTower R S S']
  [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']

/-- Flatness ascends along a base change: if `S' = S ⊗[R] R'` and `R'` is flat over `R`, then
`S'` is flat over `S`. -/
private theorem flat_of_isPushout [Module.Flat R R'] : Module.Flat S S' :=
  Module.Flat.isBaseChange R S R' S' Algebra.IsPushout.out

/-- Injectivity ascends along a flat base change: if `S' = S ⊗[R] R'` with `R → R'` injective
and `S` flat over `R`, then `S → S'` is injective. -/
private theorem faithfulSMul_of_isPushout [Module.Flat R S] [FaithfulSMul R R'] :
    FaithfulSMul S S' :=
  (faithfulSMul_iff_algebraMap_injective ..).mpr fun a b hab ↦
    Algebra.TensorProduct.includeLeft_injective (S := R)
        (FaithfulSMul.algebraMap_injective R R') <| by
      simpa using congrArg (Algebra.IsPushout.equiv R S R' S').symm hab

/-- Krull dimension is unchanged by a flat base change of an injective integral ring map: if
`S' = S ⊗[R] R'` with `R → R'` injective and integral and `S` flat over `R`, then `S` and `S'`
have the same Krull dimension. -/
private theorem ringKrullDim_eq_of_isPushout [Module.Flat R S] [FaithfulSMul R R']
    [Algebra.IsIntegral R R'] :
    ringKrullDim S = ringKrullDim S' :=
  have : Algebra.IsIntegral S S' :=
    Algebra.IsPushout.isIntegral' (R := R) (A := S) (S := R') (SA := S')
  have : FaithfulSMul S S' := faithfulSMul_of_isPushout R S R' S'
  Algebra.IsIntegral.ringKrullDim_eq S S'

end IsPushout

private theorem ringKrullDim_eq_natCard_of_aeval_injective_finite_aux {σ : Type*} [Finite σ]
    (k K S : Type*) {T : Type*} [CommRing k] [Field K] [CommRing S] [CommRing T] [Algebra k K]
    [Algebra S T] [Module.Flat k K] [Algebra (MvPolynomial σ k) S] [Algebra (MvPolynomial σ K) T]
    [Algebra (MvPolynomial σ k) T] [IsScalarTower (MvPolynomial σ k) S T]
    [Algebra.IsIntegral (MvPolynomial σ k) S] [FaithfulSMul (MvPolynomial σ k) S] :
    let _ : Algebra (MvPolynomial σ k) (MvPolynomial σ K) := algebraMvPolynomial
    ∀ [IsScalarTower (MvPolynomial σ k) (MvPolynomial σ K) T]
      [Algebra.IsPushout (MvPolynomial σ k) (MvPolynomial σ K) S T],
    ringKrullDim T = ↑(Nat.card σ) := by
  intro _ _ _
  have : Module.Flat (MvPolynomial σ k) (MvPolynomial σ K) :=
    flat_of_isPushout k (MvPolynomial σ k) K (MvPolynomial σ K)
  rw [← ringKrullDim_eq_of_isPushout (MvPolynomial σ k) (MvPolynomial σ K) S T,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_natCard]
  rfl

/-- Let `K` be a field, flat over a commutative ring `k`, let `S` be a `k`-algebra and let
`T = K ⊗_k S` be its base change. If finitely many elements `y : σ → S` normalize `S`, that is, the
`k`-algebra map `k[X_i : i ∈ σ] → S`, `X_i ↦ y i`, is injective and makes `S` a finite module, then
`T` has Krull dimension the number of variables. -/
private theorem ringKrullDim_eq_natCard_of_aeval_injective_finite {σ : Type*} [Finite σ]
    (k K S T : Type*) [CommRing k] [Field K] [CommRing S] [CommRing T] [Algebra k K] [Algebra k S]
    [Algebra k T] [Algebra K T] [Algebra S T] [IsScalarTower k K T] [IsScalarTower k S T]
    [Algebra.IsPushout k K S T] [Module.Flat k K] {y : σ → S}
    (hinj : Function.Injective (aeval y : MvPolynomial σ k →ₐ[k] S))
    (hfin : (aeval y : MvPolynomial σ k →ₐ[k] S).Finite) :
    ringKrullDim T = Nat.card σ := by
  -- the normalization of `S` and its base change to `K`, as algebra structures
  let _ : Algebra (MvPolynomial σ k) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  let _ : Algebra (MvPolynomial σ k) S := (aeval y : MvPolynomial σ k →ₐ[k] S).toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial σ K) T :=
    (aeval fun i ↦ algebraMap S T (y i) : MvPolynomial σ K →ₐ[K] T).toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial σ k) T :=
    ((algebraMap (MvPolynomial σ K) T).comp
      (algebraMap (MvPolynomial σ k) (MvPolynomial σ K))).toAlgebra
  have : IsScalarTower (MvPolynomial σ k) (MvPolynomial σ K) T := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (MvPolynomial σ K) T :=
    .of_algebraMap_eq fun a ↦ by simp [RingHom.algebraMap_toAlgebra]
  have : IsScalarTower k (MvPolynomial σ K) T :=
    .of_algebraMap_eq fun a ↦ by
      simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
  -- the two ways round the square `k[X_i] → S → T`, `k[X_i] → K[X_i] → T` agree
  have : IsScalarTower (MvPolynomial σ k) S T := .of_algebraMap_eq fun x ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact (aeval_map_algebraMap K _ x).trans (aeval_algebraMap_apply (B := T) y x)
  -- so the right-hand square of `k → k[X_i] → S`, `K → K[X_i] → T` is again a pushout square
  have : Algebra.IsPushout (MvPolynomial σ k) (MvPolynomial σ K) S T :=
    .symm ((Algebra.IsPushout.comp_iff k (MvPolynomial σ k) K (MvPolynomial σ K)).mp
      (Algebra.IsPushout.symm ‹Algebra.IsPushout k K S T›))
  have : Module.Finite (MvPolynomial σ k) S := hfin
  have : Algebra.IsIntegral (MvPolynomial σ k) S := .of_finite _ _
  have : FaithfulSMul (MvPolynomial σ k) S :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr
      (by simpa [RingHom.algebraMap_toAlgebra] using hinj)
  exact ringKrullDim_eq_natCard_of_aeval_injective_finite_aux k K S

/-- **Stacks 00P3.** Let `k` be a field, let `S` be a `k`-algebra of finite type and let `K/k` be a
field extension. Then `S` and its base change `T = K ⊗_k S` have the same Krull dimension. -/
@[stacks 00P3]
theorem _root_.Algebra.IsPushout.ringKrullDim_eq (k K S T : Type*) [Field k] [Field K]
    [CommRing S] [CommRing T] [Algebra k K] [Algebra k S] [Algebra k T] [Algebra K T]
    [Algebra S T] [IsScalarTower k K T] [IsScalarTower k S T] [Algebra.IsPushout k K S T]
    [Algebra.FiniteType k S] :
    ringKrullDim S = ringKrullDim T := by
  rcases subsingleton_or_nontrivial S with _ | _
  · have := Module.subsingleton S T
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k S).FG)
  obtain ⟨r, y, -, hinj, hfin, hdim⟩ :=
    exists_finite_inj_aeval_ringKrullDim_eq_of_adjoin_eq_top k (s := (s : Set S))
      s.finite_toSet hs
  rw [hdim, ringKrullDim_eq_natCard_of_aeval_injective_finite k K S T hinj hfin]
  simp

end DCAG.KrullDimension.FieldBaseChange

end

namespace DCAG.KrullDimension.LocalBaseChange

open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A finite summand cancels in `WithBot ℕ∞`. -/
lemma add_right_cancel_coe {x y : WithBot ℕ∞} {c : ℕ∞} (hc : c ≠ ⊤)
    (h : x + (c : WithBot ℕ∞) = y + (c : WithBot ℕ∞)) : x = y := by
  lift c to ℕ using hc
  exact ENat.WithBot.add_natCast_cancel.mp h

/-- For a domain of finite type over a field, the dimension at a point is the Krull dimension:
`Spec` is irreducible and all its maximal chains of primes have the same length. -/
private lemma topologicalKrullDimAt_eq_ringKrullDim (k : Type*) [Field k] (A : Type*) [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (x : PrimeSpectrum A) :
    topologicalKrullDimAt (PrimeSpectrum A) x = ringKrullDim A := by
  have key : ∀ m : Ideal A, m.IsMaximal → (m.height : WithBot ℕ∞) = ringKrullDim A :=
    fun m _ ↦ ((Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim
      k A).1 m).symm
  rw [(PrimeSpectrum.topologicalKrullDimAt_eq_iSup_irreducibleComponents_and_eq_iInf_height k x).2]
  obtain ⟨m, hm, hle⟩ := x.asIdeal.exists_le_maximal x.isPrime.ne_top
  exact le_antisymm ((iInf₂_le m ⟨hm, hle⟩).trans (key m hm).le)
    (le_iInf₂ fun n hn ↦ (key n hn.1).ge)

/-- A base change of a field extension is flat: if `k → K`, `k → A`, `A → B` is a pushout square
of `k`-algebras with `k` a field, then `B` is a flat `A`-algebra. -/
private lemma flat_of_isPushout (k : Type*) [Field k] (K : Type*) [CommRing K] [Algebra k K]
    (A B : Type*) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra K B]
    [Algebra A B] [IsScalarTower k K B] [IsScalarTower k A B] [Algebra.IsPushout k K A B] :
    Module.Flat A B :=
  have h : Algebra.IsPushout k A K B := Algebra.IsPushout.symm ‹_›
  Module.Flat.isBaseChange (h := h.out)

/-- Two vertical arrows of a commuting square of rings have the same fibre ideals. Let
`u : P → P_K`, `v : S → T`, `φ : P ↠ S` and `ψ : P_K ↠ T` commute, with `φ` and `ψ` surjective
and `ker ψ` generated by `ker φ`. Then for every ideal `J` of `S` the extension `J·T` pulls back
along `ψ` to the extension `φ⁻¹(J)·P_K`; together with `height_map_quotient_comap_eq` this says
that `T ⧸ J·T` and `P_K ⧸ φ⁻¹(J)·P_K` are the same fibre ring. -/
private lemma comap_map_eq_map_comap_of_ker_eq_map {P PK S T : Type*} [CommRing P] [CommRing PK]
    [CommRing S] [CommRing T] {u : P →+* PK} {v : S →+* T} {φ : P →+* S} {ψ : PK →+* T}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (hsq : ψ.comp u = v.comp φ)
    (hker : RingHom.ker ψ = (RingHom.ker φ).map u) (J : Ideal S) :
    (J.map v).comap ψ = (J.comap φ).map u := by
  have h : ((J.comap φ).map u).map ψ = J.map v := by
    rw [Ideal.map_map, hsq, ← Ideal.map_map, Ideal.map_comap_of_surjective φ hφ]
  rw [← h, Ideal.comap_map_of_surjective ψ hψ, ← RingHom.ker_eq_comap_bot, hker, ← Ideal.map_sup,
    sup_eq_left.mpr (Ideal.comap_mono bot_le)]

/-- Let `A → B` be surjective, `I` an ideal of `B` with preimage `J`, and `𝔮` a prime of `B` with
preimage `𝔭`. Then `𝔮/I` and `𝔭/J` have the same height. -/
private lemma height_map_quotient_comap_eq {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (J Q : Ideal B) :
    ((Q.comap f).map (Ideal.Quotient.mk (J.comap f))).height
      = (Q.map (Ideal.Quotient.mk J)).height := by
  have hkerg : RingHom.ker ((Ideal.Quotient.mk J).comp f) = J.comap f := by
    ext a
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  let e : (A ⧸ J.comap f) ≃+* (B ⧸ J) := (Ideal.quotEquivOfEq hkerg.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hf))
  have hmap : Ideal.map (e : (A ⧸ J.comap f) →+* (B ⧸ J))
      ((Q.comap f).map (Ideal.Quotient.mk (J.comap f))) = Q.map (Ideal.Quotient.mk J) := by
    rw [Ideal.map_map,
      show (e : (A ⧸ J.comap f) →+* (B ⧸ J)).comp (Ideal.Quotient.mk (J.comap f))
        = (Ideal.Quotient.mk J).comp f from rfl,
      ← Ideal.map_map, Ideal.map_comap_of_surjective f hf]
  exact (RingEquiv.height_map e _).symm.trans (congrArg Ideal.height hmap)

private theorem topologicalKrullDimAt_comap_eq_of_presentation_aux {k K S T P PK : Type*} [Field k]
    [Field K] [CommRing S] [CommRing T] [CommRing P] [CommRing PK] [Algebra k S] [Algebra K T]
    [Algebra S T] [Algebra k P] [Algebra K PK] [Algebra P PK] [Algebra.FiniteType k P]
    [Algebra.FiniteType K PK] [IsDomain P] [IsDomain PK] (hdim : ringKrullDim P = ringKrullDim PK)
    {φ : P →ₐ[k] S} (hφ : Function.Surjective φ) {ψ : PK →ₐ[K] T} (hψ : Function.Surjective ψ)
    (hsq : ψ.toRingHom.comp (algebraMap P PK) = (algebraMap S T).comp φ.toRingHom)
    (hker : RingHom.ker ψ.toRingHom = (RingHom.ker φ.toRingHom).map (algebraMap P PK))
    {xK : PrimeSpectrum T} [IsNoetherianRing PK] (hON1 : xK.asIdeal.height =
      (Ideal.comap (algebraMap S T) xK.asIdeal).height +
        (Ideal.map
            (Ideal.Quotient.mk
              (Ideal.map (algebraMap S T) (Ideal.comap (algebraMap S T) xK.asIdeal)))
            xK.asIdeal).height) (hON2 : (Ideal.comap ψ.toRingHom xK.asIdeal).height =
      (Ideal.comap φ.toRingHom (Ideal.comap (algebraMap S T) xK.asIdeal)).height +
        (Ideal.map
            (Ideal.Quotient.mk
              (Ideal.map (algebraMap P PK)
                (Ideal.comap φ.toRingHom (Ideal.comap (algebraMap S T) xK.asIdeal))))
            (Ideal.comap ψ.toRingHom xK.asIdeal)).height) (hfib : (Ideal.map
          (Ideal.Quotient.mk
            (Ideal.comap ψ.toRingHom
              (Ideal.map (algebraMap S T) (Ideal.comap (algebraMap S T) xK.asIdeal))))
          (Ideal.comap ψ.toRingHom xK.asIdeal)).height =
      (Ideal.map
          (Ideal.Quotient.mk
            (Ideal.map (algebraMap S T) (Ideal.comap (algebraMap S T) xK.asIdeal)))
          xK.asIdeal).height) :
    topologicalKrullDimAt (PrimeSpectrum S) (PrimeSpectrum.comap (algebraMap S T) xK) =
      topologicalKrullDimAt (PrimeSpectrum T) xK := by
  rw [comap_map_eq_map_comap_of_ker_eq_map hφ hψ hsq hker] at hfib
  -- Lemma 00P2 on the two rows, the polynomial rings having local dimension `dim P` everywhere
  have h2a := PrimeSpectrum.topologicalKrullDimAt_comap_add_height_eq
    k φ hφ (PrimeSpectrum.comap (algebraMap S T) xK)
  have h2b := PrimeSpectrum.topologicalKrullDimAt_comap_add_height_eq
    K ψ hψ xK
  rw [topologicalKrullDimAt_eq_ringKrullDim k P] at h2a
  rw [topologicalKrullDimAt_eq_ringKrullDim K PK, ← hdim] at h2b
  simp only [PrimeSpectrum.comap_asIdeal] at h2a h2b
  -- the two height formulas, subtracted: cancel the finite height of `q_K'`
  refine add_right_cancel_coe (c := (Ideal.comap ψ.toRingHom xK.asIdeal).height)
    Ideal.height_ne_top_of_isPrime ?_
  rw [← h2b, hON2, hfib, hON1, WithBot.coe_add, WithBot.coe_add, ← add_assoc, ← add_assoc, ← h2a]

/-- Stacks 00P4 for a presentation `S = k[x_1, …, x_n]/I` and its base change to `K`. -/
private lemma topologicalKrullDimAt_comap_eq_of_presentation
    (k K S T P PK : Type*) [Field k] [Field K] [CommRing S] [CommRing T]
    [CommRing P] [CommRing PK]
    [Algebra k K] [Algebra k S] [Algebra k T] [Algebra K T] [Algebra S T]
    [IsScalarTower k K T] [IsScalarTower k S T] [Algebra.IsPushout k K S T]
    [Algebra k P] [Algebra k PK] [Algebra K PK] [Algebra P PK]
    [IsScalarTower k K PK] [IsScalarTower k P PK] [Algebra.IsPushout k K P PK]
    [Algebra.FiniteType k P] [Algebra.FiniteType K PK] [IsDomain P] [IsDomain PK]
    (hdim : ringKrullDim P = ringKrullDim PK)
    {φ : P →ₐ[k] S} (hφ : Function.Surjective φ)
    {ψ : PK →ₐ[K] T} (hψ : Function.Surjective ψ)
    (hsq : ψ.toRingHom.comp (algebraMap P PK) = (algebraMap S T).comp φ.toRingHom)
    (hker : RingHom.ker ψ.toRingHom = (RingHom.ker φ.toRingHom).map (algebraMap P PK))
    (xK : PrimeSpectrum T) :
    topologicalKrullDimAt (PrimeSpectrum S)
        (PrimeSpectrum.comap (algebraMap S T) xK) =
      topologicalKrullDimAt (PrimeSpectrum T) xK := by
  have : Algebra.FiniteType k S := Algebra.FiniteType.of_surjective φ hφ
  have : Algebra.FiniteType K T := Algebra.FiniteType.of_surjective ψ hψ
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing K T
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  have : IsNoetherianRing PK := Algebra.FiniteType.isNoetherianRing K PK
  have : Module.Flat S T := flat_of_isPushout k K S T
  have : Module.Flat P PK := flat_of_isPushout k K P PK
  have : Algebra.HasGoingDown S T := Algebra.HasGoingDown.of_flat
  have : Algebra.HasGoingDown P PK := Algebra.HasGoingDown.of_flat
  -- the prime `q_K'` of `P_K` lies over the prime `q'` of `P`
  have : (Ideal.comap ψ.toRingHom xK.asIdeal).LiesOver
      (Ideal.comap φ.toRingHom (Ideal.comap (algebraMap S T) xK.asIdeal)) := by
    refine ⟨?_⟩
    change Ideal.comap φ.toRingHom (Ideal.comap (algebraMap S T) xK.asIdeal)
      = Ideal.comap (algebraMap P PK) (Ideal.comap ψ.toRingHom xK.asIdeal)
    rw [Ideal.comap_comap, Ideal.comap_comap, hsq]
  have : xK.asIdeal.LiesOver (Ideal.comap (algebraMap S T) xK.asIdeal) := ⟨rfl⟩
  -- the going-down height formula on the two flat base changes
  have hON1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (Ideal.comap (algebraMap S T) xK.asIdeal) xK.asIdeal
  have hON2 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (Ideal.comap φ.toRingHom (Ideal.comap (algebraMap S T) xK.asIdeal))
    (Ideal.comap ψ.toRingHom xK.asIdeal)
  -- the two vertical arrows have the same fibre ring, hence the same fibre height
  have hfib := height_map_quotient_comap_eq ψ.toRingHom hψ
    ((Ideal.comap (algebraMap S T) xK.asIdeal).map (algebraMap S T)) xK.asIdeal
  exact topologicalKrullDimAt_comap_eq_of_presentation_aux hdim hφ hψ hsq hker hON1 hON2 hfib

/-- **Stacks 00P4.** Let `k` be a field, let `S` be a finite type `k`-algebra, let `K/k` be a
field extension and let `T = K ⊗_k S` be the base change, presented as a pushout square. Let
`xK ∈ Spec T` be a point, with prime `q_K`, and let `x = comap (algebraMap S T) xK ∈ Spec S` be
the point of the prime `q = q_K ∩ S` that it lies over. Then `Spec S` has the same dimension at
`x` as `Spec T` has at `xK`. -/
@[stacks 00P4]
theorem _root_.Algebra.IsPushout.topologicalKrullDimAt_comap_eq (k K S T : Type*) [Field k]
    [Field K]
    [CommRing S] [CommRing T] [Algebra k K] [Algebra k S] [Algebra k T] [Algebra K T]
    [Algebra S T] [IsScalarTower k K T] [IsScalarTower k S T] [Algebra.IsPushout k K S T]
    [Algebra.FiniteType k S] (xK : PrimeSpectrum T) :
    topologicalKrullDimAt (PrimeSpectrum S)
        (PrimeSpectrum.comap (algebraMap S T) xK) =
      topologicalKrullDimAt (PrimeSpectrum T) xK := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k S›
  have : Algebra.FiniteType K (K ⊗[k] MvPolynomial (Fin n) k) :=
    Algebra.FiniteType.equiv inferInstance (MvPolynomial.algebraTensorAlgEquiv k K).symm
  have : IsDomain (K ⊗[k] MvPolynomial (Fin n) k) :=
    MulEquiv.isDomain (MvPolynomial (Fin n) K)
      (MvPolynomial.algebraTensorAlgEquiv k K).toMulEquiv
  refine topologicalKrullDimAt_comap_eq_of_presentation k K S T (MvPolynomial (Fin n) k)
    (K ⊗[k] MvPolynomial (Fin n) k) ?_ hφ
    (ψ := (Algebra.IsPushout.equiv k K S T).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id K K) φ)) ?_ ?_ ?_ xK
  · rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv k K).toRingEquiv]
    simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  · exact (Algebra.IsPushout.equiv k K S T).surjective.comp
      (Algebra.TensorProduct.map_surjective (AlgHom.id K K) φ Function.surjective_id hφ)
  · ext p <;>
      simp [Algebra.TensorProduct.right_algebraMap_apply, Algebra.IsPushout.equiv_tmul]
  · have hk : RingHom.ker
        ((Algebra.IsPushout.equiv k K S T).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id K K) φ)).toRingHom
        = RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) φ) := by
      exact RingHom.ker_comp_of_injective _ (Algebra.IsPushout.equiv k K S T).injective
    exact hk.trans (Algebra.TensorProduct.lTensor_ker φ hφ)

end DCAG.KrullDimension.LocalBaseChange
