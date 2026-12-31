/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteIntersection/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ENatToNat
import Std.Tactic.BVDecide.Normalize.Prop

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.LocalRing
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Complete intersections under an extension of the base field

## Main results

* `DCAG.CompleteIntersection.BaseChange.spanFinrank_map_of_flat_of_isLocalHom`: for a flat local
  homomorphism `A → A'` with `A` Noetherian, an ideal `J` of `A` and `J A'` need the same number of
  generators.
* `Algebra.IsPushout.isCompleteIntersection_localization_atPrime_iff`: let `S' = K ⊗_k S` for a
  field extension `K/k` and an algebra `S` of finite type over `k`, and let `q'` be a prime of `S'`
  over `q`. Then `S'_{q'}` is a complete intersection over `K` if and only if `S_q` is one over `k`.
-/

@[expose] public section

namespace DCAG.CompleteIntersection.BaseChange

open TensorProduct IsLocalRing

universe u v w

/-! ### Minimal numbers of generators under a flat local base change -/

/-- Over a local ring the minimal number of generators of a finite module is the dimension of its
reduction modulo the maximal ideal. -/
@[ega "IV 18.10.21" "more general", sga "1 IV 4.4" "more general"]
theorem spanFinrank_top_eq_finrank_residueField (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (⊤ : Submodule R M).spanFinrank
      = Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) := by
  rw [Module.finrank_eq_spanFinrank_of_free,
    ← TensorProduct.spanFinrank_top_eq_of_residueField (⊤ : Submodule R M) Module.Finite.fg_top]
  have e : (ResidueField R ⊗[R] (⊤ : Submodule R M)) ≃ₗ[ResidueField R] (ResidueField R ⊗[R] M) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) Submodule.topEquiv
  simp [Submodule.spanFinrank, Submodule.spanRank_eq_of_equiv e]

/-- The minimal number of generators of a finite module
over a local ring is unchanged by base change along a local homomorphism of local rings. -/
@[ega "IV 2.5.8.9" "partial"]
theorem spanFinrank_top_tensorProduct_eq (A B : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    (⊤ : Submodule B (B ⊗[A] M)).spanFinrank = (⊤ : Submodule A M).spanFinrank := by
  rw [spanFinrank_top_eq_finrank_residueField B (B ⊗[A] M),
    spanFinrank_top_eq_finrank_residueField A M]
  have e1 : (ResidueField B ⊗[B] (B ⊗[A] M)) ≃ₗ[ResidueField B] (ResidueField B ⊗[A] M) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A B (ResidueField B) (ResidueField B) M
  have e2 : (ResidueField B ⊗[ResidueField A] (ResidueField A ⊗[A] M))
      ≃ₗ[ResidueField B] (ResidueField B ⊗[A] M) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A (ResidueField A) (ResidueField B)
      (ResidueField B) M
  rw [e1.finrank_eq, ← e2.finrank_eq, Module.finrank_baseChange]

/-- Along a flat ring map `A → A'`, the ideal `J·A'` needs as many generators as the `A'`-module
`A' ⊗_A J`. -/
theorem spanFinrank_map_eq_spanFinrank_top_tensor {A : Type*} [CommRing A] (A' : Type*)
    [CommRing A'] [Algebra A A'] [Module.Flat A A'] (J : Ideal A) :
    (J.map (algebraMap A A')).spanFinrank = (⊤ : Submodule A' (A' ⊗[A] J)).spanFinrank := by
  set e := Submodule.toBaseChange.toLinearEquiv (R := A) A' (J : Submodule A A) with he
  set ψ : A' ⊗[A] J →ₗ[A'] A' :=
    (TensorProduct.AlgebraTensorModule.rid A A' A').toLinearMap ∘ₗ
      (Submodule.baseChange A' (J : Submodule A A)).subtype ∘ₗ e.toLinearMap with hψ
  have hinj : Function.Injective ψ :=
    ((TensorProduct.AlgebraTensorModule.rid A A' A').injective.comp
      Subtype.val_injective).comp e.injective
  have hrange : LinearMap.range ψ = J.map (algebraMap A A') := by
    rw [hψ]
    simp only [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype, Submodule.baseChange_eq_span, Submodule.map_span, Ideal.map]
    congr 1
    ext y
    simp [Submodule.map_coe, Set.image_image, Algebra.smul_def]
  rw [← Submodule.spanFinrank_map_eq_of_injective ψ hinj (p := ⊤), Submodule.map_top, hrange]

/-- For a flat local homomorphism of local
rings `A → A'` with `A` Noetherian and an ideal `J` of `A`, the ideal `J·A'` needs exactly as many
generators as `J`. -/
theorem spanFinrank_map_of_flat_of_isLocalHom {A A' : Type*} [CommRing A] [CommRing A']
    [IsLocalRing A] [IsLocalRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    [Module.Flat A A'] (J : Ideal A) (hJ : Submodule.FG (J : Submodule A A)) :
    (J.map (algebraMap A A')).spanFinrank = J.spanFinrank := by
  have : Module.Finite A J := Module.Finite.iff_fg.mpr hJ
  rw [spanFinrank_map_eq_spanFinrank_top_tensor, spanFinrank_top_tensorProduct_eq,
    Submodule.spanFinrank_top]

/-! ### The base changed presentation -/

/-- Base changing a presentation `S = k[x_i]/I` along `k → K` gives the presentation
`K ⊗_k S = K[x_i]/I·K[x_i]`. -/
private theorem ker_baseChange {k : Type*} [CommRing k] (K : Type*) [CommRing K] [Algebra k K]
    {S : Type*} [CommRing S] [Algebra k S] {ι : Type*} (P : Algebra.Generators k S ι) :
    (P.baseChange K).ker = P.ker.map (MvPolynomial.map (algebraMap k K)) := by
  let Q : Algebra.Presentation k S ι P.ker :=
    { __ := P
      relation := fun x ↦ x.1
      span_range_relation_eq_ker := by
        rw [show (Set.range fun x : P.ker ↦ (x : P.Ring)) = (P.ker : Set P.Ring) from
          Subtype.range_coe_subtype, Ideal.span_eq] }
  have h := Q.span_range_relation_eq_ker_baseChange K
  rw [show P.ker.map (MvPolynomial.map (algebraMap k K))
    = Ideal.span (MvPolynomial.map (algebraMap k K) '' (P.ker : Set P.Ring)) from rfl,
    Set.image_eq_range]
  exact h.symm

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A polynomial ring is flat over the polynomial ring on the same variables over a subfield. -/
private theorem flat_mvPolynomial_map {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]
    (ι : Type*) :
    RingHom.Flat (MvPolynomial.map (algebraMap k K) : MvPolynomial ι k →+* MvPolynomial ι K) := by
  have e : (MvPolynomial ι k) ⊗[k] K ≃ₗ[MvPolynomial ι k] MvPolynomial ι K :=
    (Algebra.IsPushout.out (R := k) (S := MvPolynomial ι k) (R' := K)
      (S' := MvPolynomial ι K)).equiv
  rw [← MvPolynomial.algebraMap_def, RingHom.flat_algebraMap_iff]
  exact Module.Flat.of_linearEquiv e.symm

/-! ### Codimensions under a field extension -/

/-- Let `S'` be the base change of a finite type `k`-algebra `S` along a field extension `K/k`, and
let presentations of `S` and `S'` by `n` generators be given. A prime `q'` of `S'` and its preimage
in `S` have the same codimension in the polynomial rings. -/
private theorem codim_eq_of_isPushout {k K S S' : Type*} [Field k] [Field K] [CommRing S]
    [CommRing S'] [Algebra k K] [Algebra k S] [Algebra k S'] [Algebra K S'] [Algebra S S']
    [IsScalarTower k K S'] [IsScalarTower k S S'] [Algebra.IsPushout k K S S']
    [Algebra.FiniteType k S] {n : ℕ} (P : Algebra.Generators k S (Fin n))
    (P' : Algebra.Generators K S' (Fin n))
    (q' : PrimeSpectrum S') {c c' : ℕ}
    (hc : ((q'.asIdeal.comap (algebraMap S S')).comap (algebraMap P.Ring S)).height =
      (q'.asIdeal.comap (algebraMap S S')).height + c)
    (hc' : (q'.asIdeal.comap (algebraMap P'.Ring S')).height = q'.asIdeal.height + c') :
    c = c' := by
  have h := P.topologicalKrullDimAt_add_eq_natCard
    (PrimeSpectrum.comap (algebraMap S S') q').asIdeal hc
  have h' := P'.topologicalKrullDimAt_add_eq_natCard q'.asIdeal hc'
  rw [Algebra.IsPushout.topologicalKrullDimAt_comap_eq k K S S' q'] at h
  obtain ⟨m, hm, -⟩ := WithBot.exists_natCast_eq_of_add_natCast_eq h'
  rw [hm] at h h'
  norm_cast at h h'
  lia

/-! ### Minimal numbers of generators under a field extension -/

/-- Let `P' = K[x_i]/J'` be the presentation of `K ⊗_k S` obtained from `P = k[x_i]/J`, let `𝔭'` be
a prime of `K[x_i]` over `𝔭`. Then `J'` and `J` need the same number of generators at `𝔭'` and `𝔭`.
-/
private theorem spanFinrank_map_ker_localization_eq {k K S S' : Type*} [Field k] [Field K]
    [Algebra k K] [CommRing S] [CommRing S'] [Algebra k S] [Algebra K S'] {n : ℕ}
    (P : Algebra.Generators k S (Fin n)) (P' : Algebra.Generators K S' (Fin n))
    (hker : P'.ker = P.ker.map (MvPolynomial.map (algebraMap k K))) (p : Ideal P.Ring) [p.IsPrime]
    (p' : Ideal P'.Ring) [p'.IsPrime] (hp : p = p'.comap (MvPolynomial.map (algebraMap k K))) :
    (P'.ker.map (algebraMap P'.Ring (Localization.AtPrime p'))).spanFinrank =
      (P.ker.map (algebraMap P.Ring (Localization.AtPrime p))).spanFinrank := by
  have : IsNoetherianRing P.Ring := MvPolynomial.isNoetherianRing_fin
  let β : P.Ring →+* P'.Ring := MvPolynomial.map (algebraMap k K)
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime p') :=
    (Localization.localRingHom p p' β hp).toAlgebra
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime p') :=
    (flat_mvPolynomial_map (Fin n)).localRingHom p' p hp
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime p')) :=
    Localization.isLocalHom_localRingHom p p' β hp
  have hsq : ((algebraMap (Localization.AtPrime p) (Localization.AtPrime p')).comp
      (algebraMap P.Ring (Localization.AtPrime p))) =
        (algebraMap P'.Ring (Localization.AtPrime p')).comp β :=
    RingHom.ext fun x ↦ Localization.localRingHom_to_map p p' β hp x
  rw [← spanFinrank_map_of_flat_of_isLocalHom (A' := Localization.AtPrime p')
    (P.ker.map (algebraMap P.Ring (Localization.AtPrime p))) (IsNoetherian.noetherian _), hker,
    Ideal.map_map, Ideal.map_map, hsq]

/-! ### Complete intersections under a field extension of the base -/

universe u₁ u₂ u₃ u₄ u₅ u₆

/-- Let `K/k` be a field extension, let `S` be a finite type `k`-algebra and let
`S'` be the base change of `S` along `k → K`, so `S' = K ⊗_k S`. Let `q'` be a prime of `S'` and
let `q` be the prime of `S` it lies over. Then the local ring `S'_{q'}` is a complete intersection
over `K` if and only if the local ring `S_q` is a complete intersection over `k`. -/
@[stacks 00SI, ega "IV 19.3.4" "affine case"]
theorem _root_.Algebra.IsPushout.isCompleteIntersection_localization_atPrime_iff
    (k : Type u₁) [Field k] (K : Type u₂) [Field K] [Algebra k K]
    (S : Type u₃) [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (S' : Type u₄) [CommRing S'] [Algebra k S'] [Algebra K S'] [Algebra S S']
    [IsScalarTower k K S'] [IsScalarTower k S S'] [Algebra.IsPushout k K S S']
    (q : Ideal S) [q.IsPrime] (q' : Ideal S') [q'.IsPrime] [q'.LiesOver q]
    (Sq : Type u₅) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq q]
    [Algebra k Sq] [IsScalarTower k S Sq]
    (S'q' : Type u₆) [CommRing S'q'] [Algebra S' S'q'] [IsLocalization.AtPrime S'q' q']
    [Algebra K S'q'] [IsScalarTower K S' S'q'] :
    IsCompleteIntersection K S'q' ↔ IsCompleteIntersection k Sq := by
  obtain ⟨n, ⟨P⟩⟩ := Algebra.FiniteType.iff_exists_generators.mp ‹Algebra.FiniteType k S›
  let P' : Algebra.Generators K S' (Fin n) :=
    (P.baseChange K).ofAlgEquiv (Algebra.IsPushout.equiv k K S S')
  have : Algebra.FiniteType K S' := P'.finiteType
  obtain rfl : q = q'.comap (algebraMap S S') := Ideal.LiesOver.over
  have hcomp : (algebraMap P'.Ring S').comp (MvPolynomial.map (algebraMap k K)) =
      (algebraMap S S').comp (algebraMap P.Ring S) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C,
        Algebra.Generators.algebraMap_apply, MvPolynomial.aeval_C]
      rw [← IsScalarTower.algebraMap_apply k K S', ← IsScalarTower.algebraMap_apply k S S']
    · simp [P', Algebra.Generators.algebraMap_apply, Algebra.Generators.ofAlgEquiv_val,
        Algebra.IsPushout.equiv_tmul]
  have hker : P'.ker = P.ker.map (MvPolynomial.map (algebraMap k K)) := by
    rw [Algebra.Generators.ker_ofAlgEquiv, ker_baseChange K P]
  have hJ := spanFinrank_map_ker_localization_eq P P' hker
    ((q'.comap (algebraMap S S')).comap (algebraMap P.Ring S)) (q'.comap (algebraMap P'.Ring S'))
    (congrArg (Ideal.comap · q') hcomp).symm
  obtain ⟨c, hc⟩ := P.exists_height_comap_eq (q'.comap (algebraMap S S'))
  obtain ⟨c', hc'⟩ := P'.exists_height_comap_eq q'
  obtain rfl := codim_eq_of_isPushout P P' ⟨q', ‹_›⟩ hc hc'
  have h00SG := (IsCompleteIntersection.localization_atPrime_tfae.{u₁, u₃, 0, u₅} k S
    (q'.comap (algebraMap S S')) Sq).out 1 3
  have h00SG' :=
    (IsCompleteIntersection.localization_atPrime_tfae.{u₂, u₄, 0, u₆} K S' q' S'q').out 1 3
  have h00SC := (P.tfae_isGlobalCompleteIntersection_away k S _ c hc (Localization.AtPrime
    ((q'.comap (algebraMap S S')).comap (algebraMap P.Ring S)))).out 1 2
  have h00SC' := (P'.tfae_isGlobalCompleteIntersection_away K S' q' c hc'
    (Localization.AtPrime (q'.comap (algebraMap P'.Ring S')))).out 1 2
  rw [h00SG', h00SC', h00SG, h00SC, hJ]

end DCAG.CompleteIntersection.BaseChange
