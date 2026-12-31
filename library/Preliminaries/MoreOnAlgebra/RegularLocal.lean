/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/RegularLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import Mathlib.Topology.Separation.Connected
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EndomorphismCongruentToIdentity
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Regular
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Colimit
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.AdicLifting
public import Preliminaries.MoreOnAlgebra.Algebraic
import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# Formally smooth local algebras over a field are regular

A Noetherian local algebra over a field that is formally smooth for the topology of its maximal
ideal is regular. The field has the discrete topology.

## Main results

* `RingHom.FormallySmoothTop.isRegularLocalRing_of_maximalIdeal`: the statement above.

## References

* [Stacks Project, Tag 07EI](https://stacks.math.columbia.edu/tag/07EI)
-/

@[expose] public section

namespace RingHom.FormallySmoothTop

open IsLocalRing

open DCAG.CompleteLocalRing.CohenStructure

open DCAG.CompleteLocalRing.RegularSubring

open DCAG.RegularLocalRing.SpanFinrank

/-- Let `π : P → S` be surjective. Homomorphisms to `P` and to `S` are compatible with `π` if and
only if they are compatible with the isomorphism `P / ker π ≅ S`. -/
private theorem comp_eq_iff_mk_comp_eq_quotientKerEquiv_symm_comp
    {P S T : Type*} [CommRing P] [CommRing S] [CommRing T]
    {π : P →+* S} (hπ : Function.Surjective π) (u : T →+* P) (v : T →+* S) :
    π.comp u = v ↔ (Ideal.Quotient.mk (RingHom.ker π)).comp u =
      (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom.comp v := by
  rw [← RingHom.quotientKerEquivOfSurjective_symm_comp hπ, RingHom.comp_assoc]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ RingHom.ext fun x ↦
    (RingHom.quotientKerEquivOfSurjective hπ).symm.injective (congrArg (· x) h)⟩

/-- A complete local ring that contains a field has a coefficient field. -/
private theorem exists_ringHom_residue_comp_eq_id.{u, v} (R : Type u)
    [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (F : Type v) [Field F] [Algebra F R] :
    ∃ f : ResidueField R →+* R, (residue R).comp f = RingHom.id (ResidueField R) := by
  obtain ⟨Λ, hΛ⟩ :=
    (IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries R).1
  have := hΛ.isLocalHom
  -- the residue characteristic vanishes in `R`, because `R` contains a field
  let _ : Algebra F (ResidueField R) := ((residue R).comp (algebraMap F R)).toAlgebra
  have : CharP (ResidueField R) (ringChar F) :=
    charP_of_injective_algebraMap
      (RingHom.injective (algebraMap F (ResidueField R))) (ringChar F)
  have hchar : (ringChar (ResidueField R) : R) = 0 := by
    rw [CharP.eq (ResidueField R) (ringChar.charP (ResidueField R)) ‹_›,
      ← map_natCast (algebraMap F R) (ringChar F), ringChar.Nat.cast_ringChar, map_zero]
  -- hence the coefficient ring is a field
  have hbot : maximalIdeal Λ.toSubring = ⊥ := by
    rw [← IsLocalRing.maximalIdeal_comap Λ.toSubring.subtype,
      hΛ.comap_maximalIdeal_eq_span_ringChar, Ideal.span_singleton_eq_bot]
    exact Subtype.ext (by push_cast; exact hchar)
  let _ : Field Λ.toSubring := (isField_iff_maximalIdeal_eq.2 hbot).toField
  -- and it maps isomorphically onto the residue field of `R`, so its inverse splits `R → R/𝔪`
  have hbij : Function.Bijective ((residue R).comp Λ.toSubring.subtype) := by
    refine ⟨RingHom.injective _, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hΛ.residueField_map_surjective y
    obtain ⟨z, hz⟩ : ∃ z, residue Λ.toSubring z = x := Ideal.Quotient.mk_surjective x
    exact ⟨z, by rw [RingHom.comp_apply, ← ResidueField.map_residue Λ.toSubring.subtype z, hz, hx]⟩
  exact ⟨Λ.toSubring.subtype.comp (RingEquiv.ofBijective _ hbij).symm.toRingHom,
    RingHom.ext fun x ↦ (RingEquiv.ofBijective _ hbij).apply_symm_apply x⟩

/-- A split surjection from a complete Noetherian local ring `P` with kernel in the square of the
maximal ideal is an isomorphism. -/
private def ringEquivOfSplitSurjective
    {P A : Type*} [CommRing P] [IsLocalRing P] [IsNoetherianRing P]
    [IsAdicComplete (IsLocalRing.maximalIdeal P) P] [CommRing A]
    (π : P →+* A) (s : A →+* P)
    (hπs : π.comp s = RingHom.id A)
    (hker : RingHom.ker π ≤ (IsLocalRing.maximalIdeal P) ^ 2) : P ≃+* A := by
  have hφ : ∀ x : P, (s.comp π) x - x ∈ (IsLocalRing.maximalIdeal P) ^ 2 := by
    intro x
    apply hker
    rw [RingHom.mem_ker, map_sub, RingHom.comp_apply]
    have := congrArg (fun f : A →+* A ↦ f (π x)) hπs
    simpa only [RingHom.comp_apply, RingHom.id_apply, sub_self] using congrArg
      (fun y : A ↦ y - π x) this
  have hsurj := surjective_of_sub_id_mem_maximalIdeal_sq P (s.comp π) hφ
  have hφid : ∀ x : P, (s.comp π) x = x := by
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    have hidem := congrArg (fun f : A →+* A ↦ f (π y)) hπs
    simpa only [RingHom.comp_apply, RingHom.id_apply] using congrArg s hidem
  exact
    { toFun := π
      invFun := s
      left_inv := hφid
      right_inv := fun x ↦ congrArg (fun f : A →+* A ↦ f x) hπs
      map_mul' := π.map_mul
      map_add' := π.map_add }

/-- A surjection of local rings is a quotient map for the topologies of the maximal ideals. -/
private theorem isQuotientMap_of_surjective_local
    {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [WithIdeal R] [WithIdeal S]
    (hR : WithIdeal.i = maximalIdeal R) (hS : WithIdeal.i = maximalIdeal S)
    (f : R →+* S) (hf : Function.Surjective f) : Topology.IsQuotientMap f := by
  have hm : Ideal.map f (WithIdeal.i : Ideal R) = WithIdeal.i := by
    rw [hR, hS, map_maximalIdeal_of_surjective f hf]
  have hc := (WithIdeal.uniformContinuous_of_map_le hm.le).continuous
  refine IsOpenMap.isQuotientMap ?_ hc hf
  rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero]
  apply ((WithIdeal.i : Ideal R).hasBasis_nhds_zero_adic.map f).ge_iff.mpr
  intro n _
  have he : f '' (((WithIdeal.i : Ideal R) ^ n : Ideal R) : Set R) =
      (((WithIdeal.i : Ideal S) ^ n : Ideal S) : Set S) := by
    rw [← hm, ← Ideal.map_pow]
    ext x
    exact (Ideal.mem_map_iff_of_surjective f hf).symm
  rw [he]
  exact (WithIdeal.i : Ideal S).hasBasis_nhds_zero_adic.mem_of_mem trivial

/-- A homomorphism to a complete ring that takes `I` into the ideal `J` extends to the `I`-adic
completion. -/
private theorem exists_ringHom_from_adicCompletion
    {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) [IsAdicComplete J S]
    (f : R →+* S) (hf : I.map f ≤ J) :
    ∃ F : AdicCompletion I R →+* S,
      ∀ n x, Ideal.Quotient.mk (J ^ n) (F x) =
        Ideal.quotientMap (J ^ n) f
          (Ideal.map_le_iff_le_comap.mp (by
            rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))
          (AdicCompletion.evalₐ I n x) := by
  have hle : ∀ n, I ^ n ≤ (J ^ n).comap f := fun n ↦
    Ideal.map_le_iff_le_comap.mp (by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n)
  let fs := fun n ↦ (Ideal.quotientMap (J ^ n) f (hle n)).comp
    (AdicCompletion.evalₐ I n).toRingHom
  have hfs : ∀ {m n} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow J hmn).comp (fs n) = fs m := by
    intro m n hmn
    have hq : (Ideal.Quotient.factorPow J hmn).comp
        (Ideal.quotientMap (J ^ n) f (hle n)) =
        (Ideal.quotientMap (J ^ m) f (hle m)).comp (Ideal.Quotient.factorPow I hmn) := by
      ext a
      simp
    ext x
    change ((Ideal.Quotient.factorPow J hmn).comp
      (Ideal.quotientMap (J ^ n) f (hle n))) _ = _
    rw [hq, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.factorPow_evalₐ]
    rfl
  exact ⟨IsAdicComplete.liftRingHom J fs hfs,
    fun n x ↦ IsAdicComplete.mk_liftRingHom J fs hfs n x⟩

/-- An element of the completion is an element of the ring modulo each power of the ideal. -/
private theorem exists_sub_algebraMap_mem_pow_adicCompletion
    {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG)
    (x : AdicCompletion I R) (n : ℕ) :
    ∃ a : R, x - algebraMap R (AdicCompletion I R) a ∈
      (I.map (algebraMap R (AdicCompletion I R))) ^ n ∧
      AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) a := by
  induction x using AdicCompletion.induction_on with
  | h a =>
    refine ⟨a n, ?_, AdicCompletion.evalₐ_mk I n a⟩
    rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
      AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub, sub_eq_zero]
    rfl

/-- A complete Noetherian local ring that contains a field `F` is a quotient of a complete regular
local ring `P` that contains `F`, by an ideal in the square of the maximal ideal. -/
private theorem exists_isRegularLocalRing_surjective.{u, v, w} (F : Type u) (B : Type w) [Field F]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B]
    [Algebra F B] :
    ∃ (P : Type (max v w)) (_ : CommRing P) (_ : IsRegularLocalRing P) (π : P →+* B),
      IsAdicComplete (maximalIdeal P) P ∧ Nonempty (F →+* P) ∧ Function.Surjective π ∧
        RingHom.ker π ≤ maximalIdeal P ^ 2 := by
  obtain ⟨c, hc⟩ := exists_ringHom_residue_comp_eq_id B F
  let K := ULift.{v} (ResidueField B)
  let e : K ≃+* ResidueField B := ULift.ringEquiv
  let n := (maximalIdeal B).spanFinrank
  obtain ⟨y, hy⟩ := DCAG.CompleteLocalRing.PowerSeriesRing.exists_fin_generating_family
    (IsNoetherian.noetherian (maximalIdeal B)) (n := n) rfl
  have hc' : Function.Surjective ((residue B).comp (c.comp e.toRingHom)) := fun b ↦
    ⟨e.symm b, by simpa using congr($hc b)⟩
  obtain ⟨π, hπ, -, -⟩ := exists_surjective_eval₂Hom (maximalIdeal B) y hy (c.comp e.toRingHom) hc'
  have := MvPowerSeries.isRegularLocalRing K n
  have : IsAdicComplete (maximalIdeal K) K := by
    rw [isField_iff_maximalIdeal_eq.mp (Field.toIsField K)]
    infer_instance
  have hn : (maximalIdeal (MvPowerSeries (Fin n) K)).spanFinrank = n := by
    have : ((maximalIdeal (MvPowerSeries (Fin n) K)).spanFinrank : WithBot ℕ∞) = n :=
      IsRegularLocalRing.spanFinrank_maximalIdeal.trans
        ((MvPowerSeries.ringKrullDim_le K n).antisymm (MvPowerSeries.natCast_le_ringKrullDim K n))
    exact_mod_cast this
  exact ⟨MvPowerSeries (Fin n) K, inferInstance, inferInstance, π,
    by rw [MvPowerSeries.maximalIdeal_eq_span_range_X]; infer_instance,
    ⟨MvPowerSeries.C.comp (e.symm.toRingHom.comp (algebraMap F (ResidueField B)))⟩, hπ,
    ker_le_maximalIdeal_sq_of_surjective_of_spanFinrank_eq π hπ hn⟩

/-- Let `F → A` be formally smooth and `P → B` a surjection of local rings with `P` complete and `B`
separated. A homomorphism `A → B` that lifts to `P` on `F` lifts to `P`. -/
private theorem exists_comp_eq_of_formallySmoothTop.{u, v, w}
    {F : Type u} {A : Type w} {P : Type (max v w)} {B : Type w} [Field F] [CommRing A]
    [IsLocalRing A] [CommRing P] [IsLocalRing P] [IsAdicComplete (maximalIdeal P) P] [CommRing B]
    [IsLocalRing B]
    [IsHausdorff (maximalIdeal B) B] (f : F →+* A)
    (h : let : WithIdeal F := ⟨⊥⟩
         let : WithIdeal A := ⟨maximalIdeal A⟩
         RingHom.FormallySmoothTop.{max v w} f)
    (π : P →+* B) (hπ : Function.Surjective π) (j : A →+* B) [IsLocalHom j] (g : F →+* P)
    (hg : π.comp g = j.comp f) : ∃ s : A →+* P, π.comp s = j := by
  let : WithIdeal F := ⟨⊥⟩
  let : WithIdeal A := ⟨maximalIdeal A⟩
  let : WithIdeal B := ⟨maximalIdeal B⟩
  let : WithIdeal P := ⟨maximalIdeal P⟩
  have : DiscreteTopology F := is_bot_adic_iff.mp rfl
  have : T2Space B := (IsAdic.isHausdorff_iff (I := maximalIdeal B) rfl).mp inferInstance
  have hπq := isQuotientMap_of_surjective_local rfl rfl π hπ
  let E : P ⧸ RingHom.ker π ≃+* B := RingHom.quotientKerEquivOfSurjective hπ
  have hE : Continuous (E.symm.toRingHom.comp j) := by
    refine Continuous.comp (g := E.symm) (hπq.continuous_iff.mpr ?_)
      (WithIdeal.uniformContinuous_of_map_le (map_maximalIdeal_le j)).continuous
    change Continuous ⇑(E.symm.toRingHom.comp π)
    rw [RingHom.quotientKerEquivOfSurjective_symm_comp hπ]
    exact continuous_quot_mk
  obtain ⟨s, -, -, hs⟩ := RingHom.FormallySmoothTop.exists_continuous_lift_of_isAdic
    f (maximalIdeal A) rfl h (maximalIdeal P) rfl (RingHom.ker π)
    (isClosed_singleton.preimage hπq.continuous) 1 (by lia)
    (by simpa using IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top π))
    g continuous_of_discreteTopology _ hE
    ((comp_eq_iff_mk_comp_eq_quotientKerEquiv_symm_comp hπ g (j.comp f)).1 hg).symm
  exact ⟨s, (comp_eq_iff_mk_comp_eq_quotientKerEquiv_symm_comp hπ s j).2 hs⟩

/-- Let `P → Â` be a surjection from a complete local ring to the completion of a Noetherian local
ring `A`. If `A → Â` lifts to `P`, the surjection splits. -/
private theorem exists_comp_eq_id_of_comp_eq_algebraMap {A P : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing P] [IsLocalRing P] [IsAdicComplete (maximalIdeal P) P]
    (π : P →+* AdicCompletion (maximalIdeal A) A) (hπ : Function.Surjective π) (s : A →+* P)
    (hs : π.comp s = algebraMap A _) : ∃ S, π.comp S = RingHom.id _ := by
  let B := AdicCompletion (maximalIdeal A) A
  have hsm : (maximalIdeal A).map s ≤ maximalIdeal P := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    have hx' : π (s x) ∈ maximalIdeal B := by
      rw [show π (s x) = algebraMap A B x from congr($hs x)]
      exact Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le (algebraMap A B)) hx
    exact fun hu ↦ hx' (hu.map π)
  obtain ⟨S, hS⟩ := exists_ringHom_from_adicCompletion (maximalIdeal A) (maximalIdeal P) s hsm
  refine ⟨S, DFunLike.coe_injective (IsHausdorff.funext' (maximalIdeal B) fun t x ↦ ?_)⟩
  obtain ⟨a, ha, ha'⟩ := exists_sub_algebraMap_mem_pow_adicCompletion
    (maximalIdeal A) (IsNoetherian.noetherian _) x t
  rw [← AdicCompletion.maximalIdeal_eq_map] at ha
  have hSa : S x - s a ∈ maximalIdeal P ^ t :=
    Ideal.Quotient.eq.mp (by rw [hS, ha', Ideal.quotientMap_mk])
  have hπSa : π (S x) - algebraMap A B a ∈ maximalIdeal B ^ t := by
    rw [← show π (s a) = algebraMap A B a from congr($hs a), ← map_sub,
      ← map_maximalIdeal_of_surjective π hπ, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem π hSa
  apply Ideal.Quotient.eq.mpr
  rw [← sub_sub_sub_cancel_right _ _ (algebraMap A B a)]
  exact (maximalIdeal B ^ t).sub_mem hπSa ha

/-- Let `A` be a Noetherian local algebra, formally smooth over a field `F` that has at most one
homomorphism to the completion of `A`. Then `A` is regular. -/
private theorem isRegularLocalRing_of_formallySmooth_of_subsingleton_hom.{u, v, w}
    {F : Type u} {A : Type w} [Field F] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (f : F →+* A)
    [Subsingleton (F →+* AdicCompletion (maximalIdeal A) A)]
    (h : let : WithIdeal F := ⟨⊥⟩
         let : WithIdeal A := ⟨maximalIdeal A⟩
         RingHom.FormallySmoothTop.{max v w} f) : IsRegularLocalRing A := by
  let B := AdicCompletion (maximalIdeal A) A
  let : Algebra F B := ((algebraMap A B).comp f).toAlgebra
  obtain ⟨P, _, _, π, _, ⟨g⟩, hπ, hker⟩ := exists_isRegularLocalRing_surjective.{u, v, w} F B
  obtain ⟨s, hs⟩ := exists_comp_eq_of_formallySmoothTop.{u, v, w} f h π hπ (algebraMap A B) g
    (Subsingleton.elim _ _)
  obtain ⟨S, hS⟩ := exists_comp_eq_id_of_comp_eq_algebraMap π hπ s hs
  have : IsRegularLocalRing B := .of_ringEquiv
    (ringEquivOfSplitSurjective π S hS hker)
  have : Module.Flat A B := AdicCompletion.flat_of_isNoetherian (maximalIdeal A)
  exact IsRegularLocalRing.of_flat_of_isLocalHom B

/-- A Noetherian local algebra over a field is regular if it is formally smooth for the topology of
its maximal ideal. -/
@[stacks 07EI, ega "0 19.6.5" "A regular (k'=k)", ega "0 22.5.8" "a) ⇒ A regular"]
theorem isRegularLocalRing_of_maximalIdeal.{v, w}
    {k : Type v} {A : Type w} [Field k] [CommRing A] [Algebra k A]
    [IsLocalRing A] [IsNoetherianRing A]
    (h :
      let m := IsLocalRing.maximalIdeal A
      let : TopologicalSpace k := ⊥
      let : DiscreteTopology k := ⟨rfl⟩
      let : TopologicalSpace A := m.adicTopology
      let : IsTopologicalRing A := m.ringFilterBasis.isTopologicalRing
      let : IsLinearTopology A A := m.isLinearTopology
      RingHom.FormallySmoothTop.{max v w} (algebraMap k A)) :
    IsRegularLocalRing A := by
  have H (F : Type) [Field F] [PerfectField F] [Algebra F k]
      [Subsingleton (F →+* AdicCompletion (maximalIdeal A) A)] :
      IsRegularLocalRing A := by
    let : WithIdeal F := ⟨⊥⟩
    let : TopologicalSpace k := ⊥
    have : DiscreteTopology k := ⟨rfl⟩
    let : WithIdeal A := ⟨maximalIdeal A⟩
    have : DiscreteTopology F := is_bot_adic_iff.mp rfl
    have hFk : RingHom.FormallySmoothTop.{max v w} (algebraMap F k) := by
      let : Algebra F k := (algebraMap F k).toAlgebra
      exact RingHom.FormallySmoothTop.of_formallySmooth_of_isAdic
        (algebraMap F k) ⊥ (is_bot_adic_iff.mpr inferInstance)
        (Algebra.formallySmooth_of_perfectField F k)
    exact isRegularLocalRing_of_formallySmooth_of_subsingleton_hom.{0, v, w}
      ((algebraMap k A).comp (algebraMap F k))
      (hFk.comp h continuous_of_discreteTopology)
  obtain _ | ⟨p, _, _⟩ := CharP.exists' k
  · exact H ℚ
  · let : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
    exact H (ZMod p)

end RingHom.FormallySmoothTop
