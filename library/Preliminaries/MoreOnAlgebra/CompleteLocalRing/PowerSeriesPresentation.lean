/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/PowerSeriesFormallySmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.AdicTopology
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.CohenRing
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
import Preliminaries.CommutativeAlgebra.Flat.RegularSequence
import Preliminaries.CommutativeAlgebra.LocalRing.AdicCompleteRingEquiv
import Preliminaries.CommutativeAlgebra.MvPowerSeries.HomExt
import Preliminaries.CommutativeAlgebra.MvPowerSeries.RegularLocal
import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
import Preliminaries.Topology.Algebra.AdicTopology.QuotientAdic

/-!
# Local homomorphisms of complete local rings are covered by maps of power series rings

By the Cohen structure theorem a Noetherian complete local ring is a quotient of a power series ring
over a field or a Cohen ring.  For a local homomorphism `A → B` of such rings the two presentations
are chosen compatibly, with a flat map `R → S` of power series rings whose closed fibre is regular.

The presentation `R → A` lifts to `R → S₀` along a presentation `S₀ → B`, because `R` is formally
smooth over `ℤ` for the topology of its maximal ideal.  The variables of `R` are then adjoined to
`S₀`.  The resulting map carries a regular system of parameters to a part of one.

## Main results

* `exists_powerSeries_presentation_of_isLocalHom`: the compatible presentation.

## Implementation notes

A regular system of parameters is a list that generates the maximal ideal and whose length is the
least number of generators.  In residue characteristic `p > 0` that of `R` begins with `p`.

## References

* [Stacks Project, Tag 07NN](https://stacks.math.columbia.edu/tag/07NN)
-/

public section

open IsLocalRing DCAG.CompleteLocalRing.CohenStructure DCAG.CompleteLocalRing.RegularSubring

universe u v w

/-- Formal power series over a regular local ring are regular, with the expected embedding
dimension. -/
@[ega "0 17.3.8" "special case", sga "1 II 5.6" "(iii)"]
private theorem isRegularLocalRing_and_spanFinrank_mvPowerSeries (R : Type*) [CommRing R]
    [IsRegularLocalRing R] (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) R) ∧
      (maximalIdeal (MvPowerSeries (Fin n) R)).spanFinrank =
        (maximalIdeal R).spanFinrank + n := by
  obtain ⟨s, hcard, hs⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  have hle := spanFinrank_maximalIdeal_mvPowerSeries_le R n s hs
  rw [hcard] at hle
  have hdim : ((maximalIdeal R).spanFinrank + n : WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Fin n) R) := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact ringKrullDim_add_le_mvPowerSeries R n
  have hle' : ((maximalIdeal (MvPowerSeries (Fin n) R)).spanFinrank : WithBot ℕ∞) ≤
      (maximalIdeal R).spanFinrank + n := by exact_mod_cast hle
  have hreg : IsRegularLocalRing (MvPowerSeries (Fin n) R) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hle'.trans hdim)
  refine ⟨hreg, le_antisymm hle ?_⟩
  exact_mod_cast hdim.trans (ringKrullDim_le_spanFinrank_maximalIdeal _)

/-- The old parameters together with the variables generate the maximal ideal. -/
private theorem ofList_map_C_append_X (R : Type*) [CommRing R] [IsLocalRing R]
    (xs : List R) (hxs : Ideal.ofList xs = maximalIdeal R) (n : ℕ) :
    Ideal.ofList (xs.map (MvPowerSeries.C (σ := Fin n)) ++
      List.ofFn (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R)) =
        maximalIdeal (MvPowerSeries (Fin n) R) := by
  rw [Ideal.ofList_append, ← Ideal.map_ofList, hxs, maximalIdeal_mvPowerSeries]
  congr 1
  simp [Ideal.ofList, Set.range]

/-- A local map that carries parameters to an initial part of a parameter system is flat
and has regular closed fibre. -/
private theorem flat_and_regular_fibre_of_parameters
    {R S : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing S]
    [IsRegularLocalRing S] (g : R →+* S) [IsLocalHom g]
    (xs : List R) (zs : List S)
    (hxs : Ideal.ofList xs = maximalIdeal R)
    (hxlen : xs.length = (maximalIdeal R).spanFinrank)
    (hys : Ideal.ofList (xs.map g ++ zs) = maximalIdeal S)
    (hylen : (xs.map g ++ zs).length = (maximalIdeal S).spanFinrank) :
    let : Algebra R S := g.toAlgebra
    Module.Flat R S ∧ IsRegularLocalRing (S ⧸ Ideal.map g (maximalIdeal R)) := by
  let : Algebra R S := g.toAlgebra
  have h := (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    S).1 (xs.map g ++ zs) hys hylen
  have ht : (xs.map g ++ zs).take xs.length = xs.map g := by simp
  have hf := (h.2 xs.length (by simp)).1
  rw [ht, ← Ideal.map_ofList, hxs] at hf
  refine ⟨Module.Flat.of_ofList_eq_maximalIdeal_of_isWeaklyRegular_map S S xs hxs hxlen ?_, hf⟩
  exact ((RingTheory.Sequence.isWeaklyRegular_append_iff S _ _).mp h.1.toIsWeaklyRegular).1

/-- A local homomorphism is continuous for the topologies of the maximal ideals. -/
private lemma continuous_of_isLocalHom {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    @Continuous R S (maximalIdeal R).adicTopology (maximalIdeal S).adicTopology f :=
  (RingHom.continuous_adic_iff f _ _).2 ⟨1, le_rfl, fun x hx ↦
    map_nonunit f x (by simpa using hx)⟩

/-- Let `P → T` be formally smooth for the topology of the maximal ideal of `T`, and let `S → B` be
a surjection of complete local rings.  Then a local homomorphism `T → B` lifts to `S` when its
restriction to `P` does. -/
private theorem exists_lift_of_formallySmoothNAdic {P : Type u} {T : Type v} {S : Type w}
    {B : Type*} [CommRing P] [CommRing T] [IsLocalRing T]
    [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] {a : P →+* T}
    (ha : RingHom.FormallySmoothNAdic.{w} a (maximalIdeal T))
    (b : P →+* S) {q : S →+* B} (hq : Function.Surjective q)
    (f : T →+* B) [IsLocalHom f] (hcomm : f.comp a = q.comp b) :
    ∃ φ : T →+* S, q.comp φ = f := by
  let : WithIdeal P := ⟨⊥⟩
  let : WithIdeal T := ⟨maximalIdeal T⟩
  let : WithIdeal S := ⟨maximalIdeal S⟩
  let : WithIdeal B := ⟨maximalIdeal B⟩
  have : DiscreteTopology P := is_bot_adic_iff.1 rfl
  have : IsLocalHom q := .of_surjective q hq
  have : T2Space B := (IsAdic.isHausdorff_iff (I := maximalIdeal B) rfl).1 inferInstance
  let e : (S ⧸ RingHom.ker q) ≃+* B := RingHom.quotientKerEquivOfSurjective hq
  have : IsLocalRing (S ⧸ RingHom.ker q) := e.symm.isLocalRing
  have : IsLocalHom e.symm.toRingHom := isLocalHom_toRingHom e.symm
  have hQ : IsAdic (maximalIdeal (S ⧸ RingHom.ker q)) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (RingHom.ker q))
      Ideal.Quotient.mk_surjective]
    exact isAdic_map_quotient_mk _ _ rfl
  have hcf : Continuous (e.symm.toRingHom.comp f) := by
    have h := continuous_of_isLocalHom (e.symm.toRingHom.comp f)
    rwa [← hQ] at h
  obtain ⟨φ, _, _, hφ⟩ := exists_continuous_lift_of_isFormallySmooth_of_isAdic a (maximalIdeal T)
    rfl ((isFormallySmooth_iff_formallySmoothNAdic a _ rfl).2 ha) (maximalIdeal S) rfl
    (RingHom.ker q) (isClosed_singleton.preimage (continuous_of_isLocalHom q)) 1 le_rfl
    (by simpa using le_maximalIdeal (RingHom.ker_ne_top q)) b continuous_of_discreteTopology
    (e.symm.toRingHom.comp f) hcf <|
      RingHom.ext fun x ↦ e.injective (by simpa [e] using congr($hcomm x))
  exact ⟨φ, RingHom.ext fun x ↦ by simpa [e] using congr(e ($hφ x))⟩

/-- Adjoining variables makes a lifted coefficient homomorphism compatible with an arbitrary
local map from a power series ring. -/
private theorem exists_surjective_adjoin_variables
    {Λ S B : Type*} [CommRing Λ] [IsLocalRing Λ]
    [CommRing S] [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (n : ℕ)
    (q : S →+* B) (hq : Function.Surjective q)
    (f : MvPowerSeries (Fin n) Λ →+* B) [IsLocalHom f]
    (φ : MvPowerSeries (Fin n) Λ →+* S) (hφ : q.comp φ = f) :
    ∃ q' : MvPowerSeries (Fin n) S →+* B,
      Function.Surjective q' ∧
      q'.comp (MvPowerSeries.map (φ.comp MvPowerSeries.C)) = f ∧
      IsLocalHom (MvPowerSeries.map (σ := Fin n) (φ.comp MvPowerSeries.C)) := by
  have hx : ∀ i : Fin n, f (MvPowerSeries.X i) ∈ maximalIdeal B := by
    intro i
    apply map_nonunit f
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  obtain ⟨q', hX, hC⟩ := exists_eval₂Hom (maximalIdeal B) _ hx q
  have hsurj : Function.Surjective q' := fun b ↦ by
    obtain ⟨s, rfl⟩ := hq b
    exact ⟨MvPowerSeries.C s, hC s⟩
  have hcomm : q'.comp (MvPowerSeries.map (φ.comp MvPowerSeries.C)) = f := by
    apply mvPowerSeries_hom_ext (maximalIdeal B) n
    · intro r
      simpa [hC] using DFunLike.congr_fun hφ (MvPowerSeries.C r)
    · simpa using hX
    · simpa [hX] using hx
  have : IsLocalHom (q'.comp (MvPowerSeries.map (φ.comp MvPowerSeries.C))) :=
    hcomm.symm ▸ inferInstance
  exact ⟨q', hsurj, hcomm, isLocalHom_of_comp _ q'⟩

/-- Power series in `n` variables over power series in `m` variables are power series in `m + n`
variables. -/
private theorem nonempty_iterated_mvPowerSeries_equiv (R : Type*) [CommRing R] (n m : ℕ) :
    Nonempty (MvPowerSeries (Fin n) (MvPowerSeries (Fin m) R) ≃+*
      MvPowerSeries (Fin (m + n)) R) := by
  induction n with
  | zero => exact ⟨(MvPowerSeries.isEmptyEquiv (Fin 0) _).toRingEquiv⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    let e' : PowerSeries (MvPowerSeries (Fin n) (MvPowerSeries (Fin m) R)) ≃+*
        PowerSeries (MvPowerSeries (Fin (m + n)) R) :=
      .ofRingHom (PowerSeries.map e.toRingHom) (PowerSeries.map e.symm.toRingHom)
        (by ext; simp) (by ext; simp)
    exact ⟨(MvPowerSeries.finSuccEquiv (MvPowerSeries (Fin m) R) n).toRingEquiv.trans
      (e'.trans (MvPowerSeries.finSuccEquiv R (m + n)).toRingEquiv.symm)⟩

/-- Extending a coefficient map by the same formal variables preserves the property of
carrying a parameter system to part of a parameter system. -/
private theorem parameters_mvPowerSeries_map {R S : Type*} [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [IsRegularLocalRing S] (c : R →+* S) (xs : List R) (zs : List S)
    (hxs : Ideal.ofList xs = maximalIdeal R)
    (hxlen : xs.length = (maximalIdeal R).spanFinrank)
    (hys : Ideal.ofList (xs.map c ++ zs) = maximalIdeal S)
    (hylen : (xs.map c ++ zs).length = (maximalIdeal S).spanFinrank) (n : ℕ) :
    let us := xs.map (MvPowerSeries.C (σ := Fin n)) ++
      List.ofFn (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) R)
    let vs := zs.map (MvPowerSeries.C (σ := Fin n))
    Ideal.ofList us = maximalIdeal (MvPowerSeries (Fin n) R) ∧
      us.length = (maximalIdeal (MvPowerSeries (Fin n) R)).spanFinrank ∧
      Ideal.ofList (us.map (MvPowerSeries.map c) ++ vs) =
        maximalIdeal (MvPowerSeries (Fin n) S) ∧
      (us.map (MvPowerSeries.map c) ++ vs).length =
        (maximalIdeal (MvPowerSeries (Fin n) S)).spanFinrank := by
  dsimp only
  refine ⟨ofList_map_C_append_X R xs hxs n, ?_, ?_, ?_⟩
  · simp [hxlen, (isRegularLocalRing_and_spanFinrank_mvPowerSeries R n).2]
  · have h := ofList_map_C_append_X S (xs.map c ++ zs) hys n
    simpa [List.map_append, List.map_map, Function.comp_def,
      Ideal.ofList_append, sup_assoc, sup_left_comm, sup_comm] using h
  · simp only [List.length_append, List.length_map, List.length_ofFn] at hylen ⊢
    rw [(isRegularLocalRing_and_spanFinrank_mvPowerSeries S n).2, ← hylen]
    lia

/-- Local homomorphisms preserve residue characteristic. -/
@[ega "0 21.1.3" "more general"]
private theorem ringChar_residueField_eq {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    ringChar (ResidueField A) = ringChar (ResidueField B) := by
  let : Algebra (ResidueField A) (ResidueField B) := (ResidueField.map f).toAlgebra
  exact Algebra.ringChar_eq _ _

/-- A Noetherian complete local ring is a quotient of a power series ring, in any larger universe,
over a field in residue characteristic `0` and over a Cohen ring in residue characteristic `p > 0`;
the maximal ideal of the coefficient ring is generated by the residue characteristic. -/
@[ega "0 19.8.8" "more general"]
private theorem exists_refined_presentation (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] :
    ∃ (n : ℕ) (Λ : Type (max u v)) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : IsLocalRing Λ),
      (ringChar (ResidueField A) = 0 → IsField Λ) ∧
      (ringChar (ResidueField A) ≠ 0 → IsCohenRing Λ) ∧
      maximalIdeal Λ = Ideal.span {(ringChar (ResidueField A) : Λ)} ∧
      ∃ q : MvPowerSeries (Fin n) Λ →+* A, Function.Surjective q := by
  let e : ULift.{v} A ≃+* A := ULift.ringEquiv
  have : IsLocalRing (ULift.{v} A) := e.symm.isLocalRing
  have : IsAdicComplete (maximalIdeal (ULift.{v} A)) (ULift.{v} A) :=
    isAdicComplete_maximalIdeal_of_ringEquiv e.symm
  obtain ⟨Λ, _, _, _, -, hpos, hmax, c, -, hres⟩ := hasCoefficientRingHom (ULift.{v} A)
  rw [ringChar_residueField_eq (e : ULift.{v} A →+* A)] at hpos hmax
  obtain ⟨n, y, hy⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (maximalIdeal (ULift.{v} A)))
  obtain ⟨F, hF, -⟩ := exists_surjective_eval₂Hom (maximalIdeal (ULift.{v} A)) y hy c hres
  exact ⟨n, Λ, inferInstance, inferInstance, inferInstance,
    fun h ↦ isField_iff_maximalIdeal_eq.2 (by simp [hmax, h]), hpos, hmax,
    e.toRingHom.comp F, e.surjective.comp hF⟩

/-- Fields and Cohen rings are complete regular local rings with the empty parameter system
or the one-element parameter system consisting of the residue characteristic. -/
private theorem coefficient_parameters {Λ : Type*} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ]
    (p : ℕ) (hfield : p = 0 → IsField Λ) (hcohen : p ≠ 0 → IsCohenRing Λ)
    (hm : maximalIdeal Λ = Ideal.span {(p : Λ)}) :
    IsRegularLocalRing Λ ∧ IsAdicComplete (maximalIdeal Λ) Λ ∧
      Ideal.ofList (if p = 0 then [] else [(p : Λ)]) = maximalIdeal Λ ∧
      (if p = 0 then [] else [(p : Λ)]).length = (maximalIdeal Λ).spanFinrank := by
  by_cases hp : p = 0
  · let : Field Λ := (hfield hp).toField
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · simpa only [maximalIdeal_eq_bot] using IsAdicComplete.bot Λ
    · simp [hp, maximalIdeal_eq_bot]
    · simp [hp, maximalIdeal_eq_bot]
  · have : IsCohenRing Λ := hcohen hp
    have hd : (maximalIdeal Λ).spanFinrank = 1 := by
      exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := Λ)).trans
        (IsDiscreteValuationRing.ringKrullDim_eq_one Λ)
    exact ⟨inferInstance, inferInstance, by simp [hp, hm], by simp [hp, hd]⟩

/-- A coefficient ring as in `exists_refined_presentation` is formally smooth over `ℤ` for the
topology of its maximal ideal. -/
private theorem formallySmoothNAdic_coefficientRing {Λ : Type v} [CommRing Λ] [IsDomain Λ]
    [IsLocalRing Λ] {k : Type*} [Field k] (g : Λ →+* k)
    (hfield : ringChar k = 0 → IsField Λ) (hcohen : ringChar k ≠ 0 → IsCohenRing Λ) :
    RingHom.FormallySmoothNAdic.{u} (algebraMap ℤ Λ) (maximalIdeal Λ) := by
  by_cases hp : ringChar k = 0
  · let : Field Λ := (hfield hp).toField
    have : CharZero k := (CharP.ringChar_zero_iff_CharZero k).1 hp
    have : CharZero Λ := g.charZero
    have := Algebra.formallySmooth_of_perfectField ℚ Λ
    have := Algebra.FormallySmooth.of_isLocalization (R := ℤ) (Rₘ := ℚ) (nonZeroDivisors ℤ)
    have := Algebra.FormallySmooth.comp ℤ ℚ Λ
    exact RingHom.FormallySmoothNAdic.algebraMap ℤ Λ _
  · have := hcohen hp
    exact RingHom.FormallySmoothNAdic.algebraMap_int_of_isCohenRing Λ

/-- A local homomorphism `f : A → B` of Noetherian complete local rings is presented by a map
`Λ[[x]] → Λ'[[y]][[x]]` that is given by a ring map `Λ → Λ'[[y]]` on the coefficients. Here `Λ` and
`Λ'` are fields in residue characteristic `0` and Cohen rings in residue characteristic `p > 0`. -/
private theorem exists_compatible_presentation {A : Type u} {B : Type v} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* B) [IsLocalHom f] :
    ∃ (nA nB : ℕ) (ΛA ΛB : Type (max u v)) (_ : CommRing ΛA) (_ : IsDomain ΛA)
      (_ : IsLocalRing ΛA) (_ : CommRing ΛB) (_ : IsDomain ΛB) (_ : IsLocalRing ΛB)
      (c : ΛA →+* MvPowerSeries (Fin nB) ΛB) (qA : MvPowerSeries (Fin nA) ΛA →+* A)
      (qB : MvPowerSeries (Fin nA) (MvPowerSeries (Fin nB) ΛB) →+* B),
      (ringChar (ResidueField A) = 0 → IsField ΛA) ∧
      (ringChar (ResidueField A) ≠ 0 → IsCohenRing ΛA) ∧
      maximalIdeal ΛA = Ideal.span {(ringChar (ResidueField A) : ΛA)} ∧
      (ringChar (ResidueField A) = 0 → IsField ΛB) ∧
      (ringChar (ResidueField A) ≠ 0 → IsCohenRing ΛB) ∧
      maximalIdeal ΛB = Ideal.span {(ringChar (ResidueField A) : ΛB)} ∧
      Function.Surjective qA ∧ Function.Surjective qB ∧
      qB.comp (MvPowerSeries.map c) = f.comp qA ∧
      IsLocalHom (MvPowerSeries.map (σ := Fin nA) c) := by
  obtain ⟨nA, ΛA, _, _, _, hFA, hCA, hmA, qA, hqA⟩ := exists_refined_presentation.{u, v} A
  obtain ⟨nB, ΛB, _, _, _, hFB, hCB, hmB, qB, hqB⟩ := exists_refined_presentation.{v, u} B
  rw [← ringChar_residueField_eq f] at hFB hCB hmB
  obtain ⟨_, _, -, -⟩ := coefficient_parameters _ hFB hCB hmB
  have : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin nB) ΛB)) (MvPowerSeries (Fin nB) ΛB) :=
    MvPowerSeries.isAdicComplete_maximalIdeal_fin ΛB nB
  have : IsLocalHom qA := IsLocalHom.of_surjective qA hqA
  obtain ⟨φ, hφ⟩ := exists_lift_of_formallySmoothNAdic
    ((formallySmoothNAdic_coefficientRing ((residue A).comp (qA.comp MvPowerSeries.C)) hFA
      hCA).mvPowerSeries_C_comp nA) (algebraMap ℤ (MvPowerSeries (Fin nB) ΛB)) hqB (f.comp qA)
    (Subsingleton.elim _ _)
  obtain ⟨q, hq, hcomm, hlocal⟩ :=
    exists_surjective_adjoin_variables nA qB hqB (f.comp qA) φ hφ
  exact ⟨nA, nB, ΛA, ΛB, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, φ.comp MvPowerSeries.C, qA, q, hFA, hCA, hmA, hFB, hCB, hmB,
    hqA, hq, hcomm, hlocal⟩

/-- Let the maximal ideal of `Λ'` have the empty parameter system for `p = 0` and that of `p`
otherwise. The images of the latter under `Λ → Λ'[[y]]` and the variables form a parameter system of
`Λ'[[y]]`. -/
private theorem parameters_map_append_X {Λ Λ' : Type*} [CommRing Λ] [CommRing Λ']
    [IsRegularLocalRing Λ'] (p : ℕ)
    (hspan : Ideal.ofList (if p = 0 then [] else [(p : Λ')]) = maximalIdeal Λ')
    (hlen : (if p = 0 then [] else [(p : Λ')]).length = (maximalIdeal Λ').spanFinrank) (n : ℕ)
    (c : Λ →+* MvPowerSeries (Fin n) Λ') :
    let ts : List Λ := if p = 0 then [] else [(p : Λ)]
    let ys : List (MvPowerSeries (Fin n) Λ') := List.ofFn MvPowerSeries.X
    Ideal.ofList (ts.map c ++ ys) = maximalIdeal (MvPowerSeries (Fin n) Λ') ∧
      (ts.map c ++ ys).length = (maximalIdeal (MvPowerSeries (Fin n) Λ')).spanFinrank := by
  intro ts ys
  have hmap : ts.map c =
      (if p = 0 then [] else [(p : Λ')]).map (MvPowerSeries.C (σ := Fin n)) := by
    by_cases hp : p = 0 <;> simp [ts, hp]
  rw [hmap]
  refine ⟨ofList_map_C_append_X Λ' _ hspan n, ?_⟩
  simp only [List.length_append, List.length_map, List.length_ofFn, ys]
  rw [hlen, (isRegularLocalRing_and_spanFinrank_mvPowerSeries Λ' n).2]

/-- Let `Λ` and `Λ'` be fields for `q = 0` and Cohen rings with maximal ideal `(q)` for `q > 0`.
Then `Λ[[x]]` and `Λ'[[y]][[x]]` are power series rings over such rings, and the list of `q`, if
`q > 0`, and the variables of `Λ[[x]]` begins with `q`. -/
private theorem exists_equiv_mvPowerSeries {Λ Λ' : Type w} [CommRing Λ] [IsDomain Λ]
    [IsLocalRing Λ] [CommRing Λ'] [IsDomain Λ'] [IsLocalRing Λ'] (q n n' : ℕ)
    (hF : q = 0 → IsField Λ) (hC : q ≠ 0 → IsCohenRing Λ)
    (hm : maximalIdeal Λ = Ideal.span {(q : Λ)}) (hF' : q = 0 → IsField Λ')
    (hC' : q ≠ 0 → IsCohenRing Λ') (hm' : maximalIdeal Λ' = Ideal.span {(q : Λ')}) :
    (q = 0 → ∃ (nR nS : ℕ) (kR kS : Type w) (_ : Field kR) (_ : Field kS),
      Nonempty (MvPowerSeries (Fin n) Λ ≃+* MvPowerSeries (Fin nR) kR) ∧
      Nonempty (MvPowerSeries (Fin n) (MvPowerSeries (Fin n') Λ') ≃+*
        MvPowerSeries (Fin nS) kS)) ∧
    (∀ p : ℕ, 0 < p → q = p → ∃ (nR nS : ℕ) (ΛR ΛS : Type w)
      (_ : CommRing ΛR) (_ : IsDomain ΛR) (_ : IsCohenRing ΛR)
      (_ : CommRing ΛS) (_ : IsDomain ΛS) (_ : IsCohenRing ΛS),
      Nonempty (MvPowerSeries (Fin n) Λ ≃+* MvPowerSeries (Fin nR) ΛR) ∧
      Nonempty (MvPowerSeries (Fin n) (MvPowerSeries (Fin n') Λ') ≃+*
        MvPowerSeries (Fin nS) ΛS) ∧
      maximalIdeal ΛR = Ideal.span {(p : ΛR)} ∧ maximalIdeal ΛS = Ideal.span {(p : ΛS)} ∧
      ∃ xs', (if q = 0 then [] else [(q : Λ)]).map MvPowerSeries.C ++ List.ofFn MvPowerSeries.X =
        (p : MvPowerSeries (Fin n) Λ) :: xs') := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · let : Field Λ := (hF hq).toField
    let : Field Λ' := (hF' hq).toField
    exact ⟨n, n' + n, Λ, Λ', inferInstance, inferInstance, ⟨RingEquiv.refl _⟩,
      nonempty_iterated_mvPowerSeries_equiv Λ' n n'⟩
  · rintro p hpos rfl
    have : IsCohenRing Λ := hC hpos.ne'
    have : IsCohenRing Λ' := hC' hpos.ne'
    exact ⟨n, n' + n, Λ, Λ', inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, ⟨RingEquiv.refl _⟩,
      nonempty_iterated_mvPowerSeries_equiv Λ' n n', hm, hm', List.ofFn MvPowerSeries.X,
      by simp [hpos.ne']⟩

/-- **Stacks 07NN.** A local homomorphism `A → B` of Noetherian complete local rings admits
a commutative presentation by surjections from power series rings `R` and `S`. According to the
residue characteristic, these are power series rings over fields or over Cohen rings. The map
`R → S` carries a regular system of parameters to part of one, is flat, and has regular closed
fibre. -/
@[stacks 07NN,
  ega "0 19.8.8" "more general",
  sga "2 IV 4.8" "more general",
  sga "2 IX 2.3" "more general"]
theorem exists_powerSeries_presentation_of_isLocalHom
    {A : Type u} {B : Type v}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* B) [IsLocalHom f] :
    ∃ (R S : Type (max u v)) (_ : CommRing R) (_ : IsRegularLocalRing R)
      (_ : IsAdicComplete (maximalIdeal R) R)
      (_ : CommRing S) (_ : IsRegularLocalRing S)
      (_ : IsAdicComplete (maximalIdeal S) S)
      (g : R →+* S) (qA : R →+* A) (qB : S →+* B),
      Function.Surjective qA ∧ Function.Surjective qB ∧
      IsLocalHom g ∧ IsLocalHom qA ∧ IsLocalHom qB ∧
      f.comp qA = qB.comp g ∧
      (∃ (xs : List R) (ys : List S) (zs : List S),
        Ideal.ofList xs = maximalIdeal R ∧
        xs.length = (maximalIdeal R).spanFinrank ∧
        Ideal.ofList ys = maximalIdeal S ∧
        ys.length = (maximalIdeal S).spanFinrank ∧
        ys = xs.map g ++ zs ∧
        (ringChar (ResidueField A) = 0 →
          ∃ (nR nS : ℕ) (kR kS : Type (max u v)) (_ : Field kR) (_ : Field kS),
            Nonempty (R ≃+* MvPowerSeries (Fin nR) kR) ∧
            Nonempty (S ≃+* MvPowerSeries (Fin nS) kS)) ∧
        (∀ p : ℕ, 0 < p → ringChar (ResidueField A) = p →
          ∃ (nR nS : ℕ) (ΛR ΛS : Type (max u v))
            (_ : CommRing ΛR) (_ : IsDomain ΛR) (_ : IsCohenRing ΛR)
            (_ : CommRing ΛS) (_ : IsDomain ΛS) (_ : IsCohenRing ΛS),
            Nonempty (R ≃+* MvPowerSeries (Fin nR) ΛR) ∧
            Nonempty (S ≃+* MvPowerSeries (Fin nS) ΛS) ∧
            maximalIdeal ΛR = Ideal.span {(p : ΛR)} ∧
            maximalIdeal ΛS = Ideal.span {(p : ΛS)} ∧
            ∃ xs', xs = (p : R) :: xs')) ∧
      letI : Algebra R S := g.toAlgebra
      Module.Flat R S ∧
        IsRegularLocalRing (S ⧸ Ideal.map g (maximalIdeal R)) := by
  obtain ⟨nA, nB, ΛA, ΛB, _, _, _, _, _, _, c, qA, qB, hFA, hCA, hmA, hFB, hCB, hmB, hqA, hqB,
    hcomm, _⟩ := exists_compatible_presentation f
  obtain ⟨_, _, hspanA, hlenA⟩ := coefficient_parameters _ hFA hCA hmA
  obtain ⟨_, _, hspanB, hlenB⟩ := coefficient_parameters _ hFB hCB hmB
  let R := MvPowerSeries (Fin nA) ΛA
  let S₀ := MvPowerSeries (Fin nB) ΛB
  let S := MvPowerSeries (Fin nA) S₀
  have : IsRegularLocalRing R := (isRegularLocalRing_and_spanFinrank_mvPowerSeries ΛA nA).1
  have : IsRegularLocalRing S₀ := (isRegularLocalRing_and_spanFinrank_mvPowerSeries ΛB nB).1
  have : IsRegularLocalRing S := (isRegularLocalRing_and_spanFinrank_mvPowerSeries S₀ nA).1
  have : IsAdicComplete (maximalIdeal R) R := MvPowerSeries.isAdicComplete_maximalIdeal_fin ΛA nA
  have : IsAdicComplete (maximalIdeal S₀) S₀ := MvPowerSeries.isAdicComplete_maximalIdeal_fin ΛB nB
  have : IsAdicComplete (maximalIdeal S) S := MvPowerSeries.isAdicComplete_maximalIdeal_fin S₀ nA
  let g : R →+* S := MvPowerSeries.map c
  obtain ⟨hs₀, hl₀⟩ := parameters_map_append_X _ hspanB hlenB nB c
  obtain ⟨hxs, hxlen, hys, hylen⟩ :=
    parameters_mvPowerSeries_map c _ _ hspanA hlenA hs₀ hl₀ nA
  exact ⟨R, S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g, qA, qB, hqA, hqB, inferInstance, IsLocalHom.of_surjective qA hqA,
    IsLocalHom.of_surjective qB hqB, hcomm.symm,
    ⟨_, _, _, hxs, hxlen, hys, hylen, rfl,
      exists_equiv_mvPowerSeries _ nA nB hFA hCA hmA hFB hCB hmB⟩,
    flat_and_regular_fibre_of_parameters g _ _ hxs hxlen hys hylen⟩
