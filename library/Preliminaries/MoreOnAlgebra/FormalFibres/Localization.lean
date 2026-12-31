/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormalFibres/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.FlatQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Mathlib
public import Preliminaries.CommutativeAlgebra.AdicCompletion.CompletionMap
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuasiFinite
public import Preliminaries.MoreOnAlgebra.GRing.Criteria
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Formal fibres and localization

Let `P` be a property of ring maps that ascends along regular maps and descends along faithfully
flat ones.  Then a Noetherian ring is a `P`-ring if and only if the formal fibres of its
localizations at maximal ideals have `P`.

## Main definitions

* `RingMapProperty.RegularAscent`: the property ascends along regular maps.
* `RingMapProperty.FaithfullyFlatDescent`: the property descends along faithfully flat maps.
* `DCAG.FormalFibres.completionRingEquiv`: isomorphic local rings have isomorphic completions.

## Main results

* `isPRing_iff_formalFibersHave_localization_maximal`: a `P`-ring is recognized at its maximal
  ideals.
* `DCAG.FormalFibres.isMaximal_under_adicCompletion`: the maximal ideals of a completion.
* `DCAG.FormalFibres.flat_localization_adicCompletion`: a local ring of a completion at a maximal
  ideal is flat over the local ring below, with the same residue field.

## References

* [Stacks Project, Tag 0BIU](https://stacks.math.columbia.edu/tag/0BIU)
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x

namespace DCAG.FormalFibres

/-! ### Completions of local rings -/

/-- The map of adic completions at the maximal ideals induced by a local homomorphism of
Noetherian local rings is again local. -/
lemma adicCompletionMap_isLocalHom {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] (f : A →+* B) [IsLocalHom f] :
    IsLocalHom (adicCompletionMap f (maximalIdeal A) (maximalIdeal B)
      (map_maximalIdeal_le f)) := by
  apply ((IsLocalRing.local_hom_TFAE _).out 3 1).mp
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map,
    adicCompletionMap_comp_algebraMap, ← Ideal.map_map]
  exact (Ideal.map_mono (map_maximalIdeal_le f)).trans
    (AdicCompletion.maximalIdeal_eq_map (R := B)).ge

/-- The formal fibres of a local ring `A` have `P` if and only if `P` holds for the fibre of the
completion of `A` at each prime, over the residue field there. -/
lemma formalFibersHaveAt_iff
    (P : RingMapProperty.{max u v, max u v w})
    (A : Type u) [CommRing A] [IsLocalRing A] :
    FormalFibersHaveAt.{u, v, w} P A ↔
      ∀ q : PrimeSpectrum A,
        P.Holds.{u, u, v, w} (algebraMap q.asIdeal.ResidueField
          (q.asIdeal.Fiber (AdicCompletion (maximalIdeal A) A))) :=
  forall_congr' fun _ ↦ P.holds_includeRight_iff.{v, w, u, u, u} A _ _

/-- The isomorphism of adic completions at the maximal ideals induced by an isomorphism of local
rings. -/
noncomputable def completionRingEquiv {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B := by
  letI : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm e.left_inv
  letI : IsLocalHom e.symm.toRingHom := isLocalHom_of_leftInverse e e.right_inv
  exact RingEquiv.ofRingHom
    (adicCompletionMap e.toRingHom _ _ (map_maximalIdeal_le e.toRingHom))
    (adicCompletionMap e.symm.toRingHom _ _
      (map_maximalIdeal_le e.symm.toRingHom))
    (by
      rw [adicCompletionMap_comp _ _ _ _ _ _ _ (by simp)]
      simpa using adicCompletionMap_id (maximalIdeal B) _)
    (by
      rw [adicCompletionMap_comp _ _ _ _ _ _ _ (by simp)]
      simpa using adicCompletionMap_id (maximalIdeal A) _)

/-- `completionRingEquiv e` is compatible with the maps from the uncompleted rings. -/
lemma completionRingEquiv_algebraMap {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) (a : A) :
    completionRingEquiv e (algebraMap A _ a) = algebraMap B _ (e a) := by
  let : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm e.left_inv
  exact congrArg (fun f : A →+* AdicCompletion (maximalIdeal B) B ↦ f a)
    (adicCompletionMap_comp_algebraMap e.toRingHom _ _ (map_maximalIdeal_le e.toRingHom))

/-- Having `P` formal fibres transports along an isomorphism of local rings. -/
lemma formalFibersHaveAt_of_ringEquiv
    (P : RingMapProperty.{max u v w, max u v w x})
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B)
    (h : FormalFibersHaveAt.{u, max v w, x} P A) :
    FormalFibersHaveAt.{v, max u w, x} P B := by
  rw [formalFibersHaveAt_iff] at h ⊢
  intro q
  let p : PrimeSpectrum A := ⟨q.asIdeal.comap e.toRingHom, inferInstance⟩
  obtain ⟨E, hE⟩ := exists_fiber_ringEquiv e (completionRingEquiv e)
    (completionRingEquiv_algebraMap e) q.asIdeal
  exact (P.holds_congr.{w, x, u, u, v, v}
    (Ideal.residueFieldRingEquiv p.asIdeal q.asIdeal e rfl) E hE).mp (h p)

/-- The fibre of a localization over a prime of the base is geometrically regular over the
residue field there. -/
@[ega "IV 7.3.19" "more general"]
lemma isGeometricallyRegular_fiber_of_isLocalization
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (p : PrimeSpectrum R) :
    Algebra.IsGeometricallyRegular p.asIdeal.ResidueField (p.asIdeal.Fiber S) := by
  constructor
  intro K _ _ _
  let : Algebra R K := ((algebraMap p.asIdeal.ResidueField K).comp
    (algebraMap R p.asIdeal.ResidueField)).toAlgebra
  let : IsScalarTower R p.asIdeal.ResidueField K := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra S (K ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  let : IsLocalization (Algebra.algebraMapSubmonoid K M) (K ⊗[R] S) :=
    (Algebra.isLocalization_iff_isPushout M S).mpr inferInstance
  let : IsRegularRing (K ⊗[R] S) :=
    isRegularRing_of_isLocalization (Algebra.algebraMapSubmonoid K M)
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange R p.asIdeal.ResidueField K K S).symm.toRingEquiv

end DCAG.FormalFibres

/-! ### Recognizing `P`-rings at the maximal ideals -/

/-- The property `P` ascends along regular maps: for flat maps `A → B → C` of Noetherian rings, if
the fibres of `B` over `A` have `P` and the fibres of `C` over `B` are geometrically regular, then
the fibres of `C` over `A` have `P`. -/
def RingMapProperty.RegularAscent (P : RingMapProperty.{u, max u v}) : Prop :=
  ∀ (A B C : Type u)
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing C]
    [Module.Flat A B] [Module.Flat B C],
    (∀ p : PrimeSpectrum A,
      P.Holds.{u, u, u, v} (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber B))) →
    (∀ q : PrimeSpectrum B,
      Algebra.IsGeometricallyRegular q.asIdeal.ResidueField (q.asIdeal.Fiber C)) →
    ∀ p : PrimeSpectrum A,
      P.Holds.{u, u, u, v} (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber C))

/-- The property `P` descends along faithfully flat maps: for maps `A → B → C` of Noetherian rings
with `B` flat over `A` and `C` faithfully flat over `B`, if the fibres of `C` over `A` have `P`,
then so do those of `B`. -/
@[ega "IV 7.3.4" "special case"]
def RingMapProperty.FaithfullyFlatDescent (P : RingMapProperty.{u, max u v}) : Prop :=
  ∀ (A B C : Type u)
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing C]
    [Module.Flat A B] [Module.FaithfullyFlat B C],
    (∀ p : PrimeSpectrum A,
      P.Holds.{u, u, u, v} (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber C))) →
    ∀ p : PrimeSpectrum A,
      P.Holds.{u, u, u, v} (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber B))

/-- Let `A → B` be a flat local map of Noetherian local rings.  If the fibres over `A` of the
completion of `B` have `P`, then so do the formal fibres of `A`. -/
private lemma formalFibersHaveAt_of_flat
    {P : RingMapProperty.{u, max u v}} (hD : P.FaithfullyFlatDescent)
    {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [Module.Flat A B] [IsLocalHom (algebraMap A B)]
    (h : ∀ p : PrimeSpectrum A, P.Holds.{u, u, u, v} (algebraMap p.asIdeal.ResidueField
      (p.asIdeal.Fiber (AdicCompletion (maximalIdeal B) B)))) :
    FormalFibersHaveAt.{u, u, v} P A := by
  let f := algebraMap A B
  let D := AdicCompletion (maximalIdeal A) A
  let T := AdicCompletion (maximalIdeal B) B
  let : Algebra D T := (adicCompletionMap f _ _ (map_maximalIdeal_le f)).toAlgebra
  have : IsScalarTower A D T := .of_algebraMap_eq' <|
    (IsScalarTower.algebraMap_eq A B T).trans
      (adicCompletionMap_comp_algebraMap f _ _ (map_maximalIdeal_le f)).symm
  have : Module.Flat D T := RingHom.flat_algebraMap_iff.mp <|
    (adicCompletionMap_flat_iff f).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : IsLocalHom (algebraMap D T) := DCAG.FormalFibres.adicCompletionMap_isLocalHom f
  have : Module.FaithfullyFlat D T := .of_flat_of_isLocalHom
  exact (DCAG.FormalFibres.formalFibersHaveAt_iff P A).mpr (hD A D T h)

/-- If the formal fibres of `A` have `P`, then so do the fibres over `A` of the completion of a
local ring of the completion of `A`. -/
private lemma holds_fiber_completion_localization
    {P : RingMapProperty.{u, max u v}} (hC : P.RegularAscent)
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (hA : FormalFibersHaveAt.{u, u, v} P A)
    (q : Ideal (AdicCompletion (maximalIdeal A) A)) [q.IsPrime] (p : PrimeSpectrum A) :
    P.Holds.{u, u, u, v} (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))) := by
  let B := AdicCompletion (maximalIdeal A) A
  have hBq := hC A B (Localization.AtPrime q)
    ((DCAG.FormalFibres.formalFibersHaveAt_iff P A).mp hA)
    (DCAG.FormalFibres.isGeometricallyRegular_fiber_of_isLocalization q.primeCompl)
  have hreg := (isGRing_of_isPrecomplete_maximalIdeal B).2 q
  rw [RingHom.isRegular_algebraMap_iff] at hreg
  exact hC A (Localization.AtPrime q) _ hBq (fun r ↦ (hreg.2 r.asIdeal).2) p

/-- If the formal fibres of `A` have `P`, then so do those of the local rings of `A`. -/
private lemma formalFibersHaveAt_localization
    {P : RingMapProperty.{u, max u v}} (hC : P.RegularAscent) (hD : P.FaithfullyFlatDescent)
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (hA : FormalFibersHaveAt.{u, u, v} P A) (p : PrimeSpectrum A) :
    FormalFibersHaveAt.{u, u, v} P (Localization.AtPrime p.asIdeal) := by
  let B := AdicCompletion (maximalIdeal A) A
  have : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B) p
  have : q.asIdeal.LiesOver p.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
  let Ap := Localization.AtPrime p.asIdeal
  let Bq := Localization.AtPrime q.asIdeal
  let : Algebra Ap Bq := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  have : IsScalarTower A Ap (AdicCompletion (maximalIdeal Bq) Bq) := .to₁₂₄ A Ap Bq _
  refine formalFibersHaveAt_of_flat (B := Bq) hD fun r ↦ ?_
  have h := holds_fiber_completion_localization hC hA q.asIdeal ⟨r.asIdeal.under A, inferInstance⟩
  exact (holds_fiber_localization_iff.{u, u, v} P A Ap (AdicCompletion (maximalIdeal Bq) Bq)
    p.asIdeal.primeCompl r).mp h

/-- If the formal fibres of the localizations of `R` at maximal ideals have `P`, then `R` is a
`P`-ring. -/
private lemma isPRingAt_of_formalFibersHaveAt_maximal
    {P : RingMapProperty.{u, max u v}} (hC : P.RegularAscent) (hD : P.FaithfullyFlatDescent)
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      FormalFibersHaveAt.{u, u, v} P (Localization.AtPrime m)) :
    IsPRingAt.{u, u, v} P R := by
  refine ⟨inferInstance, fun p ↦ ?_⟩
  obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  have : m.IsMaximal := hm
  let A := Localization.AtPrime m
  let q : Ideal A := p.asIdeal.map (algebraMap R A)
  have : q.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime m (S := A) hpm
  have hqp : q.comap (algebraMap R A) = p.asIdeal :=
    Ideal.under_map_of_isLocalizationAtPrime m (S := A) hpm
  let Aq := Localization.AtPrime q
  have : IsLocalization.AtPrime Aq p.asIdeal := by
    simpa only [hqp] using IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      m.primeCompl (T := Aq) q
  let e : Aq ≃+* Localization.AtPrime p.asIdeal :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl Aq (Localization.AtPrime p.asIdeal)).toRingEquiv
  exact DCAG.FormalFibres.formalFibersHaveAt_of_ringEquiv.{u, u, u, v} P e
    (formalFibersHaveAt_localization hC hD A (h m) ⟨q, inferInstance⟩)

/-- Let `P` be a property of ring maps that ascends along regular maps and descends along
faithfully flat ones.  A Noetherian ring is a `P`-ring if and only if the formal fibres of its
localizations at maximal ideals have `P`. -/
@[stacks 0BIU]
theorem isPRing_iff_formalFibersHave_localization_maximal
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (P : RingMapProperty.{max u v, max u v w})
    (hC : RingMapProperty.RegularAscent.{max u v, w} P)
    (hD : RingMapProperty.FaithfullyFlatDescent.{max u v, w} P) :
    IsPRingAt.{u, v, w} P R ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        FormalFibersHaveAt.{u, v, w} P
          (Localization.AtPrime m) := by
  constructor
  · exact fun h m hm ↦ h.2 ⟨m, hm.isPrime⟩
  · intro h
    let R' := ULift.{v} R
    let e : R' ≃+* R := ULift.ringEquiv
    have : IsNoetherianRing R' :=
      isNoetherianRing_of_surjective R R' e.symm.toRingHom e.symm.surjective
    have h' : ∀ (m : Ideal R') [m.IsMaximal],
        FormalFibersHaveAt.{max u v, max u v, w} P (Localization.AtPrime m) := by
      intro m hm
      let m₀ : Ideal R := m.comap e.symm.toRingHom
      have : m₀.IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
      exact DCAG.FormalFibres.formalFibersHaveAt_of_ringEquiv.{u, max u v, 0, w} P
        (Localization.localRingEquiv m₀ m e.symm rfl) (h m₀)
    have hR' := isPRingAt_of_formalFibersHaveAt_maximal hC hD R' h'
    refine ⟨inferInstance, fun p ↦ ?_⟩
    let p' : PrimeSpectrum R' := PrimeSpectrum.comap e.toRingHom p
    exact DCAG.FormalFibres.formalFibersHaveAt_of_ringEquiv.{max u v, u, 0, w} P
      (Localization.localRingEquiv p'.asIdeal p.asIdeal e rfl) (hR'.2 p')

/-! ### Maximal ideals of a completion -/

namespace DCAG.FormalFibres

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)

/-- Every element of the completion is congruent to one of `A` modulo the image of `I`. -/
private lemma exists_sub_algebraMap_mem (b : AdicCompletion I A) :
    ∃ a : A, b - algebraMap A _ a ∈ I.map (algebraMap A (AdicCompletion I A)) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I b)
  refine ⟨a, ?_⟩
  rw [← AdicCompletion.ker_evalOneₐ_eq_map I I.fg_of_isNoetherianRing]
  exact (map_sub (AdicCompletion.evalOneₐ I) _ _).trans (sub_eq_zero.mpr ha.symm)

private lemma map_le_of_isMaximal (q : Ideal (AdicCompletion I A)) [q.IsMaximal] :
    I.map (algebraMap A (AdicCompletion I A)) ≤ q :=
  have := AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  (IsAdicComplete.le_jacobson_bot _).trans (by
    simpa [Ideal.jacobson_bot] using Ring.jacobson_le_of_isMaximal q)

/-- A maximal ideal `q` of the `I`-adic completion of a Noetherian ring `A` lies over a maximal
ideal of `A` that contains `I` and generates `q`. -/
theorem isMaximal_under_adicCompletion (q : Ideal (AdicCompletion I A)) [q.IsMaximal] :
    let p := q.under A
    p.IsMaximal ∧ I ≤ p ∧
      p.map (algebraMap A (AdicCompletion I A)) = q := by
  have hI := map_le_of_isMaximal I q
  have hIp : I ≤ q.under A := Ideal.map_le_iff_le_comap.mp hI
  refine ⟨?_, hIp, (Ideal.map_le_iff_le_comap.mpr le_rfl).antisymm fun b hb ↦ ?_⟩
  · let := Ideal.Quotient.field q
    have hs : Function.Surjective ((Ideal.Quotient.mk q).comp (algebraMap A _)) := fun y ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem I b
      exact ⟨a, (Ideal.Quotient.eq.mpr (hI ha)).symm⟩
    have := RingHom.ker_isMaximal_of_surjective _ hs
    rwa [← RingHom.comap_ker, Ideal.mk_ker] at this
  · obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem I b
    have haq : a ∈ q.under A := by simpa using q.sub_mem hb (hI ha)
    simpa using Ideal.add_mem _ (Ideal.map_mono hIp ha) (Ideal.mem_map_of_mem _ haq)

/-- Let `q` be a maximal ideal of the `I`-adic completion of a Noetherian ring `A`, over `p`.  The
local ring of the completion at `q` is flat over `Aₚ`, its maximal ideal is generated by that of
`Aₚ`, and the residue fields agree. -/
@[ega "IV 7.3.19" "partial"]
theorem flat_localization_adicCompletion
    (q : Ideal (AdicCompletion I A)) [q.IsMaximal] :
    let p := q.under A
    let R := Localization.AtPrime p
    let S := Localization.AtPrime q
    letI : Algebra R S := Localization.AtPrime.algebraOfLiesOver p q
    Module.Flat R S ∧
      Ideal.map (algebraMap R S) (maximalIdeal R) = maximalIdeal S ∧
      Function.Bijective (ResidueField.map (algebraMap R S)) := by
  dsimp only
  let p := q.under A
  obtain ⟨-, -, hpq⟩ := isMaximal_under_adicCompletion I q
  let S := Localization.AtPrime q
  let : Algebra (Localization.AtPrime p) S := Localization.AtPrime.algebraOfLiesOver p q
  refine ⟨inferInstance, ?_, RingHom.injective _, ?_⟩
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq A (AdicCompletion I A) S, ← Ideal.map_map, hpq,
      Localization.AtPrime.map_eq_maximalIdeal]
  · change Function.Surjective
      (Ideal.ResidueField.map p q (algebraMap A (AdicCompletion I A)) rfl)
    intro y
    obtain ⟨b, rfl⟩ := q.algebraMap_residueField_surjective y
    obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem I b
    refine ⟨algebraMap A p.ResidueField a, ?_⟩
    rw [Ideal.ResidueField.map_algebraMap]
    exact (sub_eq_zero.mp ((map_sub (algebraMap _ q.ResidueField) _ _).symm.trans
      (Ideal.algebraMap_residueField_eq_zero.mpr (map_le_of_isMaximal I q ha)))).symm

end DCAG.FormalFibres
