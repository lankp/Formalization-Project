/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Affine.FiniteKoszul
import FourierMukai.WeakApproximability.Affine.KoszulGeneration
import FourierMukai.WeakApproximability.Affine.ModuleDerivedCategory
import FourierMukai.WeakApproximability.Affine.SupportedApproximation
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Weak approximability of the derived category with supports of a ring

**[LP26], Corollary 1.2** (`cor:weak_approx_spaces`), affine base case, which is
[Nee24, Theorem 3.2(iv)] for `Spec A` and `Z = V(I)` with `I` finitely generated: the full
subcategory `D_{V(I)}(A)` of `D(A)`, AxiomMath's `Dualizing.PowerTorsionDerivedCategory A I hI`
(StacksFrontier, Stacks 0A6N), is weakly approximable ([LP26, Definition 2.1],
`def:weak_approx`), witnessed by the Koszul object `K(f₁, …, fₙ)` of generators of `I`, the
standard `t`-structure and a bound.

The approximation is by the free cover of `H⁰` and the simultaneous Koszul factorization; the
Koszul object is compact in `D_{V(I)}(A)` because the inclusion in `D(A)` preserves coproducts
and `A[0]` is compact in `D(A)`.

## Main results

* `RelativeWeakApprox.Affine.satisfiesPaperWA_principalSupported`: the principal case
  `I = (f)`, given the compactness of `A[0]`.
* `RelativeWeakApprox.Affine.satisfiesPaperWA_idealSupported_of_isCompactAb`: the case of a
  finite list of generators, given the compactness of `A[0]`.
* `RelativeWeakApprox.Affine.satisfiesPaperWA_idealSupported`,
  `RelativeWeakApprox.Affine.satisfiesPaperWA_of_fg`: the same for every finite list and every
  finitely generated ideal, with no hypothesis.

The transport to AxiomMath's `D_{qc,V(I)}(Spec A)` is
`RelativeFM.Spaces.Affine.exists_satisfiesPaperWA_dqcSupported`
(`FourierMukai/AlgebraicSpace/Affine/WeakApprox.lean`).

## References

* [Nee24, Theorem 3.2(iv), Section 7]
* [LP26, Corollary 1.2, Definition 2.1]
-/

@[expose] public section

namespace RelativeWeakApprox.Affine

open RelativeFM
open Ideal (fg_span_singleton)
open Dualizing (derivedPowerTorsionProperty PowerTorsionDerivedCategory)
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe u

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- Weak approximation data on `D_{V(f)}(A)` with generator `K(f)`, given the compactness of
`A[0]`. -/
noncomputable def principalSupportedPaperData (A : Type u) [CommRing A] (f : A)
    (hAc : IsCompactAb (ringObject A)) :
    PaperM2.PaperWeakApproximationData (PowerTorsionDerivedCategory.{u, u} A (Ideal.span {f})
        (fg_span_singleton f)) :=
  koszulSupportedPaperDataOfH0Cover' A f hAc
    (idealSupportedH0Cover_supportedGenerator A f)

/-- `D_{V(f)}(A)` is weakly approximable, given the compactness of `A[0]`. -/
theorem satisfiesPaperWA_principalSupported (A : Type u) [CommRing A] (f : A)
    (hAc : IsCompactAb (ringObject A)) :
    PaperM2.SatisfiesPaperWA (PowerTorsionDerivedCategory.{u, u} A (Ideal.span {f})
        (fg_span_singleton f)) :=
  ⟨principalSupportedPaperData A f hAc⟩

section FiniteList

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

/-- Every object of `D_{V(f₁,…,fₙ)}(A)` in `D^{≤0}` receives an `H⁰`-epimorphism from an object of
`D^{≤0}` in the envelope of `K(f₁, …, fₙ)` ([Nee24, Lemma 7.6]).  The coproduct of the Koszul
objects is taken in `D(A-Mod)`, which has `Type u`-indexed coproducts by AxiomMath's
`Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory` (StacksFrontier,
`Homology/DerivedCategory/LocallySmall.lean`; [Stacks, Tag 07D9]). -/
theorem idealSupportedH0Cover_koszulListData (A : Type u) [CommRing A] (fs : List A)
    (N : ℤ) (hN : 0 < N) :
    IdealSupportedH0Cover A _ (functionIdeal_fg A fs)
      ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩ N := by
  let G : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) :=
    ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩
  intro F hF
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let M : Type u := H0.obj F.obj
  obtain ⟨ψ, hψepi⟩ := exists_epi_homologyMap_singleFree A F.obj
  let basis : ∀ i : M, ringObject A ⟶
      DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).obj ((ModuleCat.free A).obj M)) := fun i =>
    DerivedCategory.Q.map ((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).map (freeBasisMap A i))
  choose ns hlen hpos β hβ using fun i : M =>
    exists_koszulList_factorization A fs F.property (basis i ≫ ψ)
  let C : M → AffineD A := fun i => (koszulListData A (fs.zip (ns i))).obj
  have : HasCoproducts.{u} (AffineD A) :=
    Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory (ModuleCat.{u} A)
  let α : ∐ C ⟶ F.obj := Sigma.desc β
  let P₀ : ObjectProperty (AffineD A) := shiftInterval G.obj 0 0
  have hEamb : Coprod P₀ (∐ C) := by
    let pres : ColimitPresentation (Discrete M) (∐ C) :=
      { diag := Discrete.functor C
        ι := (colimit.cocone (Discrete.functor C)).ι
        isColimit := colimit.isColimit _ }
    exact Coprod.of_colimitPresentation
      (pres.reindex (Discrete.equivalence (equivShrink.{u + 1} M)).inverse)
      (fun j => koszulList_power_coprod fs (ns _) (hlen _))
  have hsupp : derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)
      (∐ C) :=
    derivedPowerTorsionProperty_of_ambient_coprod_interval A _ _ G 0 0 hEamb
  let E : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) :=
    ⟨(∐ C), hsupp⟩
  have hEpre : Coprod (P₀.inverseImage
      (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι) E := by
    apply supported_coprod_preimage_of_ambient A _ _ P₀ _ hEamb
    intro Y hY
    exact derivedPowerTorsionProperty_of_ambient_coprod_interval A _ _ G 0 0 hY
  have hEcop : Coprod (shiftInterval G 0 0) E := by
    rw [← shiftInterval_inverseImage A _ _ G 0 0]
    exact hEpre
  have hEnv : envelope G (-N) N E := by
    apply envelope_mono G (a := 0) (b := 0) (a' := -N) (b' := N) (by omega) (by omega)
    exact ObjectProperty.le_retractClosure _ E hEcop
  have hEb : (powerTorsionStandardTStructure A _ (functionIdeal_fg A fs)).le 0 E := by
    let t₀ := powerTorsionStandardTStructure A _ (functionIdeal_fg A fs)
    let (J : Type (u + 1)) : (t₀.le 0).IsClosedUnderColimitsOfShape (Discrete J) :=
      TStructure.le_isClosedUnderColimitsOfShape t₀ 0 (Discrete J)
    let : (t₀.le 0).IsTriangulatedClosed₂ := TStructure.le_isTriangulatedClosed₂ t₀ 0
    refine Coprod.le (Q := t₀.le 0) ?_ E hEcop
    rintro Y ⟨k, hk₀, hk₁, ⟨e⟩⟩
    have hk : k = 0 := by omega
    subst k
    apply (t₀.le 0).prop_of_iso e.symm
    have hG0 : (powerTorsionStandardTStructure A _ (functionIdeal_fg A fs)).le 0 G :=
      (koszulListData A (unitExponents A fs)).mem_le_zero
    exact (t₀.le 0).prop_of_iso
      ((shiftFunctorZero (PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs)) ℤ
        ).symm.app _) hG0
  let qfree' : E ⟶ F := (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.preimage α
  refine ⟨E, qfree', hEnv, hEb, ?_⟩
  have hαepi : Epi (H0.map α) := epi_homologyMap_sigmaDesc A ψ hψepi C
    (fun i => (koszulListData A (fs.zip (ns i))).second) β hβ
  change Epi (H0.map ((derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map qfree'))
  have hq : (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map qfree' = α := by
    simpa [qfree'] using (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map_preimage
      (X := E) (Y := F) α
  rw [hq]
  exact hαepi

/-- `K(f₁, …, fₙ)` detects zero on `D_{V(f₁,…,fₙ)}(A)`: an object with no nonzero map from its
shifts is zero. -/
lemma isZero_idealSupported_of_ambient_detection
    (A : Type u) [CommRing A] (fs : List A)
    {F : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs)}
    (h : ∀ k : ℤ, ∀ g :
      (⟨(koszulListData A (unitExponents A fs)).obj,
        koszulListData_unitExponents_supported A fs⟩ :
        PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs))⟦k⟧ ⟶ F, g = 0) :
    IsZero F := by
  let G : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) :=
    ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩
  have hz : IsZero F.obj := koszulList_detects_zero fs F.obj F.property (fun k g => by
    let e := ((derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.commShiftIso k).app G
    let q : G⟦k⟧ ⟶ F :=
      (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.preimage (e.hom ≫ g)
    have hq : q = 0 := h k q
    have heq : e.hom ≫ g = 0 := by
      have hm := congrArg (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map hq
      rw [Functor.map_zero,
          (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map_preimage] at hm
      exact hm
    rw [← cancel_epi e.hom]
    simpa only [comp_zero] using heq)
  rw [IsZero.iff_id_eq_zero] at hz ⊢
  apply (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map_injective
  simpa using hz

/-- `K(f₁, …, fₙ)` is compact in `D_{V(f₁,…,fₙ)}(A)`, given the compactness of `A[0]` in `D(A)`. -/
lemma isCompactAb_koszulListData_unitExponents
    (A : Type u) [CommRing A] (fs : List A)
    (hAc : IsCompactAb (ringObject A)) :
    IsCompactAb (show PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) from
      ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩) := by
  let G : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) :=
    ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩
  apply RelativeWeakApprox.isCompactAb_of_fullyFaithful
    (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι G
  · exact RelativeFM.isCompactAb_of_perf A hAc
      (koszulListData A (unitExponents A fs)).perfect
  · intro J
    exact preservesColimitsOfShape_ι_derivedPowerTorsionProperty A _ _ (Discrete J)

/-- **LP26 Corollary 1.2, affine base case** (`cor:weak_approx_spaces`), with the
ambient regular compactness `hAc` as its only argument: `D_{V(f₁,…,fₙ)}(A-Mod)`
satisfies the paper's weak approximability (LP26 Definition 2.1, `def:weak_approx`).
`hAc` is discharged in
`satisfiesPaperWA_idealSupported`. -/
theorem satisfiesPaperWA_idealSupported_of_isCompactAb
    (A : Type u) [CommRing A] (fs : List A)
    (hAc : IsCompactAb (ringObject A)) :
    PaperM2.SatisfiesPaperWA (PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs)) := by
  let G : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) :=
    ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩
  have hGc : IsCompactAb G := isCompactAb_koszulListData_unitExponents A fs hAc
  have hGg : IsPaperGenerator G := by
    intro F hF
    exact isZero_idealSupported_of_ambient_detection A fs hF
  obtain ⟨N, hN, hGle, hvan⟩ :=
    exists_idealSupported_perfect_standard_bounds
      A _ (functionIdeal_fg A fs) G
      (koszulListData A (unitExponents A fs)).perfect
  exact ⟨idealSupportedPaperDataOfH0Cover
    A _ (functionIdeal_fg A fs) G N hN hGc hGg hGle hvan
      (idealSupportedH0Cover_koszulListData A fs N hN)⟩

end FiniteList

end

/-- **LP26 Corollary 1.2, affine base case** (`cor:weak_approx_spaces`) = Neeman 2024,
Theorem 3.2(iv) for `Spec A`, `Z = V(I)`, here for `I = (f₁,…,fₙ)` given by a finite
list.  Stated in the module model: `D_{V(fs)}(A-Mod)`, the ideal-supported full
subcategory `PowerTorsionDerivedCategory A (functionIdeal A fs) _` of `AffineD A = D(A-Mod)`,
satisfies the paper's weak approximability (LP26 Definition 2.1, `def:weak_approx`).
No hypothesis beyond `A` and `fs`. -/
theorem satisfiesPaperWA_idealSupported (A : Type u) [CommRing A] (fs : List A) :
    PaperM2.SatisfiesPaperWA (PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs)) :=
  satisfiesPaperWA_idealSupported_of_isCompactAb A fs (isCompactAb_ringObject A)

/-- **LP26 Corollary 1.2, affine base case** (`cor:weak_approx_spaces`) = Neeman 2024,
Theorem 3.2(iv) for `Spec A`, `Z = V(I)`, `I` finitely generated.  Module model:
`PowerTorsionDerivedCategory A I hI ⊆ D(A-Mod)` satisfies the paper's weak approximability.  No
hypothesis beyond `A`, `I` and `I.FG`. -/
theorem satisfiesPaperWA_of_fg (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    PaperM2.SatisfiesPaperWA (PowerTorsionDerivedCategory.{u, u} A I hI) := by
  classical
  obtain ⟨s, hs⟩ := id hI
  have h : functionIdeal A s.toList = I := by
    rw [functionIdeal_eq_span_toFinset, Finset.toList_toFinset, hs]
  subst h
  exact satisfiesPaperWA_idealSupported A s.toList

/-! ### Non-vacuity

The headline theorems have no hypothesis; the examples below instantiate them for a
principal and for a non-principal closed subset. -/

/-- `Z = V(2) ⊆ Spec ℤ`. -/
example : PaperM2.SatisfiesPaperWA
    (PowerTorsionDerivedCategory.{0, 0} ℤ _ (functionIdeal_fg ℤ [2])) :=
  satisfiesPaperWA_idealSupported ℤ [2]

/-- `Z = V(x, y) ⊆ Spec ℤ[x, y]` (the ideal `(x, y)` is not principal). -/
example : PaperM2.SatisfiesPaperWA (PowerTorsionDerivedCategory.{0, 0} (MvPolynomial (Fin 2) ℤ) _
    (functionIdeal_fg (MvPolynomial (Fin 2) ℤ) [MvPolynomial.X 0, MvPolynomial.X 1])) :=
  satisfiesPaperWA_idealSupported _ _

/-- The finitely generated form, for the same non-principal ideal. -/
example : PaperM2.SatisfiesPaperWA (PowerTorsionDerivedCategory.{0, 0} (MvPolynomial (Fin 2) ℤ)
    (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1})
    (show (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}).FG from
      ⟨{MvPolynomial.X 0, MvPolynomial.X 1}, by simp⟩)) :=
  satisfiesPaperWA_of_fg _ _ _

end RelativeWeakApprox.Affine
