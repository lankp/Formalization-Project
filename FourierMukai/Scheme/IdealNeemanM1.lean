import FourierMukai.Scheme.FiniteKoszulM1
import FourierMukai.Scheme.PrincipalH0CoverM1
import FourierMukai.Scheme.KoszulFiniteInputs

/-!
# Finite ideal-supported weak approximation

LP26 Corollary 1.2 (`cor:weak_approx_spaces`), affine base case = Neeman, *Acta
Math.* 233 (2024), Theorem 3.2(iv) for `Spec A`, `Z = V(f₁,…,fₙ)`, in the module
model `AffineD A = D(A-Mod)` with the ideal-supported subcategory
`Dualizing.PowerTorsionDerivedCategory A (functionIdeal A fs) _` (AxiomMath's `D_{V(I)}(A)`).

The four inputs of the finite-list argument are theorems:

* `IdealSupportedCoproductInput`, `IdealSupportedCompactnessInput` (supported direct
  sums; the inclusion is a left adjoint, AxiomMath's `Dualizing.localCohomologyAdjunction`):
  `KoszulInputs.idealSupportedCoproductInput`, `KoszulInputs.idealSupportedCompactnessInput`;
* `KoszulPowerCoprodInput` (Neeman, Construction 7.3):
  `FiniteKoszulM1.koszulPowerCoprodInput`, from `KoszulFiniteInputs.koszulList_power_coprod`;
* `KoszulDetectionInput` (finite Koszul zero detection; not Stacks 0A9A):
  `StacksInterface.koszulDetectionInput`, from `KoszulFiniteInputs.koszulList_detects_zero`.

`satisfiesPaperWA_idealSupported` keeps only the ambient regular compactness
`hAc : IsCompactAb (ringObject A)` (as the pinned principal theorem does); it is
discharged in `NeemanAffineSupport.lean`, which states the result with no
hypothesis.  The approximation is proved by the free cover and finite simultaneous
Koszul factorization.
-/

@[expose] public section

namespace RelativeFM.FiniteKoszulM1

open RelativeFM RelativeWeakApprox

universe u

/-- **Neeman Construction 7.3.** The finite-power coproduct envelope, with no
approximation or weak-approximability assertion built into the statement. -/
structure KoszulPowerCoprodInput (A : Type u) [CommRing A] (fs : List A) : Prop where
  power : ∀ ns : List ℕ, ns.length = fs.length →
    Coprod (shiftInterval (koszulListData A (unitExponents A fs)).obj 0 0)
      (koszulListData A (fs.zip ns)).obj

/-- **Neeman Construction 7.3, proved** for every finite list
(`KoszulFiniteInputs.koszulList_power_coprod`). -/
theorem koszulPowerCoprodInput (A : Type u) [CommRing A] (fs : List A) :
    KoszulPowerCoprodInput A fs :=
  ⟨fun ns h => KoszulFiniteInputs.koszulList_power_coprod fs ns h⟩

end RelativeFM.FiniteKoszulM1

namespace RelativeFM.StacksInterface

open RelativeFM RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open RelativeFM.NeemanFiniteSupportM4
open Dualizing (derivedPowerTorsionProperty)

universe w u

/-- **Stacks, supported direct sums.** The power-torsion supported class is
closed under presented coproducts. -/
structure IdealSupportedCoproductInput (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    Prop where
  closed : ∀ (J : Type (u + 1)),
    (derivedPowerTorsionProperty.{u, u} A I hI).IsClosedUnderColimitsOfShape (Discrete J)

/-- **Stacks 09M1, supported-direct-sum form.** Compactness descends to the
ideal-supported full subcategory because its inclusion preserves coproducts. -/
structure IdealSupportedCompactnessInput (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    Prop where
  preserves : ∀ (J : Type (u + 1)),
    PreservesColimitsOfShape (Discrete J) (derivedPowerTorsionProperty.{u, u} A I hI).ι

/-- **Finite Koszul zero detection.** The degree-one finite Koszul object detects
zero on its supported derived category.  (This is not Stacks 0A9A, which is the existence
of a perfect generator of `D_{QCoh,T}`, a different statement.) -/
structure KoszulDetectionInput (A : Type u) [CommRing A] (fs : List A) : Prop where
  detect : ∀ F : AffineD A,
    derivedPowerTorsionProperty.{u, u} A _ (FiniteKoszulM1.functionIdeal_fg A fs) F →
    (∀ k : ℤ, ∀ g : (FiniteKoszulM1.koszulListData A
      (FiniteKoszulM1.unitExponents A fs)).obj⟦k⟧ ⟶ F, g = 0) → IsZero F

/-- **Finite Koszul zero detection, proved** for every finite list
(`KoszulFiniteInputs.koszulList_detects_zero`). -/
theorem koszulDetectionInput (A : Type u) [CommRing A] (fs : List A) :
    KoszulDetectionInput A fs :=
  ⟨KoszulFiniteInputs.koszulList_detects_zero fs⟩

end RelativeFM.StacksInterface

namespace RelativeFM.KoszulInputs

open RelativeFM RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open RelativeFM.NeemanFiniteSupportM4
open RelativeFM.FiniteKoszulM1

universe u

variable (A : Type u) [CommRing A]

/-- **Supported direct sums, proved** (`IdealSupportedCoproductInput`).  The
supported class `D_{V(f₁,…,fₙ)}` is closed under every coproduct that exists in
`D(A)`. -/
theorem idealSupportedCoproductInput (fs : List A) :
    StacksInterface.IdealSupportedCoproductInput A (functionIdeal A fs) (functionIdeal_fg A fs)
    where
  closed J := SupportedCoproductM1.isClosedUnderColimitsOfShape_coreflective _ (Discrete J)

/-- **Supported compactness descent input, proved**
(`IdealSupportedCompactnessInput`): the inclusion preserves coproducts, being a
left adjoint. -/
theorem idealSupportedCompactnessInput (fs : List A) :
    StacksInterface.IdealSupportedCompactnessInput A (functionIdeal A fs) (functionIdeal_fg A fs)
    where
  preserves J :=
    SupportedAisleM6.preservesColimitsOfShape_ι_derivedPowerTorsionProperty A _ _ (Discrete J)

end RelativeFM.KoszulInputs

namespace RelativeFM.StacksInterface

end RelativeFM.StacksInterface

namespace RelativeFM.IdealNeemanM1

open RelativeFM RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject
open RelativeFM.SupportedAisleM6.Koszul
open RelativeFM.NeemanFiniteSupportM4
open RelativeFM.FiniteKoszulM1
open RelativeFM.StacksInterface
open Dualizing (derivedPowerTorsionProperty PowerTorsionDerivedCategory)
open RelativeFM.Recollement.AssemblyM6 (powerTorsionStandardTStructure)

universe w u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- The free-cover construction of Neeman's Lemma 7.6, specialized to a finite
list.  The approximation map and all of its bounds are proved, not assumed. -/
theorem idealSupportedH0Cover (A : Type u) [CommRing A] (fs : List A)
    (N : ℤ) (hN : 0 < N) :
    ClosedSupportNeemanM4.IdealSupportedH0Cover A _ (functionIdeal_fg A fs)
      ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩ N := by
  let G : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) :=
    ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩
  have hP := koszulPowerCoprodInput A fs
  intro F hF
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let M : Type u := H0.obj F.obj
  let : F.obj.IsLE 0 := (DerivedCategory.TStructure.t.le_iff_isLE F.obj 0).mp hF
  obtain ⟨K, hK, ⟨eFK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE F.obj 0
  let : K.IsStrictlyLE 0 := hK
  let ρ : (ModuleCat.free A).obj M ⟶ H0.obj F.obj :=
    PrincipalH0CoverM1.freeLinearCombination A (H0.obj F.obj)
  let : Epi ρ := by
    dsimp [ρ]
    infer_instance
  let : Projective ((ModuleCat.free A).obj M) := inferInstance
  obtain ⟨ψ, hψ⟩ := FreeDerivedCoverM1.exists_derived_from_single_projective K eFK.symm ρ
  have hψepi : Epi (H0.map ψ) := by
    rw [← hψ]
    infer_instance
  let basis : ∀ i : M, ringObject A ⟶
      DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).obj ((ModuleCat.free A).obj M)) := fun i =>
    DerivedCategory.Q.map ((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).map (PrincipalH0CoverM1.freeBasisMap A i))
  choose ns hlen hpos β hβ using fun i : M =>
    exists_koszulList_factorization A fs F.property (basis i ≫ ψ)
  let S := Spaltenstein.affineSpaltensteinInput A
  let R := fun i : M => S.resolution ((koszulListData A (fs.zip (ns i))).obj)
  let K' : M → CochainComplex (ModuleCat.{u} A) ℤ := fun i => (R i).complex
  have hK' : ∀ i : M, (K' i).IsKProjective := fun i => (R i).isKProjective
  let := hK'
  let t : Cofan (fun i : M => DerivedCategory.Q.obj (K' i)) :=
    Cofan.mk F.obj (fun i => (R i).iso.hom ≫ β i)
  let α : (DerivedCategory.coproductCofan K').pt ⟶ F.obj :=
    DerivedCategory.coproductDesc K' t
  let Kreg : M → CochainComplex (ModuleCat.{u} A) ℤ := fun _ =>
    (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of A A)
  have hKreg : ∀ i : M, (Kreg i).IsKProjective := by
    intro i
    dsimp [Kreg]
    exact CochainComplex.isKProjective_of_projective _ 0
  let tq : Cofan (fun i : M => DerivedCategory.Q.obj (Kreg i)) :=
    Cofan.mk (DerivedCategory.coproductCofan K').pt (fun i =>
      (koszulListData A (fs.zip (ns i))).second ≫ (R i).iso.inv ≫
        (DerivedCategory.coproductCofan K').inj i)
  let q0 := @DerivedCategory.coproductDesc
    (ModuleCat.{u} A) _ _ M Kreg _ _ hKreg tq
  let eL := PrincipalH0CoverM1.derivedCoproductSingleFreeIso A M
  let qfree : DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).obj ((ModuleCat.free A).obj M)) ⟶
      (DerivedCategory.coproductCofan K').pt := eL.inv ≫ q0
  have hfactor : ψ = qfree ≫ α := by
    apply (cancel_epi eL.hom).mp
    apply (@DerivedCategory.isColimitCoproductCofan
      (ModuleCat.{u} A) _ _ M Kreg _ _ hKreg).hom_ext
    rintro ⟨i⟩
    calc
      (DerivedCategory.coproductCofan Kreg).inj i ≫ eL.hom ≫ ψ =
          basis i ≫ ψ := by
        rw [← Category.assoc, PrincipalH0CoverM1.derivedCoproductSingleFreeIso_injection]
      _ = (koszulListData A (fs.zip (ns i))).second ≫ β i := (hβ i).symm
      _ = (DerivedCategory.coproductCofan Kreg).inj i ≫
          eL.hom ≫ eL.inv ≫ q0 ≫ α := by
        rw [Iso.hom_inv_id_assoc]
        rw [← Category.assoc, DerivedCategory.coproductDesc_fac]
        dsimp [tq, α, Kreg]
        rw [show DerivedCategory.Q.map
            ((CochainComplex.coproductCocone K').ι.app { as := i }) =
          (DerivedCategory.coproductCofan K').inj i from rfl]
        rw [Category.assoc, Category.assoc,
          DerivedCategory.coproductDesc_fac]
        simp [t]
    simp [qfree]
  let P₀ : ObjectProperty (AffineD A) := shiftInterval G.obj 0 0
  have hmem (i : M) : Coprod P₀ (DerivedCategory.Q.obj (K' i)) := by
    apply Coprod.of_isoClosure (R i).iso.symm
    exact hP.power (ns i) (hlen i)
  have hEamb : Coprod P₀ (DerivedCategory.coproductCofan K').pt := by
    exact RelativeFM.AisleGeneration.DerivedCoproduct.coprod_Q_coproductComplex P₀ K' hmem
  have hsupp : derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)
      (DerivedCategory.coproductCofan K').pt :=
    SupportedCoproductM1.derivedPowerTorsionProperty_of_ambient_coprod_interval A _ _ G 0 0 hEamb
  let E : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) :=
    ⟨(DerivedCategory.coproductCofan K').pt, hsupp⟩
  have hEpre : Coprod (P₀.inverseImage
      (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι) E := by
    apply SupportedCoproductM1.supported_coprod_preimage_of_ambient A _ _ P₀ _ hEamb
    intro Y hY
    exact SupportedCoproductM1.derivedPowerTorsionProperty_of_ambient_coprod_interval A _ _ G 0 0 hY
  have hEcop : Coprod (shiftInterval G 0 0) E := by
    rw [← SupportedCoproductM1.shiftInterval_inverseImage A _ _ G 0 0]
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
  have hαepi : Epi (H0.map α) := by
    let : Epi (H0.map ψ) := hψepi
    exact epi_of_epi_fac (f := H0.map qfree) (g := H0.map α) (h := H0.map ψ)
      (by rw [← Functor.map_comp, ← hfactor])
  change Epi (H0.map ((derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map qfree'))
  have hq : (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map qfree' = α := by
    simpa [qfree'] using (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι.map_preimage
      (X := E) (Y := F) α
  rw [hq]
  exact hαepi

/-- Supported zero detection descends from the ambient finite Koszul
zero-detection input along the full inclusion. -/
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
  have hz : IsZero F.obj := (koszulDetectionInput A fs).detect F.obj F.property (fun k g => by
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

/-- Compactness of the degree-one finite Koszul object follows from its
perfectness and the supported-direct-sum inclusion. -/
lemma isCompactAb_koszulListData_unitExponents
    (A : Type u) [CommRing A] (fs : List A)
    (hAc : IsCompactAb (ringObject A)) :
    IsCompactAb (show PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) from
      ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩) := by
  let G : PowerTorsionDerivedCategory.{u, u} A _ (functionIdeal_fg A fs) :=
    ⟨(koszulListData A (unitExponents A fs)).obj,
      koszulListData_unitExponents_supported A fs⟩
  apply AffineSupportedBaseM1.isCompactAb_of_fullyFaithful
    (derivedPowerTorsionProperty A _ (functionIdeal_fg A fs)).ι G
  · exact RelativeFM.isCompactAb_of_perf A hAc
      (koszulListData A (unitExponents A fs)).perfect
  · intro J
    exact (KoszulInputs.idealSupportedCompactnessInput A fs).preserves J

/-- **LP26 Corollary 1.2, affine base case** (`cor:weak_approx_spaces`), with the
ambient regular compactness `hAc` as its only argument: `D_{V(f₁,…,fₙ)}(A-Mod)`
satisfies the paper's weak approximability (LP26 Definition 2.1, `def:weak_approx`).
`hAc` is discharged in
`NeemanAffineSupport.satisfiesPaperWA_idealSupported`. -/
theorem satisfiesPaperWA_idealSupported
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
    ClosedSupportNeemanM4.exists_idealSupported_perfect_standard_bounds
      A _ (functionIdeal_fg A fs) G
      (koszulListData A (unitExponents A fs)).perfect
  exact ⟨ClosedSupportNeemanM4.idealSupportedPaperDataOfH0Cover
    A _ (functionIdeal_fg A fs) G N hN hGc hGg hGle hvan
      (idealSupportedH0Cover A fs N hN)⟩

end

end RelativeFM.IdealNeemanM1

#print axioms RelativeFM.IdealNeemanM1.idealSupportedH0Cover
#print axioms RelativeFM.IdealNeemanM1.isZero_idealSupported_of_ambient_detection
#print axioms RelativeFM.IdealNeemanM1.isCompactAb_koszulListData_unitExponents
#print axioms RelativeFM.IdealNeemanM1.satisfiesPaperWA_idealSupported
