/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Coproduct
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.KProjectiveCoproducts
import FourierMukai.Scheme.PerfectCompactThick
import FourierMukai.Scheme.PrincipalKoszulM4
import FourierMukai.WeakApproximability.Affine.ModuleDerivedCategory
import FourierMukai.WeakApproximability.CompactVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.Homology.DerivedCategory.LocallySmall

/-!
# Approximation in the derived category with supports of a ring

The parts of Neeman's proof of weak approximability of `D_{V(I)}(A)` (Construction 7.3 and
Lemma 7.6 of [Nee24]) that hold for a closed subset of an affine scheme, in the zero-detection
formulation of [LP26].

## Main definitions

* `RelativeWeakApprox.Affine.HasNegativeAisleHomBound`: having no nonzero map to `D^{≤-N}` for
  some `N`.
* `RelativeWeakApprox.Affine.IdealSupportedH0Cover`: the existence of `H⁰`-epimorphisms from the
  envelope of an object `G` onto every object of `D_{V(I)}(A)` in `D^{≤0}`.
* `RelativeWeakApprox.Affine.KoszulPowerOrthogonal`: having no nonzero map from the shifts of the
  Koszul cones `K(f^n)`, `n ≥ 1`.

## Main results

* Every perfect object `G` of `D_{V(I)}(A)` has a bound `N > 0` with `G ∈ D^{≤N}` and no nonzero
  map to `D^{≤-N}` (`exists_idealSupported_perfect_standard_bounds`); every map from `K(f)` to
  `D^{≤-2}` is zero (`koszulConeData_obj_hom_zero_of_standard_le_neg_two`).
* An `H⁰`-epimorphism cover with envelope control (`IdealSupportedH0Cover`) gives the
  approximation triangles of weak-approximation data on `D_{V(I)}(A)`
  (`idealSupportedPaperDataOfH0Cover`, `koszulSupportedPaperDataOfH0Cover`).
* The Koszul cones `K(f^n)`, `n ≥ 1`, detect zero on `D_{V(f)}(A)`, and they lie in the thick
  envelope of `K(f)`, so `K(f)` is a compact zero-detecting object of `D_{V(f)}(A)`
  (`isPaperGenerator_supportedGenerator`, `isCompactAb_supportedGenerator`).
* The class `D_{V(I)}(A)` is closed under the coproducts and extensions of `D(A)`
  (`derivedPowerTorsionProperty_of_ambient_coprod_interval`).
* The principal supported `H⁰` cover (`idealSupportedH0Cover_supportedGenerator`): an object of
  `D_{V(f)}(A)` in `D^{≤0}` receives an `H⁰`-epimorphism from a coproduct of Koszul cones `K(f^n)`,
  obtained from a free cover of its `H⁰` and the factorization of maps from `A[0]` through
  `K(f^n)`.

## References

* [Nee24, Construction 7.3, Lemma 7.6]
* [LP26, Corollary 1.2] (`cor:weak_approx_spaces`), affine base case
-/

@[expose] public section

namespace RelativeWeakApprox.Affine

open RelativeFM
open Ideal (fg_span_singleton)
open Dualizing (derivedPowerTorsionProperty PowerTorsionDerivedCategory)
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe v u

noncomputable section

section ThickOrthogonality

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If every map from `G` to `F` vanishes, then so does every map from an
object of the finite thick envelope of `G` to `F`; the same holds after an
integer shift.  This is the zero-detection form of thickness, with no
morphism-separation hypothesis. -/
lemma eq_zero_shift_of_mem_triangEnvelope {G K F : C}
    (hG : ∀ k : ℤ, ∀ f : G⟦k⟧ ⟶ F, f = 0)
    (hK : (ObjectProperty.singleton G).triangEnvelope K)
    (k : ℤ) (f : K⟦k⟧ ⟶ F) : f = 0 := by
  let Q : ObjectProperty C := ((ObjectProperty.singleton F).shiftClosure ℤ).leftOrthogonal
  let : Q.IsStableUnderRetracts := {
    of_retract := by
      intro X Y r hY Z g hZ
      rw [← cancel_epi r.r]
      simpa only [comp_zero] using hY (r.r ≫ g) hZ }
  let : Q.IsTriangulated := {}
  have hsub : ObjectProperty.singleton G ≤ Q := by
    intro X hX
    obtain rfl : G = X := (ObjectProperty.singleton_iff _ _).mp hX
    intro Y g hY
    obtain ⟨F₀, m, e, hF₀⟩ := hY
    obtain rfl : F = F₀ := (ObjectProperty.singleton_iff _ _).mp hF₀
    rw [← cancel_mono e.hom]
    obtain ⟨q, hq⟩ := ((shiftEquiv C m).symm.toAdjunction.homEquiv _ _).surjective
      (g ≫ e.hom)
    let : (shiftEquiv C m).symm.functor.Additive := by
      change (shiftFunctor C (-m)).Additive
      infer_instance
    have hq0 : ((shiftEquiv C m).symm.toAdjunction.homEquiv G F) q = 0 := by
      calc
        ((shiftEquiv C m).symm.toAdjunction.homEquiv G F) q =
            ((shiftEquiv C m).symm.toAdjunction.homEquiv G F) 0 :=
          congrArg _ (hG (-m) q)
        _ = 0 := ((shiftEquiv C m).symm.toAdjunction).homAddEquiv_zero G F
    rw [zero_comp]
    exact hq.symm.trans hq0
  have hcl : (ObjectProperty.singleton G).triangEnvelope ≤ Q :=
    (ObjectProperty.triangEnvelope_le_iff (ObjectProperty.singleton G)).mpr hsub
  exact hcl _ ((ObjectProperty.singleton G).triangEnvelope.le_shift k K hK) f
    ⟨F, 0, (shiftFunctorZero C ℤ).symm.app F, (ObjectProperty.singleton_iff _ _).mpr rfl⟩

end ThickOrthogonality

section NegativeAisleBounds

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A uniform negative-aisle Hom-vanishing bound for maps out of `G`. -/
def HasNegativeAisleHomBound (t : TStructure C) : ObjectProperty C :=
  fun G => ∃ N : ℤ, ∀ {Y : C}, t.le (-N) Y → ∀ f : G ⟶ Y, f = 0

instance (t : TStructure C) : (HasNegativeAisleHomBound t).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, 0, by
    intro Y hY f
    exact (isZero_zero C).eq_of_src f 0⟩

instance (t : TStructure C) (a : ℤ) :
    (HasNegativeAisleHomBound t).IsStableUnderShiftBy a where
  le_shift X hX := by
    obtain ⟨N, hN⟩ := hX
    refine ⟨N + a, ?_⟩
    intro Y hY f
    let f' : X ⟶ Y⟦-a⟧ := (shiftShiftNeg X a).inv ≫
      (shiftFunctor C (-a)).map f
    have hY' : t.le (-N) (Y⟦-a⟧) :=
      t.le_shift (-(N + a)) (-a) (-N) (by omega) Y hY
    have hf' : f' = 0 := hN hY' f'
    apply (shiftFunctor C (-a)).map_injective
    rw [Functor.map_zero]
    rw [← cancel_epi (shiftShiftNeg X a).inv]
    simpa only [f', comp_zero] using hf'

instance (t : TStructure C) : (HasNegativeAisleHomBound t).IsClosedUnderIsomorphisms where
  of_iso e hX := by
    obtain ⟨N, hN⟩ := hX
    refine ⟨N, ?_⟩
    intro Y hY f
    rw [← cancel_epi e.hom]
    simpa only [comp_zero] using hN hY (e.hom ≫ f)

instance (t : TStructure C) :
    (HasNegativeAisleHomBound t).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ => by
    obtain ⟨N₁, hN₁⟩ := h₁
    obtain ⟨N₃, hN₃⟩ := h₃
    refine ⟨max N₁ N₃, ?_⟩
    intro Y hY
    exact (homZeroLeft Y).ext_of_isTriangulatedClosed₂ T hT
      (fun f => hN₁ (t.le_monotone (by omega) Y hY) f)
      (fun f => hN₃ (t.le_monotone (by omega) Y hY) f))

instance (t : TStructure C) : (HasNegativeAisleHomBound t).IsStableUnderRetracts where
  of_retract r hY := by
    obtain ⟨N, hN⟩ := hY
    refine ⟨N, ?_⟩
    intro Y hY f
    rw [← cancel_epi r.r]
    simpa only [comp_zero] using hN hY (r.r ≫ f)

instance (t : TStructure C) : (HasNegativeAisleHomBound t).IsTriangulated where

lemma hasNegativeAisleHomBound_of_mem_triangEnvelope (t : TStructure C)
    {G X : C} (hG : HasNegativeAisleHomBound t G)
    (hX : (ObjectProperty.singleton G).triangEnvelope X) :
    HasNegativeAisleHomBound t X := by
  apply (ObjectProperty.triangEnvelope_le_iff (ObjectProperty.singleton G)).mpr _ X hX
  intro Y hY
  obtain rfl : G = Y := (ObjectProperty.singleton_iff _ _).mp hY
  exact hG

end NegativeAisleBounds

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

section KoszulBounds

/-- A perfect object of `D(A)` has no nonzero map to `D^{≤-N}` for some `N`. -/
lemma hasNegativeAisleHomBound_of_perf (A : Type u) [CommRing A]
    {X : AffineD A} (hX : Perf A X) :
    HasNegativeAisleHomBound (AffineD.standardTStructure A) X := by
  change (ObjectProperty.singleton (ringObject A)).triangEnvelope X at hX
  apply hasNegativeAisleHomBound_of_mem_triangEnvelope _ _ hX
  exact ⟨1, fun hY f => RelativeFM.ringObject_hom_zero_of_standard_le_neg_one A hY f⟩

/-- Every map from the Koszul cone `K(f)` to an object of `D^{≤-2}` is zero. -/
lemma koszulConeData_obj_hom_zero_of_standard_le_neg_two
    (A : Type u) [CommRing A] (f : A) {Y : AffineD A}
    (hY : (AffineD.standardTStructure A).le (-2) Y)
    (g : (koszulConeData A f).obj ⟶ Y) : g = 0 := by
  let t := AffineD.standardTStructure A
  let T := Triangle.mk (derivedMultiplication A f)
    (koszulConeData A f).second (koszulConeData A f).third
  have hA : homZeroLeft Y (ringObject A) := by
    intro q
    exact RelativeFM.ringObject_hom_zero_of_standard_le_neg_one A
      (t.le_monotone (show (-2 : ℤ) ≤ -1 by omega) Y hY) q
  have hAshift : homZeroLeft Y ((ringObject A)⟦(1 : ℤ)⟧) := by
    intro q
    apply (shiftFunctor (AffineD A) (-1)).map_injective
    rw [Functor.map_zero]
    rw [← cancel_epi (shiftShiftNeg (ringObject A) 1).inv]
    simpa only [comp_zero] using RelativeFM.ringObject_hom_zero_of_standard_le_neg_one A
      (t.le_shift (-2) (-1) (-1) (by omega) Y hY)
      ((shiftShiftNeg (ringObject A) 1).inv ≫ (shiftFunctor (AffineD A) (-1)).map q)
  exact (homZeroLeft Y).ext_of_isTriangulatedClosed₂ T.rotate
    (rot_of_distTriang _ (koszulConeData A f).distinguished) hA hAshift g

/-- `K(f)` lies in `D^{≤2}` and has no nonzero map to `D^{≤-2}`, in `D_{V(f)}(A)`. -/
lemma supportedGenerator_standard_bounds_at_two (A : Type u) [CommRing A] (f : A) :
    (powerTorsionStandardTStructure A _ (fg_span_singleton f)).le 2
        (supportedGenerator A f) ∧
      ∀ {Y : PowerTorsionDerivedCategory.{u, u} A _ (fg_span_singleton f)},
        (powerTorsionStandardTStructure A _ (fg_span_singleton f)).le (-2) Y →
        ∀ g : supportedGenerator A f ⟶ Y, g = 0 := by
  let t := powerTorsionStandardTStructure A _ (fg_span_singleton f)
  refine ⟨t.le_monotone (show (0 : ℤ) ≤ 2 by omega) _
    (supportedGenerator_mem_le_zero A f), ?_⟩
  intro Y hY g
  apply (derivedPowerTorsionProperty A _ (fg_span_singleton f)).ι.map_injective
  rw [Functor.map_zero]
  apply koszulConeData_obj_hom_zero_of_standard_le_neg_two A f
  exact hY

end KoszulBounds

section IdealBounds

/-- Every perfect object `G` of `D_{V(I)}(A)` has a bound `N > 0` such that `G` lies in `D^{≤N}` and
has no nonzero map to `D^{≤-N}`. -/
theorem exists_idealSupported_perfect_standard_bounds
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)
    (G : PowerTorsionDerivedCategory.{u, u} A I hI)
    (hG : Perf A G.obj) :
    ∃ N : ℤ, 0 < N ∧
      (powerTorsionStandardTStructure A I hI).le N G ∧
      ∀ {Y : PowerTorsionDerivedCategory.{u, u} A I hI},
        (powerTorsionStandardTStructure A I hI).le (-N) Y →
        ∀ f : G ⟶ Y, f = 0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := perf_le_db A G.obj hG
  obtain ⟨N₀, hN₀⟩ := hasNegativeAisleHomBound_of_perf A hG
  let N := max 1 (max b N₀)
  have hN : 0 < N := by dsimp [N]; omega
  have hbN : b ≤ N := by dsimp [N]; omega
  have hN₀N : N₀ ≤ N := by dsimp [N]; omega
  refine ⟨N, hN, ?_, ?_⟩
  · rw [powerTorsionStandardTStructure_le]
    exact (AffineD.standardTStructure A).le_monotone hbN _ hb.le
  · intro Y hY f
    rw [powerTorsionStandardTStructure_le] at hY
    have hY' : (AffineD.standardTStructure A).le (-N₀) Y.obj :=
      (AffineD.standardTStructure A).le_monotone (by omega) Y.obj hY
    have hz := hN₀ hY' (((derivedPowerTorsionProperty A I hI).ι).map f)
    apply ((derivedPowerTorsionProperty A I hI).ι).map_injective
    simpa only [Functor.map_zero] using hz

end IdealBounds

section SupportedCovers

/-- Every object of `D_{V(I)}(A)` in `D^{≤0}` receives an `H⁰`-epimorphism from an object of
`D^{≤0}` in the envelope of `G` with bounds `-N` and `N`. -/
def IdealSupportedH0Cover (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)
    (G : PowerTorsionDerivedCategory.{u, u} A I hI) (N : ℤ) : Prop :=
  ∀ F : PowerTorsionDerivedCategory.{u, u} A I hI,
    (powerTorsionStandardTStructure A I hI).le 0 F →
    ∃ (E : PowerTorsionDerivedCategory.{u, u} A I hI) (f : E ⟶ F),
      envelope G (-N) N E ∧
      (powerTorsionStandardTStructure A I hI).le 0 E ∧
      Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
        (((derivedPowerTorsionProperty A I hI).ι).map f))

/-- Weak approximation data on `D_{V(I)}(A)` from a compact zero-detecting object `G`, a bound `N`
for it, and an `H⁰` cover. -/
noncomputable def idealSupportedPaperDataOfH0Cover
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)
    (G : PowerTorsionDerivedCategory.{u, u} A I hI) (N : ℤ)
    (hN : 0 < N) (hGc : IsCompactAb G) (hGg : IsPaperGenerator G)
    (hGle : (powerTorsionStandardTStructure A I hI).le N G)
    (hvan : ∀ {Y : PowerTorsionDerivedCategory.{u, u} A I hI},
      (powerTorsionStandardTStructure A I hI).le (-N) Y → ∀ f : G ⟶ Y, f = 0)
    (hcover : IdealSupportedH0Cover A I hI G N) :
    PaperM2.PaperWeakApproximationData (PowerTorsionDerivedCategory.{u, u} A I hI) where
  G := G
  t := powerTorsionStandardTStructure A I hI
  A := N
  isWeakApproximationData.A_pos := hN
  isWeakApproximationData.G_compact := hGc
  isWeakApproximationData.G_paperGenerates := hGg
  isWeakApproximationData.G_mem_le := hGle
  isWeakApproximationData.hom_vanishing := hvan
  isWeakApproximationData.exists_triangle := by
    intro F hF
    obtain ⟨E, f, hE, hEb, hEpi⟩ := hcover F hF
    let := hEpi
    obtain ⟨D, g, h, hT, hD⟩ :=
      exists_supported_triangle_of_h0_epi I hI f hEb hF
    exact ⟨E, D, f, g, h, hT, hE, hD⟩

end SupportedCovers

section PrincipalSupportedPackage

/-- Weak approximation data on `D_{V(f)}(A)` with generator `K(f)` and bound `2`, from the
compactness of `K(f)`, its detection of zero and an `H⁰` cover. -/
noncomputable def koszulSupportedPaperDataOfH0Cover
    (A : Type u) [CommRing A] (f : A)
    (hGc : IsCompactAb (supportedGenerator A f))
    (hGg : IsPaperGenerator (supportedGenerator A f))
    (hcover : IdealSupportedH0Cover A _ (fg_span_singleton f) (supportedGenerator A f) 2) :
    PaperM2.PaperWeakApproximationData
      (PowerTorsionDerivedCategory.{u, u} A _ (fg_span_singleton f)) :=
  idealSupportedPaperDataOfH0Cover A _ _ (supportedGenerator A f) 2 (by omega)
    hGc hGg (supportedGenerator_standard_bounds_at_two A f).1
      (supportedGenerator_standard_bounds_at_two A f).2 hcover

end PrincipalSupportedPackage

section KoszulPowerDetection

/-- Orthogonality to all shifts of all positive-power principal Koszul cones. -/
def KoszulPowerOrthogonal (A : Type u) [CommRing A] (f : A)
    (F : AffineD A) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ k : ℤ,
    ∀ g : (koszulConeData A (f ^ n)).obj⟦k⟧ ⟶ F, g = 0

/-- An object of `D(A)` supported on `V(f)` with no nonzero map from the shifts of the Koszul cones
`K(f^n)`, `n ≥ 1`, is zero. -/
theorem isZero_of_koszulPowerOrthogonal
    (A : Type u) [CommRing A] (f : A) {F : AffineD A}
    (hF : derivedPowerTorsionProperty A _ (fg_span_singleton f) F)
    (h : KoszulPowerOrthogonal A f F) :
    IsZero F := by
  apply RelativeWeakApprox.Affine.isPaperGenerator_singleFunctor_regularModule A
  intro k (α : (ringObject A)⟦k⟧ ⟶ F)
  let α' : ringObject A ⟶ F⟦-k⟧ :=
    (shiftShiftNeg (ringObject A) k).inv ≫ (shiftFunctor (AffineD A) (-k)).map α
  have hFshift : derivedPowerTorsionProperty A _ (fg_span_singleton f) (F⟦-k⟧) :=
    (derivedPowerTorsionProperty A _ (fg_span_singleton f)).le_shift (-k) F hF
  obtain ⟨n, hn, β, hβ⟩ :=
    NeemanFiniteSupportM4.exists_principal_koszul_factorization A f hFshift α'
  have hβk : (shiftFunctor (AffineD A) k).map β ≫ (shiftNegShift F k).hom = 0 :=
    h n hn k ((shiftFunctor (AffineD A) k).map β ≫ (shiftNegShift F k).hom)
  have hβk0 : (shiftFunctor (AffineD A) k).map β = 0 := by
    rw [← cancel_mono (shiftNegShift F k).hom]
    simpa only [zero_comp] using hβk
  have hβ0 : β = 0 := by
    apply (shiftFunctor (AffineD A) k).map_injective
    simpa using hβk0
  have hα' : α' = 0 := by
    rw [← hβ, hβ0, comp_zero]
  have hmap : (shiftFunctor (AffineD A) (-k)).map α = 0 := by
    rw [← cancel_epi (shiftShiftNeg (ringObject A) k).inv]
    simpa only [comp_zero] using hα'
  exact (shiftFunctor (AffineD A) (-k)).map_injective (hmap.trans (Functor.map_zero _ _ _).symm)

/-- An object of `D_{V(f)}(A)` with no nonzero map from the shifts of `K(f)` is zero, when the
Koszul cones `K(f^n)`, `n ≥ 1`, lie in the thick envelope of `K(f)`. -/
theorem isZero_supportedGenerator_orthogonal
    (A : Type u) [CommRing A] (f : A)
    {F : PowerTorsionDerivedCategory.{u, u} A _ (fg_span_singleton f)}
    (h : ∀ k : ℤ, ∀ g : (supportedGenerator A f)⟦k⟧ ⟶ F, g = 0)
    (hpowers : ∀ n : ℕ, 0 < n →
      (ObjectProperty.singleton (supportedGenerator A f).obj).triangEnvelope
        (koszulConeData A (f ^ n)).obj) : IsZero F := by
  let ι := (derivedPowerTorsionProperty A _ (fg_span_singleton f)).ι
  have hambient : KoszulPowerOrthogonal A f F.obj := by
    intro n hn k g
    apply eq_zero_shift_of_mem_triangEnvelope
      (G := (supportedGenerator A f).obj) (K := (koszulConeData A (f ^ n)).obj)
      (F := F.obj) _ (hpowers n hn) k g
    intro m q
    let e := (ι.commShiftIso m).app (supportedGenerator A f)
    let q' : (supportedGenerator A f)⟦m⟧ ⟶ F := ι.preimage (e.hom ≫ q)
    have hq' : q' = 0 := h m q'
    have hq : e.hom ≫ q = 0 := by
      have hq'' := congrArg ι.map hq'
      change (ι.preimage (e.hom ≫ q)).hom = 0 at hq''
      exact (ι.map_preimage (e.hom ≫ q)).symm.trans hq''
    rw [← cancel_epi e.hom]
    simpa only [comp_zero] using hq
  have hz : IsZero F.obj := isZero_of_koszulPowerOrthogonal A f F.property hambient
  rw [IsZero.iff_id_eq_zero] at hz ⊢
  apply (derivedPowerTorsionProperty A _ (fg_span_singleton f)).ι.map_injective
  simpa using hz

/-- `K(f)` detects zero on `D_{V(f)}(A)` through its shifts, when the Koszul cones
`K(f^n)`, `n ≥ 1`, lie in the thick envelope of `K(f)`. -/
theorem isPaperGenerator_supportedGenerator_of_koszulPower_thick
    (A : Type u) [CommRing A] (f : A)
    (hpowers : ∀ n : ℕ, 0 < n →
      (ObjectProperty.singleton (supportedGenerator A f).obj).triangEnvelope
        (koszulConeData A (f ^ n)).obj) :
    IsPaperGenerator (supportedGenerator A f) := by
  intro F h
  exact isZero_supportedGenerator_orthogonal A f h hpowers

end KoszulPowerDetection

section KoszulPowers

/-- On `A[0]`, multiplication by `a` followed by multiplication by `b` is multiplication by
`a * b`. -/
lemma derivedMultiplication_comp (A : Type u) [CommRing A] (a b : A) :
    derivedMultiplication A a ≫ derivedMultiplication A b =
      derivedMultiplication A (a * b) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  change F.map (regularMultiplication A a) ≫ F.map (regularMultiplication A b) =
    F.map (regularMultiplication A (a * b))
  rw [← F.map_comp]
  congr 1
  ext
  simp [regularMultiplication, mul_comm]

/-- The octahedron on `a^n`, `a`, and their composite exhibits the Koszul
cone of `a^(n+1)` as an extension of the cones of `a^n` and `a`. -/
theorem koszulConeData_pow_mem_triangEnvelope (A : Type u) [CommRing A] (a : A)
    (n : ℕ) (hn : 0 < n) :
    (ObjectProperty.singleton (koszulConeData A a).obj).triangEnvelope
      (koszulConeData A (a ^ n)).obj := by
  let P := (ObjectProperty.singleton (koszulConeData A a).obj).triangEnvelope
  have hbase : P (koszulConeData A a).obj := by
    apply ObjectProperty.le_triangEnvelope
    exact ObjectProperty.ofObj_apply _ Unit.unit
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : n = 0
      · subst n
        change P (koszulConeData A (a ^ 1)).obj
        rw [pow_one]
        exact hbase
      · have hprev : P (koszulConeData A (a ^ n)).obj := ih (Nat.pos_of_ne_zero h)
        have hcomm : derivedMultiplication A (a ^ n) ≫ derivedMultiplication A a =
            derivedMultiplication A (a ^ (n + 1)) := by
          rw [derivedMultiplication_comp, pow_succ]
        let o := Triangulated.someOctahedron hcomm
          (koszulConeData A (a ^ n)).distinguished
          (koszulConeData A a).distinguished
          (koszulConeData A (a ^ (n + 1))).distinguished
        exact P.ext_of_isTriangulatedClosed₂ o.triangle o.mem hprev hbase

/-- Every positive-power principal Koszul cone lies in the thick envelope of
the Koszul cone of the original element. -/
theorem koszulPower_thick (A : Type u) [CommRing A] (a : A) :
    ∀ n : ℕ, 0 < n →
      (ObjectProperty.singleton (supportedGenerator A a).obj).triangEnvelope
        (koszulConeData A (a ^ n)).obj := by
  intro n hn
  exact koszulConeData_pow_mem_triangEnvelope A a n hn

/-- The Koszul cone `K(a)` detects zero on `D_{V(a)}(A)` through its shifts. -/
theorem isPaperGenerator_supportedGenerator (A : Type u) [CommRing A] (a : A) :
    IsPaperGenerator (supportedGenerator A a) :=
  isPaperGenerator_supportedGenerator_of_koszulPower_thick
    A a (koszulPower_thick A a)

/-- The Koszul cone `K(a)` is compact in `D_{V(a)}(A)` when `A[0]` is compact in `D(A)`. -/
theorem isCompactAb_supportedGenerator (A : Type u) [CommRing A] (a : A)
    (hAc : IsCompactAb (ringObject A)) :
    IsCompactAb (supportedGenerator A a) := by
  apply isCompactAb_of_fullyFaithful
    (derivedPowerTorsionProperty A _ (fg_span_singleton a)).ι (supportedGenerator A a)
  · exact RelativeFM.isCompactAb_of_perf A hAc (perf_supportedGenerator_obj A a)
  · intro J
    exact preservesColimitsOfShape_ι_derivedPowerTorsionProperty A
      (Ideal.span {a}) (fg_span_singleton a) (Discrete J)

/-- Weak approximation data on `D_{V(a)}(A)` with generator `K(a)`, from the compactness of `A[0]`
and an `H⁰` cover. -/
noncomputable def koszulSupportedPaperDataOfH0Cover'
    (A : Type u) [CommRing A] (a : A)
    (hAc : IsCompactAb (ringObject A))
    (hcover : IdealSupportedH0Cover A _ (fg_span_singleton a)
      (supportedGenerator A a) 2) :
    PaperM2.PaperWeakApproximationData
      (PowerTorsionDerivedCategory.{u, u} A _ (fg_span_singleton a)) :=
  koszulSupportedPaperDataOfH0Cover A a
    (isCompactAb_supportedGenerator A a hAc)
    (isPaperGenerator_supportedGenerator A a) hcover

end KoszulPowers

section SupportClosure

/-- Every object of `Coprod(G[a, b])`, formed in `D(A)`, is supported on `V(I)` when `G` is. -/
lemma derivedPowerTorsionProperty_of_ambient_coprod_interval (A : Type u) [CommRing A]
    (I : Ideal A) (hI : I.FG) (GU : PowerTorsionDerivedCategory.{u, u} A I hI)
    (a b : ℤ) {X : AffineD A} (hX : Coprod (shiftInterval GU.obj a b) X) :
    derivedPowerTorsionProperty A I hI X := by
  let P := derivedPowerTorsionProperty A I hI
  let (J : Type (u + 1)) : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    isClosedUnderColimitsOfShape_coreflective P (Discrete J)
  refine Coprod.le (Q := P) ?_ X hX
  rintro Y ⟨n, hn₀, hn₁, ⟨e⟩⟩
  exact P.prop_of_iso e.symm (P.le_shift (-n) GU.obj GU.property)

/-- Lift the coproduct closure of any ambient object property to its inverse
image in the supported category. -/
lemma supported_coprod_preimage_of_ambient (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)
    (P : ObjectProperty (AffineD A))
    (hPS : ∀ {Y : AffineD A}, Coprod P Y → derivedPowerTorsionProperty A I hI Y)
    {X : PowerTorsionDerivedCategory.{u, u} A I hI} (hX : Coprod P X.obj) :
    Coprod (P.inverseImage ((derivedPowerTorsionProperty A I hI).ι)) X := by
  let S := derivedPowerTorsionProperty A I hI
  let rep : ∀ {Y : AffineD A}, Coprod P Y → PowerTorsionDerivedCategory.{u, u} A I hI :=
    fun {Y} hY => ⟨Y, hPS hY⟩
  have main : ∀ {Y : AffineD A} (hY : Coprod P Y),
      Coprod (P.inverseImage S.ι) (rep hY) := by
    intro Y hY
    induction hY with
    | of_mem Y hY =>
        exact Coprod.of_mem _ hY
    | of_isoClosure e hY ih =>
        let e' : rep hY ≅ rep (Coprod.of_isoClosure e hY) :=
          S.fullyFaithfulι.preimageIso e
        exact Coprod.of_isoClosure e' ih
    | @of_colimitPresentation Y J pres hmem ih =>
        let D : Discrete J ⥤ PowerTorsionDerivedCategory.{u, u} A I hI :=
          S.lift pres.diag (fun j => (rep (hmem j)).property)
        let : HasColimit (D ⋙ S.ι) := pres.hasColimit
        let : HasColimit D := hasColimit_of_coreflective D S.ι
        let e : colimit D ≅ rep (Coprod.of_colimitPresentation pres hmem) :=
          S.fullyFaithfulι.preimageIso
            ((isColimitOfPreserves S.ι
              (colimit.isColimit D)).coconePointUniqueUpToIso pres.isColimit)
        apply Coprod.of_isoClosure e
        apply Coprod.of_colimitPresentation (ColimitPresentation.colimit D)
        intro j
        exact ih j
    | of_extension T hT h₁ h₃ ih₁ ih₃ =>
        let f₁ : rep h₁ ⟶ rep (Coprod.of_extension T hT h₁ h₃) :=
          S.fullyFaithfulι.preimage T.mor₁
        let f₂ : rep (Coprod.of_extension T hT h₁ h₃) ⟶ rep h₃ :=
          S.fullyFaithfulι.preimage T.mor₂
        let f₃ : rep h₃ ⟶ (rep h₁)⟦(1 : ℤ)⟧ :=
          S.fullyFaithfulι.preimage
            (T.mor₃ ≫ (S.ι.commShiftIso (1 : ℤ)).inv.app (rep h₁))
        let T' : Triangle (PowerTorsionDerivedCategory.{u, u} A I hI) := Triangle.mk f₁ f₂ f₃
        have hT' : T' ∈ distTriang (PowerTorsionDerivedCategory.{u, u} A I hI) := by
          change S.ι.mapTriangle.obj T' ∈ distTriang (AffineD A)
          dsimp [T', f₁, f₂, f₃, Functor.mapTriangle]
          with_unfolding_all
            change Triangle.mk T.mor₁ T.mor₂
              ((T.mor₃ ≫ (S.ι.commShiftIso (1 : ℤ)).inv.app (rep h₁)) ≫
                (S.ι.commShiftIso (1 : ℤ)).hom.app (rep h₁)) ∈
              distTriang (AffineD A)
          rw [Category.assoc, Iso.inv_hom_id_app]
          convert hT using 1
          cases T
          rename_i X₁ X₂ X₃ m₁ m₂ m₃
          change Triangle.mk m₁ m₂ (m₃ ≫ 𝟙 ((shiftFunctor (AffineD A) 1).obj X₁)) = _
          rw [Category.comp_id]
          rfl
        exact Coprod.of_extension T' hT' ih₁ ih₃
  let e : rep hX ≅ X := S.fullyFaithfulι.preimageIso (Iso.refl X.obj)
  exact Coprod.of_isoClosure e (main hX)

/-- Shift intervals are computed identically in the supported category and in
its ambient derived category. -/
lemma shiftInterval_inverseImage (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)
    (G : PowerTorsionDerivedCategory.{u, u} A I hI) (a b : ℤ) :
    (shiftInterval G.obj a b).inverseImage (derivedPowerTorsionProperty A I hI).ι =
      shiftInterval G a b := by
  let S := derivedPowerTorsionProperty A I hI
  ext X
  constructor
  · rintro ⟨k, hk₀, hk₁, ⟨e⟩⟩
    exact ⟨k, hk₀, hk₁, ⟨S.fullyFaithfulι.preimageIso
      (e ≪≫ (S.ι.commShiftIso (-k)).symm.app G)⟩⟩
  · rintro ⟨k, hk₀, hk₁, ⟨e⟩⟩
    exact ⟨k, hk₀, hk₁, ⟨S.ι.mapIso e ≪≫
      (S.ι.commShiftIso (-k)).app G⟩⟩

end SupportClosure

section FreeCover

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The `i`th basis inclusion into a free module. -/
def freeBasisMap (A : Type u) [CommRing A] {ι : Type u} (i : ι) :
    ModuleCat.of A A ⟶ (ModuleCat.free A).obj ι :=
  ModuleCat.ofHom (Finsupp.lsingle i)

/-- The canonical surjection onto `M` from the free module on the underlying set of `M`. -/
def freeLinearCombination (A : Type u) [CommRing A] (M : ModuleCat.{u} A) :
    (ModuleCat.free A).obj M ⟶ M :=
  ModuleCat.ofHom (Finsupp.linearCombination A _root_.id)

lemma freeLinearCombination_surjective (A : Type u) [CommRing A]
    (M : ModuleCat.{u} A) : Function.Surjective (freeLinearCombination A M) := by
  intro x
  refine ⟨Finsupp.single x (1 : A), ?_⟩
  change (Finsupp.linearCombination A _root_.id) (Finsupp.single x (1 : A)) = x
  rw [Finsupp.linearCombination_single]
  simp

instance freeLinearCombination_epi (A : Type u) [CommRing A] (M : ModuleCat.{u} A) :
    Epi (freeLinearCombination A M) :=
  (ModuleCat.epi_iff_surjective _).mpr (freeLinearCombination_surjective A M)

/-- A derived-coproduct presentation of a free module, together with its
basis-injection formula. -/
structure DerivedFreeCoproductData (A : Type u) [CommRing A] (ι : Type u) where
  /-- The coproduct of copies of `A[0]` in `D(A)` is the free module in degree zero. -/
  iso : (DerivedCategory.coproductCofan
      (fun _ : ι => (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of A A))).pt ≅
    DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
      ((ModuleCat.free A).obj ι))
  /-- The isomorphism carries the `i`-th injection to the `i`-th basis map. -/
  injection : ∀ i : ι,
    (DerivedCategory.coproductCofan
      (fun _ : ι => (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of A A))).inj i ≫ iso.hom =
      DerivedCategory.Q.map ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
        (freeBasisMap A i))

/-- Construct the explicit derived-coproduct presentation of a free module. -/
noncomputable def derivedFreeCoproductData
    (A : Type u) [CommRing A] (ι : Type u) : DerivedFreeCoproductData A ι := by
  let R : ι → ModuleCat.{u} A := fun _ => ModuleCat.of A A
  let K : ι → CochainComplex (ModuleCat.{u} A) ℤ := fun j =>
    (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj (R j)
  let cc := colimit.cocone (Discrete.functor R)
  have hcc : IsColimit cc := colimit.isColimit _
  let hcSingle : IsColimit
      ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapCocone cc) :=
    isColimitOfPreserves (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0) hcc
  let eD : (Discrete.functor R ⋙ HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0) ≅ Discrete.functor K := Discrete.natIsoFunctor
  let presSingle : ColimitPresentation (Discrete ι)
      ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj cc.pt) :=
    { diag := Discrete.functor R ⋙ HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0
      ι := ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapCocone cc).ι
      isColimit := hcSingle }
  let presK := presSingle.changeDiag eD.symm
  let e₁ : (CochainComplex.coproductCocone K).pt ≅
      (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj cc.pt :=
    IsColimit.coconePointUniqueUpToIso
      (CochainComplex.isColimitCoproductCocone K) presK.isColimit
  let e₂ : cc.pt ≅ (ModuleCat.free A).obj ι :=
    IsColimit.coconePointUniqueUpToIso hcc (ModuleCat.finsuppCoconeIsColimit A A ι)
  refine
    { iso := DerivedCategory.Q.mapIso (e₁ ≪≫
        (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapIso e₂)
      injection := ?_ }
  intro i
  have h₁ := IsColimit.comp_coconePointUniqueUpToIso_hom
    (CochainComplex.isColimitCoproductCocone K) presK.isColimit
      (⟨i⟩ : Discrete ι)
  have h₂ := IsColimit.comp_coconePointUniqueUpToIso_hom hcc
    (ModuleCat.finsuppCoconeIsColimit A A ι) (⟨i⟩ : Discrete ι)
  change (DerivedCategory.coproductCofan K).inj i ≫
      DerivedCategory.Q.map (e₁.hom ≫ (HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).map e₂.hom) =
    DerivedCategory.Q.map ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
      (freeBasisMap A i))
  dsimp [K, R]
  rw [← DerivedCategory.Q.map_comp]
  congr 1
  change (CochainComplex.coproductCocone K).ι.app ⟨i⟩ ≫
      e₁.hom ≫ (HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).map e₂.hom =
    (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map (freeBasisMap A i)
  rw [← Category.assoc, h₁]
  dsimp [presK, presSingle, eD]
  dsimp [K, R]
  simp only [Category.id_comp]
  rw [← Functor.map_comp]
  dsimp [R] at h₂
  change cc.ι.app ⟨i⟩ ≫ e₂.hom = freeBasisMap A i at h₂
  exact congrArg (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map h₂

/-- The underlying free-coproduct comparison isomorphism. -/
noncomputable def derivedCoproductSingleFreeIso
    (A : Type u) [CommRing A] (ι : Type u) :=
  (derivedFreeCoproductData A ι).iso

/-- The coproduct injections are exactly the derived basis inclusions. -/
lemma derivedCoproductSingleFreeIso_injection (A : Type u) [CommRing A]
    (ι : Type u) (i : ι) :
    (DerivedCategory.coproductCofan
      (fun _ : ι => (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of A A))).inj i ≫
      (derivedCoproductSingleFreeIso A ι).hom =
        DerivedCategory.Q.map
          ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map
            (freeBasisMap A i)) :=
  (derivedFreeCoproductData A ι).injection i

section KoszulPowerBounds

/-- Every positive Koszul power is in the unshifted coproduct-and-extension
closure of the first Koszul cone. -/
theorem koszulConeData_pow_mem_coprod_interval (A : Type u) [CommRing A] (a : A)
    (n : ℕ) (hn : 0 < n) :
    Coprod (shiftInterval (koszulConeData A a).obj 0 0) (koszulConeData A (a ^ n)).obj := by
  let P := Coprod (shiftInterval (koszulConeData A a).obj 0 0)
  have hbase : P (koszulConeData A a).obj :=
    Coprod.of_mem _ (shiftInterval_self _ le_rfl le_rfl)
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : n = 0
      · subst n
        change P (koszulConeData A (a ^ 1)).obj
        rw [pow_one]
        exact hbase
      · have hprev : P (koszulConeData A (a ^ n)).obj := ih (Nat.pos_of_ne_zero h)
        have hcomm : derivedMultiplication A (a ^ n) ≫ derivedMultiplication A a =
            derivedMultiplication A (a ^ (n + 1)) := by
          rw [derivedMultiplication_comp, pow_succ]
        let o := Triangulated.someOctahedron hcomm
          (koszulConeData A (a ^ n)).distinguished
          (koszulConeData A a).distinguished
          (koszulConeData A (a ^ (n + 1))).distinguished
        exact Coprod.of_extension o.triangle o.mem hprev hbase

end KoszulPowerBounds

/-- The free module on the elements of `H⁰(F)`, placed in degree zero, maps to `F` by a morphism
inducing an epimorphism on `H⁰`: the free module is projective, so the surjection onto `H⁰(F)`
lifts (AxiomMath's `DerivedCategory.bijective_homologyFromSingle_of_projective`, StacksFrontier). -/
lemma exists_epi_homologyMap_singleFree (A : Type u) [CommRing A] (F : AffineD A) :
    ∃ ψ : DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).obj ((ModuleCat.free A).obj
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj F))) ⟶ F,
      Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map ψ) := by
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let P := (ModuleCat.free A).obj (H0.obj F)
  let ρ : P ⟶ H0.obj F := freeLinearCombination A (H0.obj F)
  have : Epi ρ := by
    dsimp [ρ]
    infer_instance
  obtain ⟨ψ₀, hψ₀⟩ := (DerivedCategory.bijective_homologyFromSingle_of_projective P F 0).2 ρ
  rw [DerivedCategory.homologyFromSingle_apply] at hψ₀
  let ι := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).inv.app P
  have : Epi (ι ≫ H0.map ψ₀) := hψ₀ ▸ (inferInstance : Epi ρ)
  have : Epi (H0.map ψ₀) := epi_of_epi ι (H0.map ψ₀)
  refine ⟨(DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} A) 0).inv.app P ≫ ψ₀, ?_⟩
  rw [Functor.map_comp]
  infer_instance

/-- If every basis map of the free module on `M`, followed by `ψ`, factors as `s i ≫ β i` through
an object `C i`, then the induced map `∐ C ⟶ F` is an epimorphism on `H⁰` as soon as `ψ` is: `ψ`
factors through it. -/
lemma epi_homologyMap_sigmaDesc (A : Type u) [CommRing A] {M : Type u} {F : AffineD A}
    (ψ : DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).obj ((ModuleCat.free A).obj M)) ⟶ F)
    (hψ : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map ψ))
    (C : M → AffineD A) [HasCoproduct C] (s : ∀ i, ringObject A ⟶ C i) (β : ∀ i, C i ⟶ F)
    (hβ : ∀ i, s i ≫ β i = DerivedCategory.Q.map ((HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).map (freeBasisMap A i)) ≫ ψ) :
    Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map (Sigma.desc β)) := by
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let Kreg : M → CochainComplex (ModuleCat.{u} A) ℤ := fun _ =>
    (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of A A)
  have hKreg : ∀ i : M, (Kreg i).IsKProjective := fun _ =>
    CochainComplex.isKProjective_of_projective _ 0
  let tq : Cofan (fun i : M => DerivedCategory.Q.obj (Kreg i)) :=
    Cofan.mk (∐ C) (fun i => s i ≫ Sigma.ι C i)
  let q0 := @DerivedCategory.coproductDesc (ModuleCat.{u} A) _ _ M Kreg _ _ hKreg tq
  let eL := derivedCoproductSingleFreeIso A M
  have hfactor : ψ = (eL.inv ≫ q0) ≫ Sigma.desc β := by
    apply (cancel_epi eL.hom).mp
    apply (@DerivedCategory.isColimitCoproductCofan
      (ModuleCat.{u} A) _ _ M Kreg _ _ hKreg).hom_ext
    rintro ⟨i⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change (DerivedCategory.coproductCofan Kreg).inj i ≫ eL.hom ≫ ψ =
      (DerivedCategory.coproductCofan Kreg).inj i ≫ q0 ≫ Sigma.desc β
    rw [← Category.assoc, derivedCoproductSingleFreeIso_injection, ← hβ i, ← Category.assoc,
      DerivedCategory.coproductDesc_fac]
    simp [tq]
  exact epi_of_epi_fac (f := H0.map (eL.inv ≫ q0)) (g := H0.map (Sigma.desc β)) (h := H0.map ψ)
    (by rw [← Functor.map_comp, ← hfactor])

/-- Every object of `D_{V(f)}(A)` in `D^{≤0}` receives an `H⁰`-epimorphism from an object of
`D^{≤0}` in the envelope of `K(f)`, a coproduct of Koszul cones `K(f^n)` ([Nee24, Lemma 7.6]).  The
coproduct is taken in `D(A-Mod)`, which has `Type u`-indexed coproducts by AxiomMath's
`Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory` (StacksFrontier,
`Homology/DerivedCategory/LocallySmall.lean`) ([Stacks, Tag 07D9]). -/
theorem idealSupportedH0Cover_supportedGenerator (A : Type u) [CommRing A] (f : A) :
    IdealSupportedH0Cover A _ (fg_span_singleton f)
      (supportedGenerator A f) 2 := by
  intro F hF
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let M : Type u := H0.obj F.obj
  obtain ⟨ψ, hψepi⟩ := exists_epi_homologyMap_singleFree A F.obj
  let basis : ∀ i : M, ringObject A ⟶
      DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).obj ((ModuleCat.free A).obj M)) := fun i =>
    DerivedCategory.Q.map ((HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) 0).map (freeBasisMap A i))
  choose n hn β hβ using fun i : M =>
    NeemanFiniteSupportM4.exists_principal_koszul_factorization A f F.property (basis i ≫ ψ)
  let C : M → AffineD A := fun i => (koszulConeData A (f ^ n i)).obj
  have : HasCoproducts.{u} (AffineD A) :=
    Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory (ModuleCat.{u} A)
  let α : ∐ C ⟶ F.obj := Sigma.desc β
  let P₀ : ObjectProperty (AffineD A) := shiftInterval (supportedGenerator A f).obj 0 0
  have hEamb : Coprod P₀ (∐ C) := by
    let pres : ColimitPresentation (Discrete M) (∐ C) :=
      { diag := Discrete.functor C
        ι := (colimit.cocone (Discrete.functor C)).ι
        isColimit := colimit.isColimit _ }
    exact Coprod.of_colimitPresentation
      (pres.reindex (Discrete.equivalence (equivShrink.{u + 1} M)).inverse)
      (fun j => koszulConeData_pow_mem_coprod_interval A f _ (hn _))
  have hsupp : derivedPowerTorsionProperty A (Ideal.span {f}) (fg_span_singleton f)
      (∐ C) :=
    derivedPowerTorsionProperty_of_ambient_coprod_interval
      A _ (fg_span_singleton f) (supportedGenerator A f) 0 0 hEamb
  let E : PowerTorsionDerivedCategory.{u, u} A (Ideal.span {f}) (fg_span_singleton f) :=
    ⟨∐ C, hsupp⟩
  have hEpre : Coprod (P₀.inverseImage
      (derivedPowerTorsionProperty A (Ideal.span {f}) (fg_span_singleton f)).ι) E := by
    apply supported_coprod_preimage_of_ambient A _
      (fg_span_singleton f) P₀ _ hEamb
    intro Y hY
    exact derivedPowerTorsionProperty_of_ambient_coprod_interval
      A _ (fg_span_singleton f) (supportedGenerator A f) 0 0 hY
  have hEcop : Coprod (shiftInterval (supportedGenerator A f) 0 0) E := by
    rw [← shiftInterval_inverseImage
      A _ (fg_span_singleton f) (supportedGenerator A f) 0 0]
    exact hEpre
  have hEnv : envelope (supportedGenerator A f) (-2) 2 E := by
    apply envelope_mono (supportedGenerator A f) (a := 0) (b := 0)
      (a' := -2) (b' := 2) (by omega) (by omega)
    exact ObjectProperty.le_retractClosure _ E hEcop
  have hEb : (powerTorsionStandardTStructure A (Ideal.span {f})
      (fg_span_singleton f)).le 0 E := by
    let t₀ := powerTorsionStandardTStructure A (Ideal.span {f})
      (fg_span_singleton f)
    let (J : Type (u + 1)) : (t₀.le 0).IsClosedUnderColimitsOfShape (Discrete J) :=
      TStructure.le_isClosedUnderColimitsOfShape t₀ 0 (Discrete J)
    let : (t₀.le 0).IsTriangulatedClosed₂ := TStructure.le_isTriangulatedClosed₂ t₀ 0
    refine Coprod.le (Q := t₀.le 0) ?_ E hEcop
    rintro Y ⟨k, hk₀, hk₁, ⟨e⟩⟩
    have hk : k = 0 := by omega
    subst k
    apply (t₀.le 0).prop_of_iso e.symm
    exact (t₀.le 0).prop_of_iso ((shiftFunctorZero
      (PowerTorsionDerivedCategory.{u, u} A (Ideal.span {f})
          (fg_span_singleton f)) ℤ).symm.app _)
      (supportedGenerator_mem_le_zero A f)
  let ι := (derivedPowerTorsionProperty A (Ideal.span {f}) (fg_span_singleton f)).ι
  let qfree' : E ⟶ F := ι.preimage α
  refine ⟨E, qfree', hEnv, hEb, ?_⟩
  have hαepi : Epi (H0.map α) :=
    epi_homologyMap_sigmaDesc A ψ hψepi C (fun i => (koszulConeData A (f ^ n i)).second) β hβ
  change Epi (H0.map (ι.map qfree'))
  have hq : ι.map qfree' = α := ι.map_preimage (X := E) (Y := F) α
  rw [hq]
  exact hαepi

end FreeCover

end

end RelativeWeakApprox.Affine
