/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.RingTheory.Finiteness.Ideal
import FourierMukai.ForStacks.RingTheory.Koszul.DerivedKoszul
import FourierMukai.WeakApproximability.Affine.ModuleDerivedCategory
import FourierMukai.WeakApproximability.Affine.SupportedTStructure
import FourierMukai.WeakApproximability.AisleClosure
import FourierMukai.WeakApproximability.CoreflectiveSubcategory
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.AlgebraicGeometry.Duality.KoszulOrthogonality.AffineDetection
import StacksFrontier.Homology.DerivedCategory.ModelComparisonGeneration
import StacksFrontier.Homology.Perfect.KoszulSpreadingOut
import StacksFrontier.RingTheory.Koszul.PowerLift.KoszulPowerLift

/-!
# Weak approximation data on the derived category with supports of a ring

For a finite sequence `f₁, …, f_r` of elements of a commutative ring `A`, the Koszul object
`K(f₁, …, f_r)` is a compact object of `D_{V(f₁, …, f_r)}(A)` that detects zero, and every object of
`D^{≤0}` is approximated by coproducts of Koszul objects of powers `f₁^{e+1}, …, f_r^{e+1}`: a
surjection from a free module `L` onto `H⁰(F)` lifts to a map `L[0] ⟶ F`, whose composites
`A[0] ⟶ F` with the basis maps factor through such Koszul objects because the cohomology of `F` is
power torsion ([Nee24, Section 7]).

## Main definitions

* `FourierMukai.WeakApproximability.Affine.supportedKoszul`: `K(f₁, …, f_r)` as an object of
  `D_{V(f₁, …, f_r)}(A)`.

## Main results

* `FourierMukai.WeakApproximability.Affine.isCompactAb_supportedKoszul`: `K(f₁, …, f_r)` is compact.
* `FourierMukai.WeakApproximability.Affine.isZeroDetecting_supportedKoszul`: it detects zero through
  its shifts.
* `FourierMukai.WeakApproximability.Affine.exists_derivedKoszul_pow_factorization`: a map from
  `A[0]` to an object supported on `V(f₁, …, f_r)` factors through the Koszul object of a power of
  the sequence.
* `FourierMukai.WeakApproximability.Affine.exists_factorization_sigmaDesc`: a map from a free module
  factors through a coproduct when its composites with the basis maps factor through the summands.
* `FourierMukai.WeakApproximability.Affine.exists_h0_epi_supportedKoszul`: the `H⁰`-epimorphism from
  a coproduct of Koszul objects.
* `FourierMukai.WeakApproximability.Affine.exists_weakApproximationData_supportedKoszul`: weak
  approximation data with the generator `K(f₁, …, f_r)` and the standard `t`-structure.

## References

* [Nee24, Construction 7.3, Lemma 7.6]
* [LP26, Corollary 1.2] (`cor:weak_approx_spaces`), affine base case
* [Stacks Project, Tag 08E3](https://stacks.math.columbia.edu/tag/08E3)
* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
-/

@[expose] public section

namespace FourierMukai.WeakApproximability.Affine

open CategoryTheory Limits Pretriangulated Triangulated
open Dualizing (derivedPowerTorsionProperty PowerTorsionDerivedCategory)
open DerivedCategory (bijective_homologyFromSingle_of_projective homologyFromSingle
  homologyFromSingle_comp)
open Stacks.Koszul.Truncation StacksDraft.DerivedModel

universe u

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)

/-- The Koszul object `K(f₁, …, f_r)` as an object of `D_{V(f₁, …, f_r)}(A)`. -/
@[simps]
def supportedKoszul : PowerTorsionDerivedCategory.{u, u} A _ (Ideal.fg_span_range f) :=
  ⟨derivedKoszul f, isIPowerTorsion_homology_derivedKoszul f⟩

/-- `K(f₁, …, f_r)` is compact in `D_{V(f₁, …, f_r)}(A)`. -/
theorem isCompactAb_supportedKoszul : IsCompactAb.{u + 1} (supportedKoszul f) :=
  isCompactAb_of_fullyFaithful (derivedPowerTorsionProperty A _ (Ideal.fg_span_range f)).ι _
    (isCompactAb_of_isPerfect (StacksDraft.Perfect.isPerfect_extend_koszul f))
    fun J ↦ preservesColimitsOfShape_ι_derivedPowerTorsionProperty A _ _ (Discrete J)

/-- `K(f₁, …, f_r)` lies in `D^{≤0}` of `D_{V(f₁, …, f_r)}(A)`. -/
lemma supportedKoszul_mem_le_zero :
    (powerTorsionStandardTStructure A _ (Ideal.fg_span_range f)).le 0 (supportedKoszul f) :=
  powerTorsionStandardTStructure_le_iff_isLE.2 (isLE_derivedKoszul f)

/-- There is an integer `n > 0` such that `K(f₁, …, f_r)` is in `D^{≤n}` of `D_{V(f₁, …, f_r)}(A)`
and has no nonzero map to `D^{≤-n}`, because it is perfect. -/
lemma exists_supportedKoszul_mem_le_and_hom_eq_zero :
    ∃ n : ℤ, 0 < n ∧
      (powerTorsionStandardTStructure A _ (Ideal.fg_span_range f)).le n (supportedKoszul f) ∧
      ∀ Y, (powerTorsionStandardTStructure A _ (Ideal.fg_span_range f)).le (-n) Y →
        homZeroLeft Y (supportedKoszul f) := by
  obtain ⟨n, hn, hle, h⟩ := exists_isLE_and_hom_eq_zero_of_isPerfect
    (StacksDraft.Perfect.isPerfect_extend_koszul f)
  refine ⟨n, hn, powerTorsionStandardTStructure_le_iff_isLE.2 hle, fun Y hY g ↦ ?_⟩
  let P := derivedPowerTorsionProperty A _ (Ideal.fg_span_range f)
  exact P.ι.map_injective ((h _ (powerTorsionStandardTStructure_le_iff_isLE.1 hY) (P.ι.map g)).trans
    (P.ι.map_zero (supportedKoszul f) Y).symm)

/-- Every map from `A[0]` to an object of `D(A)` supported on `V(f₁, …, f_r)` factors through
the Koszul object of `f₁^{e+1}, …, f_r^{e+1}` for some `e` (AxiomMath's
`Stacks.Koszul.PowerLift.exists_koszulPower_lift_koszulCochain`, [Stacks, Tag 08E3]). -/
lemma exists_derivedKoszul_pow_factorization {F : DerivedCategory (ModuleCat.{u} A)}
    (hF : derivedPowerTorsionProperty A _ (Ideal.fg_span_range f) F)
    (s : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ F) :
    ∃ (e : ℕ) (a : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
      derivedKoszul fun i ↦ f i ^ (e + 1)) (b : (derivedKoszul fun i ↦ f i ^ (e + 1)) ⟶ F),
      a ≫ b = s := by
  have h (i : Fin r) (n : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj F) :
      ∃ k : ℕ, f i ^ k • x = 0 := by
    obtain ⟨k, _, hk⟩ := hF n x
    exact ⟨k, hk _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) k)⟩
  obtain ⟨e, t, ht⟩ := Stacks.Koszul.PowerLift.exists_koszulPower_lift_koszulCochain f F
    (fun i n _ _ ↦ h i n) s
  exact ⟨e, _, t, ht.symm⟩

/-- `K(f₁, …, f_r)` detects zero on `D_{V(f₁, …, f_r)}(A)` through its shifts (AxiomMath's
`Stacks.Koszul.Truncation.isZero_of_forall_hom_derivedKoszul_eq_zero`, stated at its locally small
model of `D(A)` and carried to Mathlib's standard model along `StacksDraft.DerivedModel.modelEquiv`;
[Stacks, Tag 09IR]). -/
theorem isZeroDetecting_supportedKoszul : IsZeroDetecting (supportedKoszul f) := by
  intro F hF
  let P := derivedPowerTorsionProperty A _ (Ideal.fg_span_range f)
  suffices IsZero F.obj by
    rw [IsZero.iff_id_eq_zero] at this ⊢
    exact P.ι.map_injective (by simpa using this)
  have h (n : ℤ) := homZeroLeft_shift_obj P (hF n)
  let h₁ := HasDerivedCategory.standard (ModuleCat.{u} A)
  let h₂ : HasDerivedCategory.{u} (ModuleCat.{u} A) := ModuleCat.hasDerivedCategory
  refine isZero_of_isZero_modelEquiv_functor_obj h₁ h₂ F.obj
    (isZero_of_forall_hom_derivedKoszul_eq_zero f _ (fun i n x ↦ ?_)
      (forall_hom_shift_eq_zero_modelEquiv h₁ h₂ _ F.obj h))
  let e := ((modelHomologyFunctorIso h₁ h₂ n).app F.obj).toLinearEquiv
  obtain ⟨k, _, hk⟩ := F.property n (e x)
  refine ⟨k, e.injective ?_⟩
  rw [map_smul, map_zero]
  exact hk _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) k)

/-- Let `L` be the free module on a set `I`.  If the composite of `ψ : L[0] ⟶ F` with each basis map
`A[0] ⟶ L[0]` factors as `a i ≫ b i` through an object `K i`, then `ψ` factors through the map
`∐ K ⟶ F` with components `b i`. -/
lemma exists_factorization_sigmaDesc {I : Type u} {F : DerivedCategory (ModuleCat.{u} A)}
    (ψ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (I →₀ A)) ⟶ F)
    (K : I → DerivedCategory (ModuleCat.{u} A)) [HasCoproduct K]
    (a : ∀ i, (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ K i)
    (b : ∀ i, K i ⟶ F)
    (hab : ∀ i, a i ≫ b i = (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      (ModuleCat.ofHom (Finsupp.lsingle i)) ≫ ψ) :
    ∃ s, s ≫ Sigma.desc b = ψ := by
  let v (i : I) := homologyFromSingle (ModuleCat.of A A) (∐ K) 0 (a i ≫ Sigma.ι K i)
  obtain ⟨s, hs⟩ := (bijective_homologyFromSingle_of_projective (ModuleCat.of A (I →₀ A)) (∐ K) 0).2
    (ModuleCat.ofHom (Finsupp.linearCombination A fun i ↦ (v i).hom (1 : A)))
  refine ⟨s, (bijective_homologyFromSingle_of_projective _ F 0).1 ?_⟩
  rw [homologyFromSingle_comp, hs]
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring ?_)
  have h : v i ≫ (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map (Sigma.desc b) =
      ModuleCat.ofHom (Finsupp.lsingle i) ≫ homologyFromSingle (ModuleCat.of A (I →₀ A)) F 0 ψ := by
    rw [← homologyFromSingle_comp, Category.assoc, Sigma.ι_comp_desc, hab]
    simpa using ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{u} A) 0).inv.naturality_assoc (ModuleCat.ofHom (Finsupp.lsingle i)) _).symm
  simpa using congrArg (fun φ ↦ φ.hom (1 : A)) h

/-- Every object of `D_{V(f₁, …, f_r)}(A)` receives an `H⁰`-epimorphism from a coproduct of
Koszul objects `K(f₁^{e+1}, …, f_r^{e+1})`, which lies in the closure of `K(f₁, …, f_r)` under
coproducts and extensions ([Nee24, Lemma 7.6]): the surjection from a free module `L` onto `H⁰(F)`
is a map `L[0] ⟶ F`, and it factors through such a coproduct because its components `A[0] ⟶ F`
factor through Koszul objects. -/
theorem exists_h0_epi_supportedKoszul
    (F : PowerTorsionDerivedCategory.{u, u} A _ (Ideal.fg_span_range f)) :
    ∃ (E : PowerTorsionDerivedCategory.{u, u} A _ (Ideal.fg_span_range f)) (α : E ⟶ F),
      Coprod.{u + 1} (shiftInterval (supportedKoszul f) 0 0) E ∧
        Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map
          ((derivedPowerTorsionProperty A _ (Ideal.fg_span_range f)).ι.map α)) := by
  let P := derivedPowerTorsionProperty A _ (Ideal.fg_span_range f)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let I : Type u := H.obj F.obj
  let ρ : ModuleCat.of A (I →₀ A) ⟶ H.obj F.obj :=
    ModuleCat.ofHom (Finsupp.linearCombination A id)
  have hρ : Epi ρ := (ModuleCat.epi_iff_surjective _).2 fun x ↦
    ⟨Finsupp.single x 1, by simp [ρ]⟩
  obtain ⟨ψ, hψ⟩ := (bijective_homologyFromSingle_of_projective _ F.obj 0).2 ρ
  choose e a b hab using fun i : I ↦ exists_derivedKoszul_pow_factorization f F.property
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      (ModuleCat.ofHom (Finsupp.lsingle i)) ≫ ψ)
  have : HasCoproducts.{u} (DerivedCategory (ModuleCat.{u} A)) :=
    Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory (ModuleCat.{u} A)
  let K (i : I) := derivedKoszul fun j ↦ f j ^ (e i + 1)
  obtain ⟨s, hs⟩ := exists_factorization_sigmaDesc ψ K a b hab
  let Q := shiftInterval (supportedKoszul f).obj 0 0
  have hQ : Q ≤ P := by
    rintro Y ⟨k, _, _, ⟨i⟩⟩
    exact P.prop_of_iso i.symm (P.le_shift (-k) _ (supportedKoszul f).property)
  have hK : Coprod.{u + 1} Q (∐ K) :=
    .of_colimitPresentation ((ColimitPresentation.colimit (Discrete.functor K)).reindex
      (Discrete.equivalence (equivShrink.{u + 1} _)).inverse) fun _ ↦
        derivedKoszul_pow_mem _ (.of_mem _ (shiftInterval_self _ le_rfl le_rfl)) _
  refine ⟨⟨∐ K, coprod_le_of_coreflective P hQ _ hK⟩, P.homMk (Sigma.desc b), ?_, ?_⟩
  · rw [← inverseImage_ι_shiftInterval P]
    exact coprod_inverseImage_ι P hQ hK
  · rw [← hs, homologyFromSingle_comp] at hψ
    rw [← hψ] at hρ
    change Epi (H.map (Sigma.desc b))
    exact epi_of_epi (homologyFromSingle _ _ 0 s) _

/-- **Weak approximation data on `D_{V(f₁, …, f_r)}(A)`** ([LP26, Corollary 1.2], affine base case;
[Nee24, Lemma 7.6]) with the generator `K(f₁, …, f_r)` and the standard `t`-structure. -/
theorem exists_weakApproximationData_supportedKoszul :
    ∃ W : WeakApproximationData.{u + 1}
        (PowerTorsionDerivedCategory.{u, u} A _ (Ideal.fg_span_range f)),
      W.G = supportedKoszul f ∧
        W.t = powerTorsionStandardTStructure A _ (Ideal.fg_span_range f) := by
  let t := powerTorsionStandardTStructure A _ (Ideal.fg_span_range f)
  obtain ⟨n, hn, hle, hhom⟩ := exists_supportedKoszul_mem_le_and_hom_eq_zero f
  exact ⟨{
    G := supportedKoszul f
    t := t
    A := n
    isWeakApproximationData.A_pos := hn
    isWeakApproximationData.G_compact := isCompactAb_supportedKoszul f
    isWeakApproximationData.G_isZeroDetecting := isZeroDetecting_supportedKoszul f
    isWeakApproximationData.G_mem_le := hle
    isWeakApproximationData.hom_vanishing hY g := hhom _ hY g
    isWeakApproximationData.exists_triangle F hF := by
      obtain ⟨E, α, hE, hα⟩ := exists_h0_epi_supportedKoszul f F
      have hE₀ : t.le 0 E := by
        refine coprod_le_tStructure_le t ?_ E hE
        rintro Y ⟨k, _, _, ⟨i⟩⟩
        exact (t.le 0).prop_of_iso i.symm
          (t.le_shift 0 (-k) 0 (by lia) _ (supportedKoszul_mem_le_zero f))
      obtain ⟨D, g, h, hT, hD⟩ := exists_supported_triangle_of_h0_epi α hE₀ hF hα
      exact ⟨E, D, α, g, h, hT, envelope_mono _ (by lia) (by lia) _
        (ObjectProperty.le_retractClosure _ E hE), hD⟩ }, rfl, rfl⟩

end

end FourierMukai.WeakApproximability.Affine
