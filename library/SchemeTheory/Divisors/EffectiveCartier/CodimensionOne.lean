/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/CodimensionOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.UFD
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.Divisors.EffectiveCartier.StalkwiseRegular

/-!
# Codimension-one integral subschemes over unique factorization local rings

Let `X` be a locally Noetherian scheme and `D ⊆ X` an integral closed subscheme of codimension
one.  If `𝒪_{X,x}` is a unique factorization domain for every `x ∈ D`, then `D` is an effective
Cartier divisor.

## Main results

* `AlgebraicGeometry.isEffectiveCartierDivisor_of_codimension_one_of_uniqueFactorizationMonoid`: a
  codimension-one integral closed subscheme is an effective Cartier divisor when the ambient local
  rings along it are UFDs

## References

* [Stacks Project, Tag 0AGA](https://stacks.math.columbia.edu/tag/0AGA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.Divisors TopologicalSpace

universe u

namespace AlgebraicGeometry

private theorem affine_prime_height_one_gives_stalk_regular
    {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)
    (U : X.affineOpens) (hxU : x ∈ U.1)
    (p : Ideal Γ(X, U)) (hp : p.IsPrime)
    (hpU : p ≤ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal)
    (hheight : p.height = 1)
    (hUFD : UniqueFactorizationMonoid (X.presheaf.stalk x))
    (hI : I.ideal U = p) :
    ∃ f : X.presheaf.stalk x,
      IsRegular f ∧ IdealSheafData.stalk I x = Ideal.span {f} := by
  let q := U.2.primeIdealOf ⟨x, hxU⟩
  let S := X.presheaf.stalk x
  let _ : Algebra Γ(X, U) S := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime S q.asIdeal := U.2.isLocalization_stalk ⟨x, hxU⟩
  have hdisj : Disjoint (q.asIdeal.primeCompl : Set Γ(X, U)) (p : Set Γ(X, U)) :=
    Set.disjoint_left.mpr fun _ hrq hrp ↦ hrq (hpU hrp)
  let J : Ideal S := Ideal.map (algebraMap Γ(X, U) S) p
  have : J.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl S p hp hdisj
  have hJ : J.height = 1 := by
    rw [IsLocalization.height_map_of_disjoint q.asIdeal.primeCompl p hdisj, hheight]
  have : IsDomain S := (isDomain_iff_cancelMulZero_and_nontrivial S).2
    ⟨inferInstance, inferInstance⟩
  have hprincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hJ
  refine ⟨hprincipal.generator, .of_ne_zero fun hf ↦ Ideal.ne_bot_of_height_eq_one hJ ?_, ?_⟩
  · rw [← hprincipal.span_singleton_generator, hf, Ideal.span_singleton_eq_bot]
  · rw [IdealSheafData.stalk_eq_map_germ I x U hxU, hI]
    exact hprincipal.span_singleton_generator.symm

/-- The image of the generic point of `I.subscheme` is a generic point of `I.support`. -/
private lemma isGenericPoint_subschemeι_genericPoint {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsIntegral I.subscheme] :
    IsGenericPoint (I.subschemeι (_root_.genericPoint I.subscheme)) (I.support : Set X) := by
  have h := (genericPoint_spec I.subscheme).image I.subschemeι.continuous
  simpa [I.range_subschemeι, I.support.isClosed.closure_eq] using h

/-- The generic point of `I.subscheme` lies in every open set meeting `I.support`. -/
private lemma genericPoint_mem_of_mem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsIntegral I.subscheme] {x : X} (hx : x ∈ I.support) {U : X.Opens} (hxU : x ∈ U) :
    I.subschemeι (_root_.genericPoint I.subscheme) ∈ U :=
  ((isGenericPoint_subschemeι_genericPoint I).mem_open_set_iff U.isOpen).2 ⟨x, hx, hxU⟩

/-- A point of an affine open lies in the support iff its prime contains the ideal of `I`. -/
private lemma primeIdealOf_mem_zeroLocus_iff {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) {w : X} (hw : w ∈ U.1) :
    U.2.primeIdealOf ⟨w, hw⟩ ∈ PrimeSpectrum.zeroLocus (I.ideal U : Set Γ(X, U)) ↔
      w ∈ I.support := by
  rw [← U.2.fromSpec_preimage_zeroLocus]
  change U.2.fromSpec (U.2.primeIdealOf ⟨w, hw⟩) ∈ X.zeroLocus (U := U.1) (I.ideal U) ↔ _
  rw [U.2.fromSpec_primeIdealOf]
  exact (I.mem_support_iff_of_mem hw).symm

/-- The height of the prime of a point `y` in an affine open is the codimension of the closure of
`y`. -/
private lemma height_primeIdealOf_eq_codimension {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U)
    {y : X} (hy : y ∈ U) :
    (hU.primeIdealOf ⟨y, hy⟩).asIdeal.height =
      codimension (IrreducibleCloseds.closureSingleton y) := by
  have h : IrreducibleCloseds.closureSingleton y = (irreducibleSetEquivPoints (α := X)).symm y :=
    IrreducibleCloseds.ext rfl
  let y' : U.toScheme := ⟨y, hy⟩
  have h₁ : Order.coheight (hU.isoSpec.hom y') = Order.coheight y' :=
    coheight_eq_of_isOpenImmersion hU.isoSpec.hom
  have h₂ : Order.coheight (U.ι y') = Order.coheight y' := coheight_eq_of_isOpenImmersion U.ι
  rw [codimension_eq_coheight, h, Order.coheight_orderIso]
  exact (idealHeight_eq_coheight (CommRingCat.of Γ(X, U)) (hU.primeIdealOf ⟨y, hy⟩)).trans
    (h₁.trans h₂.symm)

/-- Let `I` cut out an integral closed subscheme of codimension one. On an affine open `U` meeting
it, the ideal of `I` is a prime of height one. -/
private theorem isPrime_ideal_and_height_eq_one {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsIntegral I.subscheme] (x : X) (hx : x ∈ I.support) (U : X.affineOpens) (hxU : x ∈ U.1)
    (hcodim : codimension (IrreducibleCloseds.closureSingleton
      (I.subschemeι (_root_.genericPoint I.subscheme))) = 1) :
    (I.ideal U).IsPrime ∧ (I.ideal U).height = 1 := by
  have hU : IsAffineOpen U.1 := U.2
  have hyU := genericPoint_mem_of_mem_support I hx hxU
  have hgen := isGenericPoint_subschemeι_genericPoint I
  have _ : Nonempty (I.subschemeι ⁻¹ᵁ U.1) := ⟨⟨_, hyU⟩⟩
  have hprime : (I.ideal U).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp
    ((I.subschemeObjIso U).commRingCatIsoToRingEquiv.isDomain_iff.mp inferInstance)
  have hIdeal : (hU.primeIdealOf ⟨_, hyU⟩).asIdeal = I.ideal U := by
    refine le_antisymm ?_ ((primeIdealOf_mem_zeroLocus_iff I U hyU).mpr hgen.mem)
    let z : PrimeSpectrum Γ(X, U) := ⟨I.ideal U, hprime⟩
    have hzU : hU.fromSpec z ∈ U.1 :=
      (Set.ext_iff.1 hU.range_fromSpec _).1 ⟨z, rfl⟩
    have hz : hU.primeIdealOf ⟨_, hzU⟩ = z :=
      hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
    have hzI : hU.fromSpec z ∈ I.support := (primeIdealOf_mem_zeroLocus_iff I U hzU).mp
      (hz.symm ▸ (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl)
    refine (PrimeSpectrum.le_iff_specializes _ z).mpr
      (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp ?_)
    rw [hU.fromSpec_primeIdealOf]
    exact hgen.specializes hzI
  exact ⟨hprime, by rw [← hIdeal, height_primeIdealOf_eq_codimension, hcodim]⟩

/-- A codimension-one integral closed subscheme is an effective Cartier
divisor when the ambient local rings along it are UFDs. -/
@[stacks 0AGA, ega "IV 21.7.4" "c) => a'')", ega "IV 21.6.9" "(ii) c) ⇒ b)"]
theorem isEffectiveCartierDivisor_of_codimension_one_of_uniqueFactorizationMonoid
    {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (hcodim : codimension (IrreducibleCloseds.closureSingleton
      (I.subschemeι (_root_.genericPoint I.subscheme))) = 1)
    (hUFD : ∀ x : X, x ∈ I.support →
      UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    IsEffectiveCartierDivisor I := by
  refine isEffectiveCartierDivisor_of_stalk_regular_principal I fun x hx ↦ ?_
  obtain ⟨W, hW, hxW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := x) (by simp)
  let U : X.affineOpens := ⟨W, hW⟩
  have hxU : x ∈ U.1 := hxW
  obtain ⟨hprime, hheight⟩ := isPrime_ideal_and_height_eq_one I x hx U hxU hcodim
  have hqx := (primeIdealOf_mem_zeroLocus_iff I U hxU).mpr hx
  exact affine_prime_height_one_gives_stalk_regular I x U hxU (I.ideal U) hprime
    ((PrimeSpectrum.mem_zeroLocus _ _).mp hqx) hheight (hUFD x hx) rfl

end AlgebraicGeometry

end
