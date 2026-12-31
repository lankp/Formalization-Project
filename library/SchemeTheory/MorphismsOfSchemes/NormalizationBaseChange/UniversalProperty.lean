/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationBaseChange/UniversalProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MorphismsOfSchemes.Normalization.Relative
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# The normalization of a scheme and of its reduction

Let `X` be a scheme whose quasi-compact opens have finitely many irreducible components.

## Main results

* `AlgebraicGeometry.Scheme.exists_normalizationScheme_iso_reduction`: the normalization of `X` is
  that of its reduction.
* `AlgebraicGeometry.mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes`: the nonzerodivisors of a
  reduced ring are the elements outside all minimal primes.

## References

* [Stacks Project, Tag 035O](https://stacks.math.columbia.edu/tag/035O)
* [Stacks Project, Tag 034M](https://stacks.math.columbia.edu/tag/034M)
* [Stacks Project, Tag 00EW](https://stacks.math.columbia.edu/tag/00EW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-! ### The ring-level lift into a normal ring -/

/-- A normal ring is integrally closed in its total ring of fractions. -/
@[ega "IV 6.14.1.1" "(i)"]
theorem IsNormalRing.exists_algebraMap_eq_of_isIntegral {B : Type u} [CommRing B]
    (hB : IsNormalRing B) {x : FractionRing B} (hx : IsIntegral B x) :
    ∃ b : B, algebraMap B (FractionRing B) b = x :=
  letI := hB.isIntegrallyClosed
  IsIntegrallyClosed.isIntegral_iff.mp hx

/-- The map on total rings of fractions induced by a ring map carrying non-zerodivisors to
non-zerodivisors. -/
noncomputable def RingHom.fractionRingMap {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hreg : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ) :
    FractionRing A →+* FractionRing B :=
  IsLocalization.map (FractionRing B) φ hreg

/-- The induced map on total rings of fractions commutes with the two localization maps. -/
theorem RingHom.algebraMap_comp_eq_fractionRingMap_comp {A B : Type u} [CommRing A]
    [CommRing B] (φ : A →+* B) (hreg : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ) :
    (algebraMap B (FractionRing B)).comp φ =
      (φ.fractionRingMap hreg).comp (algebraMap A (FractionRing A)) := by
  ext a
  simp [RingHom.fractionRingMap]

/-- The value at one element of the lift of `φ` to the integral closure of `A` in its total ring
of fractions. -/
noncomputable def IsNormalRing.liftIntegralClosureFractionRingValue {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B)
    (hreg : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ) (hB : IsNormalRing B)
    (x : integralClosure A (FractionRing A)) : B :=
  Classical.choose (hB.exists_algebraMap_eq_of_isIntegral
    (IsIntegral.map_of_comp_eq φ (φ.fractionRingMap hreg)
      (RingHom.algebraMap_comp_eq_fractionRingMap_comp φ hreg) x.2))

/-- The defining property of `IsNormalRing.liftIntegralClosureFractionRingValue`. -/
theorem IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B)
    (hreg : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ) (hB : IsNormalRing B)
    (x : integralClosure A (FractionRing A)) :
    algebraMap B (FractionRing B)
        (IsNormalRing.liftIntegralClosureFractionRingValue φ hreg hB x) =
      φ.fractionRingMap hreg x.1 :=
  Classical.choose_spec (hB.exists_algebraMap_eq_of_isIntegral
    (IsIntegral.map_of_comp_eq φ (φ.fractionRingMap hreg)
      (RingHom.algebraMap_comp_eq_fractionRingMap_comp φ hreg) x.2))

/-- Let `φ : A → B` be a ring map carrying non-zerodivisors to non-zerodivisors, and let `B` be a
normal ring.  Then `φ` extends to the integral closure of `A` in its total ring of fractions: the
induced map on total rings of fractions carries an element integral over `A` to an element
integral over `B`, and `B` is integrally closed in its own total ring of fractions. -/
noncomputable def IsNormalRing.liftIntegralClosureFractionRing {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B)
    (hreg : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ) (hB : IsNormalRing B) :
    integralClosure A (FractionRing A) →+* B where
  toFun := IsNormalRing.liftIntegralClosureFractionRingValue φ hreg hB
  map_one' := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue, map_one]
    exact map_one _
  map_mul' x y := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue,
      IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue,
      IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue]
    exact map_mul _ x.1 y.1
  map_zero' := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue, map_zero]
    exact map_zero _
  map_add' x y := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_add, IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue,
      IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue,
      IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue]
    exact map_add _ x.1 y.1

/-- The values of `IsNormalRing.liftIntegralClosureFractionRing`. -/
@[simp]
theorem IsNormalRing.liftIntegralClosureFractionRing_apply {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B)
    (hreg : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ) (hB : IsNormalRing B)
    (x : integralClosure A (FractionRing A)) :
    IsNormalRing.liftIntegralClosureFractionRing φ hreg hB x =
      IsNormalRing.liftIntegralClosureFractionRingValue φ hreg hB x := rfl

/-- The lift of `φ` to the integral closure restricts to `φ`. -/
theorem IsNormalRing.liftIntegralClosureFractionRing_comp_algebraMap {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B)
    (hreg : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ) (hB : IsNormalRing B) :
    (IsNormalRing.liftIntegralClosureFractionRing φ hreg hB).comp
      (algebraMap A (integralClosure A (FractionRing A))) = φ := by
  ext a
  apply IsFractionRing.injective B (FractionRing B)
  rw [RingHom.comp_apply, IsNormalRing.liftIntegralClosureFractionRing_apply,
    IsNormalRing.algebraMap_liftIntegralClosureFractionRingValue]
  exact (congrArg (fun k : A →+* FractionRing B => k a)
    (RingHom.algebraMap_comp_eq_fractionRingMap_comp φ hreg)).symm

/-- The lift of `φ` to the integral closure is the only ring map restricting to `φ`: every
element of the integral closure has a non-zerodivisor multiple coming from `A`. -/
theorem IsNormalRing.liftIntegralClosureFractionRing_unique {A B : Type u}
    [CommRing A] [CommRing B] (φ : A →+* B)
    (hreg : nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ) (hB : IsNormalRing B)
    (ψ : integralClosure A (FractionRing A) →+* B)
    (hψ : ψ.comp (algebraMap A (integralClosure A (FractionRing A))) = φ) :
    ψ = IsNormalRing.liftIntegralClosureFractionRing φ hreg hB := by
  ext x
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) x.1
  have hx : x * algebraMap A (integralClosure A (FractionRing A)) s.1 =
      algebraMap A (integralClosure A (FractionRing A)) a := Subtype.ext hs
  have key (τ : integralClosure A (FractionRing A) →+* B)
      (hτ : τ.comp (algebraMap A (integralClosure A (FractionRing A))) = φ) :
      τ x * φ s.1 = φ a := by
    have hτA (b : A) : τ (algebraMap A (integralClosure A (FractionRing A)) b) = φ b :=
      congrArg (fun k : A →+* B => k b) hτ
    simpa only [map_mul, hτA] using congrArg τ hx
  have hzero :
      (ψ x - IsNormalRing.liftIntegralClosureFractionRing φ hreg hB x) * φ s.1 = 0 := by
    rw [sub_mul, (key ψ hψ).trans
      (key _ (IsNormalRing.liftIntegralClosureFractionRing_comp_algebraMap φ hreg hB)).symm]
    simp
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hreg s.2)).2 _ hzero)

/-! ### Non-zerodivisors in a reduced ring -/

/-- An element of a reduced ring is a nonzerodivisor if and only if it lies in no minimal prime. -/
theorem mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes
    {B : Type u} [CommRing B] [IsReduced B] (b : B) :
    b ∈ nonZeroDivisors B ↔ ∀ p ∈ minimalPrimes B, b ∉ p := by
  constructor
  · intro hb p hp hbp
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hbp hp hb
  · intro hb
    rw [mem_nonZeroDivisors_iff_right]
    intro c hcb
    by_contra hne
    have hcnot : c ∉ sInf (minimalPrimes B) := by
      rw [Ideal.sInf_minimalPrimes]
      simpa [Ideal.radical_bot_of_isReduced] using hne
    have hcnot' : ¬ ∀ p ∈ minimalPrimes B, c ∈ p := by
      simpa only [Ideal.mem_sInf] using hcnot
    push Not at hcnot'
    obtain ⟨p, hp, hcp⟩ := hcnot'
    have hmul : c * b ∈ p := by rw [hcb]; exact p.zero_mem
    rcases hp.isPrime.mem_or_mem hmul with hcp' | hbp
    · exact hcp hcp'
    · exact hb p hp hbp

/-- A ring map under which every minimal prime of the target contracts to a minimal prime of the
source carries non-zerodivisors to non-zerodivisors, provided the target is reduced. -/
theorem map_mem_nonZeroDivisors_of_comap_minimalPrimes
    {A B : Type u} [CommRing A] [CommRing B] [IsReduced B] (φ : A →+* B)
    (hmap : ∀ q ∈ minimalPrimes B, Ideal.comap φ q ∈ minimalPrimes A) :
    nonZeroDivisors A ≤ (nonZeroDivisors B).comap φ := by
  intro a ha
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_forall_notMem_minimalPrimes]
  intro q hq hφa
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes
    (q := Ideal.comap φ q) (show a ∈ Ideal.comap φ q from hφa) (hmap q hq) ha

namespace AlgebraicGeometry

/-! ### Preliminaries on generic points and normality -/

/-- An open subscheme of a normal scheme is normal, for an arbitrary open immersion. -/
private theorem isNormal_of_isOpenImmersion {V Z : Scheme.{u}} [IsNormal Z] (i : V ⟶ Z)
    [IsOpenImmersion i] : IsNormal V := by
  rw [isNormal_iff_stalk_normal]
  intro x
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed (Z.presheaf.stalk (i x)) := IsNormal.stalk_normal _
  have : IsDomain (V.presheaf.stalk x) := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e⟩

/-- The global sections of an affine normal scheme form a normal ring. -/
private theorem isNormalRing_sections_top {V : Scheme.{u}} [IsAffine V] [IsNormal V] :
    IsNormalRing Γ(V, ⊤) := by
  have h := (isNormal_tfae V).out 1 2
  simpa using h.mp (inferInstance : IsNormal V) ⟨⊤, isAffineOpen_top V⟩

/-! ### The affine-local lift -/

/-- The generic-point hypothesis, read on an affine chart: every minimal prime of the chart of
the source contracts to a minimal prime of the chart of the target. -/
private theorem comap_mem_minimalPrimes_appLE {X Z : Scheme.{u}} (f : Z ⟶ X)
    (U : X.Opens) (V : Z.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (hgeneric : ∀ η : genericPoints Z, f η.1 ∈ genericPoints X) :
    ∀ q ∈ minimalPrimes Γ(Z, V),
      Ideal.comap (f.appLE U V hVU).hom q ∈ minimalPrimes Γ(X, U) := by
  intro q hq
  let ηV : genericPoints (V : Set Z) := (genericPointsAffineOpenEquiv hV).symm ⟨q, hq⟩
  let ηZV : {η : genericPoints Z // η.1 ∈ V} := (Scheme.genericPointsInOpenEquiv Z V).symm ηV
  have hηVsubtype : ((Scheme.genericPointsInOpenEquiv Z V ηZV).1 : V) = (ηV.1 : V) :=
    congrArg (fun ξ : genericPoints (V : Set Z) => (ξ.1 : V))
      (Equiv.apply_symm_apply (Scheme.genericPointsInOpenEquiv Z V) ηV)
  let ηZ : genericPoints Z := ηZV.1
  have hηX : f ηZ.1 ∈ genericPoints X := hgeneric ηZ
  have hηU : (f ηZ.1 : X) ∈ U := hVU ηZV.2
  let ηXU : {η : genericPoints X // η.1 ∈ U} := ⟨⟨f ηZ.1, hηX⟩, hηU⟩
  let p : minimalPrimes Γ(X, U) := genericPointsInOpenEquivMinimalPrimes hU ηXU
  have hq' : (q : Ideal Γ(Z, V)) = (hV.primeIdealOf ⟨ηZ.1, ηZV.2⟩).asIdeal := by
    calc
      (q : Ideal Γ(Z, V)) =
          (genericPointsAffineOpenEquiv hV ηV : minimalPrimes Γ(Z, V)) :=
        (congrArg Subtype.val (Equiv.apply_symm_apply (genericPointsAffineOpenEquiv hV)
          (⟨q, hq⟩ : minimalPrimes Γ(Z, V)))).symm
      _ = (hV.isoSpec.hom ηV.1).asIdeal := genericPointsAffineOpenEquiv_asIdeal hV ηV
      _ = (hV.primeIdealOf ⟨ηZ.1, ηZV.2⟩).asIdeal := by
        simp only [IsAffineOpen.primeIdealOf]
        exact (congrArg (fun x : V => (hV.isoSpec.hom x).asIdeal) hηVsubtype).symm
  have hp' : (p : Ideal Γ(X, U)) = (hU.primeIdealOf ⟨f ηZ.1, hηU⟩).asIdeal := by
    simpa [p, ηXU, ηZ] using genericPointsInOpenEquivMinimalPrimes_asIdeal hU ηXU
  have hcomap : Ideal.comap (f.appLE U V hVU).hom
      (hV.primeIdealOf ⟨ηZ.1, ηZV.2⟩).asIdeal =
      (hU.primeIdealOf ⟨f ηZ.1, hηU⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU ηZV.2)
  rw [hq', hcomap]
  exact hp'.symm ▸ p.property

/-- The lift of an affine normal scheme into the normalization over an affine open, built from
the ring-level lift of `IsNormalRing.liftIntegralClosureFractionRing` through the affine
description of the normalization over an affine open. -/
private noncomputable def affineLiftToNormalization {X V : Scheme.{u}} [IsReduced X]
    [IsAffine V] [IsNormal V]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (U : X.Opens) (hU : IsAffineOpen U) (φ : Γ(X, U) →+* Γ(V, ⊤))
    (hmap : ∀ q ∈ minimalPrimes Γ(V, ⊤), Ideal.comap φ q ∈ minimalPrimes Γ(X, U)) :
    V ⟶ X.normalizationScheme hX := by
  letI : IsAffine U := hU
  let lift := IsNormalRing.liftIntegralClosureFractionRing φ
    (map_mem_nonZeroDivisors_of_comap_minimalPrimes φ hmap) isNormalRing_sections_top
  let c : (X.normalization hX ⁻¹ᵁ U).toScheme ≅
      Spec (.of (integralClosure Γ(X, U) (FractionRing Γ(X, U)))) :=
    preimageNormalizationIsoSpecIntegralClosure hX U hU.isoSpec.symm
  exact V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift) ≫ c.inv ≫
    (X.normalization hX ⁻¹ᵁ U).ι

private theorem affineLiftToNormalization_fac_aux1 {X : Scheme.{u}} [IsReduced X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) {U : X.Opens}
    (hU : IsAffineOpen U) :
    let A := Γ(X, U)
    let W := X.normalization hX ⁻¹ᵁ U
    let c : W.toScheme ≅ Spec (.of (integralClosure A (FractionRing A))) :=
      preimageNormalizationIsoSpecIntegralClosure hX U hU.isoSpec.symm
    c.inv ≫ X.normalization hX ∣_ U ≫ hU.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ↑A ↥(integralClosure (↑A) (FractionRing ↑A)))) := by
  intro A W c
  have hchart := preimageNormalizationIsoSpecIntegralClosure_hom_comp hX U hU.isoSpec.symm
  change c.hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap A (integralClosure A (FractionRing A)))) =
    (X.normalization hX ∣_ U) ≫ hU.isoSpec.hom at hchart
  calc
    _ = c.inv ≫ c.hom ≫ Spec.map
        (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) := by
          rw [← hchart]
    _ = _ := by simp

private theorem affineLiftToNormalization_fac_aux2 {X V : Scheme.{u}} [IsAffine V] [IsNormal V]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) {U : X.Opens}
    (hU : IsAffineOpen U) {φ : Γ(X, U) →+* Γ(V, ⊤)}
    (hmap : ∀ q ∈ minimalPrimes Γ(V, ⊤), Ideal.comap φ q ∈ minimalPrimes Γ(X, U)) :
    let A := Γ(X, U)
    let lift := IsNormalRing.liftIntegralClosureFractionRing φ
      (map_mem_nonZeroDivisors_of_comap_minimalPrimes φ hmap) isNormalRing_sections_top
    let W := X.normalization hX ⁻¹ᵁ U
    ∀ (c : ↑W ≅ Spec ↧↥(integralClosure (↑A) (FractionRing ↑A))),
    c.inv ≫ X.normalization hX ∣_ U ≫ hU.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ↑A ↥(integralClosure (↑A) (FractionRing ↑A)))) →
    V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift) ≫ c.inv ≫ X.normalization hX ∣_ U =
      V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.isoSpec.inv := by
  intro A lift W c hc
  apply (cancel_mono hU.isoSpec.hom).1
  calc
    _ = V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift) ≫
        (c.inv ≫ (X.normalization hX ∣_ U) ≫ hU.isoSpec.hom) := by
          simp only [Category.assoc]
    _ = V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap A (integralClosure A (FractionRing A)))) := by rw [hc]
    _ = V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
            IsNormalRing.liftIntegralClosureFractionRing_comp_algebraMap]
    _ = (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.isoSpec.inv) ≫
        hU.isoSpec.hom := by simp

/-- The affine-local lift lies over the given morphism. -/
private theorem affineLiftToNormalization_fac {X V : Scheme.{u}} [IsReduced X]
    [IsAffine V] [IsNormal V]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (U : X.Opens) (hU : IsAffineOpen U) (φ : Γ(X, U) →+* Γ(V, ⊤))
    (hmap : ∀ q ∈ minimalPrimes Γ(V, ⊤), Ideal.comap φ q ∈ minimalPrimes Γ(X, U)) :
    affineLiftToNormalization hX U hU φ hmap ≫ X.normalization hX =
      V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec := by
  have : IsAffine U := hU
  let A := Γ(X, U)
  let lift := IsNormalRing.liftIntegralClosureFractionRing φ
    (map_mem_nonZeroDivisors_of_comap_minimalPrimes φ hmap) isNormalRing_sections_top
  let W := X.normalization hX ⁻¹ᵁ U
  let c : W.toScheme ≅ Spec (.of (integralClosure A (FractionRing A))) :=
    preimageNormalizationIsoSpecIntegralClosure hX U hU.isoSpec.symm
  have hc : c.inv ≫ (X.normalization hX ∣_ U) ≫ hU.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) :=
    affineLiftToNormalization_fac_aux1 hX hU
  dsimp [affineLiftToNormalization, A, lift, W, c]
  simp only [Category.assoc]
  have hlocal : V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift) ≫ c.inv ≫
      (X.normalization hX ∣_ U) =
        V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.isoSpec.inv :=
    affineLiftToNormalization_fac_aux2 hX hU hmap c hc
  rw [← morphismRestrict_ι]
  calc
    _ = (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift) ≫ c.inv ≫
        (X.normalization hX ∣_ U)) ≫ U.ι := by rfl
    _ = (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.isoSpec.inv) ≫ U.ι :=
          congrArg (fun k : V ⟶ U.toScheme => k ≫ U.ι) hlocal
    _ = V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec := by
          simp [Category.assoc]

private theorem affineLift_unique_aux1 {X V : Scheme.{u}} [IsAffine V]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) {U : X.Opens}
    (hU : IsAffineOpen U) {f : V ⟶ X} {φ : Γ(X, U) →+* Γ(V, ⊤)}
    (hφ : V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = f)
    {g : V ⟶ X.normalizationScheme hX} (hg : g ≫ X.normalization hX = f)
    {W : (X.normalizationScheme hX).Opens} {gW : V ⟶ ↑W} (hgW : gW ≫ W.ι = g) :
    let A := Γ(X, U)
    let B := Γ(V, ⊤)
    ∀ (c : ↑W ≅ Spec ↧↥(integralClosure (↑A) (FractionRing ↑A))),
    let m : Spec (.of B) ⟶ Spec (.of (integralClosure A (FractionRing A))) :=
      V.isoSpec.inv ≫ gW ≫ c.hom
    c.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) ≫
      hU.fromSpec = W.ι ≫ X.normalization hX →
    m ≫ Spec.map
      (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) =
      Spec.map (CommRingCat.ofHom φ) := by
  intro A B c m hchart'
  classical
  apply (cancel_mono hU.fromSpec).1
  calc
    _ = V.isoSpec.inv ≫ gW ≫
        (c.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap A (integralClosure A (FractionRing A)))) ≫ hU.fromSpec) := by
            simp only [m, Category.assoc]
    _ = V.isoSpec.inv ≫ gW ≫ W.ι ≫ X.normalization hX := by
      simpa only [Category.assoc] using
        congrArg (fun k => V.isoSpec.inv ≫ gW ≫ k) hchart'
    _ = V.isoSpec.inv ≫ f := by rw [← Category.assoc gW, hgW, hg]
    _ = Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec := by
      rw [← hφ]; simp
    _ = _ := rfl

private theorem affineLift_unique_aux2 {X V : Scheme.{u}} {U : X.Opens} {φ : Γ(X, U) →+* Γ(V, ⊤)} :
    let A := Γ(X, U)
    let B := Γ(V, ⊤)
    ∀ (m : Spec ↧↑B ⟶ Spec ↧↥(integralClosure (↑A) (FractionRing ↑A))),
    m ≫ Spec.map
      (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) =
      Spec.map (CommRingCat.ofHom φ) →
    let ψ : CommRingCat.of (integralClosure A (FractionRing A)) ⟶ CommRingCat.of B :=
      Spec.homEquiv m
    CommRingCat.ofHom
      (ψ.hom.comp (algebraMap A (integralClosure A (FractionRing A)))) =
      CommRingCat.ofHom φ := by
  intro A B m hspec ψ
  classical
  apply (Spec.map_injective).eq_iff.mp
  calc
    Spec.map (CommRingCat.ofHom
        (ψ.hom.comp (algebraMap A (integralClosure A (FractionRing A))))) =
        Spec.map ψ ≫ Spec.map
          (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) := by
            rw [← Spec.map_comp]; rfl
    _ = m ≫ Spec.map
        (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) := by
          simp [ψ]
    _ = Spec.map (CommRingCat.ofHom φ) := hspec

private theorem affineLift_unique_aux3 {X V : Scheme.{u}} [IsReduced X] [IsAffine V]
    [IsNormal V] (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    {U : X.Opens} (hU : IsAffineOpen U) {φ : Γ(X, U) →+* Γ(V, ⊤)}
    (hmap : ∀ q ∈ minimalPrimes Γ(V, ⊤), Ideal.comap φ q ∈ minimalPrimes Γ(X, U))
    {g : V ⟶ X.normalizationScheme hX} :
    let A := Γ(X, U)
    let W : (X.normalizationScheme hX).Opens := X.normalization hX ⁻¹ᵁ U
    let c : W.toScheme ≅ Spec (.of (integralClosure A (FractionRing A))) :=
      preimageNormalizationIsoSpecIntegralClosure hX U hU.isoSpec.symm
    ∀ (gW : V ⟶ ↑W),
    gW ≫ W.ι = g →
    let B := Γ(V, ⊤)
    let m : Spec (.of B) ⟶ Spec (.of (integralClosure A (FractionRing A))) :=
      V.isoSpec.inv ≫ gW ≫ c.hom
    let ψ : CommRingCat.of (integralClosure A (FractionRing A)) ⟶ CommRingCat.of B :=
      Spec.homEquiv m
    CommRingCat.Hom.hom ψ =
      IsNormalRing.liftIntegralClosureFractionRing φ
      (map_mem_nonZeroDivisors_of_comap_minimalPrimes φ hmap) isNormalRing_sections_top →
    g = affineLiftToNormalization hX U hU φ hmap := by
  intro A W c gW hgW B m ψ hψ
  let lift := IsNormalRing.liftIntegralClosureFractionRing φ
    (map_mem_nonZeroDivisors_of_comap_minimalPrimes φ hmap) isNormalRing_sections_top
  classical
  have hm : m = Spec.map (CommRingCat.ofHom lift) := by
    apply Spec.homEquiv.injective
    simpa [ψ, lift] using congrArg CommRingCat.ofHom hψ
  calc
    g = gW ≫ W.ι := hgW.symm
    _ = V.isoSpec.hom ≫ m ≫ c.inv ≫ W.ι := by simp [m]
    _ = V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom lift) ≫ c.inv ≫ W.ι := by rw [hm]

private theorem affineLift_unique_aux4 {X V : Scheme.{u}} [IsReduced X] [IsAffine V] [IsNormal V]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) {U : X.Opens}
    (hU : IsAffineOpen U) {f : V ⟶ X} {φ : Γ(X, U) →+* Γ(V, ⊤)}
    (hφ : V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = f)
    (hmap : ∀ q ∈ minimalPrimes Γ(V, ⊤), Ideal.comap φ q ∈ minimalPrimes Γ(X, U))
    {g : V ⟶ X.normalizationScheme hX} (hg : g ≫ X.normalization hX = f) :
    let A := Γ(X, U)
    let W : (X.normalizationScheme hX).Opens := X.normalization hX ⁻¹ᵁ U
    let c : W.toScheme ≅ Spec (.of (integralClosure A (FractionRing A))) :=
      preimageNormalizationIsoSpecIntegralClosure hX U hU.isoSpec.symm
    c.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap ↑A ↥(integralClosure (↑A) (FractionRing ↑A)))) =
      X.normalization hX ∣_ U ≫ hU.isoSpec.hom →
    ∀ (gW : V ⟶ ↑W),
    gW ≫ W.ι = g → g = affineLiftToNormalization hX U hU φ hmap := by
  intro A W c hchart gW hgW
  let B := Γ(V, ⊤)
  let lift := IsNormalRing.liftIntegralClosureFractionRing φ
    (map_mem_nonZeroDivisors_of_comap_minimalPrimes φ hmap) isNormalRing_sections_top
  let m : Spec (.of B) ⟶ Spec (.of (integralClosure A (FractionRing A))) :=
    V.isoSpec.inv ≫ gW ≫ c.hom
  classical
  have hchart' : c.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) ≫
      hU.fromSpec = W.ι ≫ X.normalization hX := by
    rw [← Category.assoc, hchart]
    simp only [Category.assoc, hU.isoSpec_hom_fromSpec]
    exact morphismRestrict_ι (X.normalization hX) U
  have hspec : m ≫ Spec.map
      (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) =
      Spec.map (CommRingCat.ofHom φ) := affineLift_unique_aux1 hX hU hφ hg hgW c hchart'
  let ψ : CommRingCat.of (integralClosure A (FractionRing A)) ⟶ CommRingCat.of B :=
    Spec.homEquiv m
  have hψAcat : CommRingCat.ofHom
      (ψ.hom.comp (algebraMap A (integralClosure A (FractionRing A)))) =
      CommRingCat.ofHom φ := affineLift_unique_aux2 m hspec
  have hψA : ψ.hom.comp (algebraMap A (integralClosure A (FractionRing A))) = φ :=
    congrArg CommRingCat.Hom.hom hψAcat
  have hψ := IsNormalRing.liftIntegralClosureFractionRing_unique φ
    (map_mem_nonZeroDivisors_of_comap_minimalPrimes φ hmap) isNormalRing_sections_top
    ψ.hom hψA
  exact affineLift_unique_aux3 hX hU hmap gW hgW hψ

/-- The affine-local lift is the only lift. -/
private theorem affineLift_unique {X V : Scheme.{u}} [IsReduced X] [IsAffine V] [IsNormal V]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (U : X.Opens) (hU : IsAffineOpen U) (f : V ⟶ X) (hfU : ∀ x : V, f x ∈ U)
    (φ : Γ(X, U) →+* Γ(V, ⊤))
    (hφ : V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec = f)
    (hmap : ∀ q ∈ minimalPrimes Γ(V, ⊤), Ideal.comap φ q ∈ minimalPrimes Γ(X, U))
    (g : V ⟶ X.normalizationScheme hX) (hg : g ≫ X.normalization hX = f) :
    g = affineLiftToNormalization hX U hU φ hmap := by
  classical
  let A := Γ(X, U)
  let B := Γ(V, ⊤)
  let W := X.normalization hX ⁻¹ᵁ U
  let c : W.toScheme ≅ Spec (.of (integralClosure A (FractionRing A))) :=
    preimageNormalizationIsoSpecIntegralClosure hX U hU.isoSpec.symm
  let lift := IsNormalRing.liftIntegralClosureFractionRing φ
    (map_mem_nonZeroDivisors_of_comap_minimalPrimes φ hmap) isNormalRing_sections_top
  have hchart : c.hom ≫ Spec.map
      (CommRingCat.ofHom (algebraMap A (integralClosure A (FractionRing A)))) =
      (X.normalization hX ∣_ U) ≫ hU.isoSpec.hom :=
    preimageNormalizationIsoSpecIntegralClosure_hom_comp hX U hU.isoSpec.symm
  have hrange : Set.range g.base ⊆ (W : Set (X.normalizationScheme hX)) := by
    rintro y ⟨x, rfl⟩
    change (X.normalization hX) (g x) ∈ U
    rw [← Scheme.Hom.comp_apply, hg]
    exact hfU x
  have hrange' : Set.range g.base ⊆ Set.range W.ι := by
    simpa only [Scheme.Opens.range_ι] using hrange
  let gW := IsOpenImmersion.lift W.ι g hrange'
  have hgW : gW ≫ W.ι = g := IsOpenImmersion.lift_fac _ _ _
  let m : Spec (.of B) ⟶ Spec (.of (integralClosure A (FractionRing A))) :=
    V.isoSpec.inv ≫ gW ≫ c.hom
  exact affineLift_unique_aux4 hX hU hφ hmap hg hchart gW hgW

/-! ### Gluing the affine-local lifts -/

/-- The index set of the cover of the source by affine opens mapping into affine opens of the
target. -/
private def normalizationLiftIndex {X Z : Scheme.{u}} (f : Z ⟶ X) :=
  {p : X.Opens × Z.Opens // IsAffineOpen p.1 ∧ IsAffineOpen p.2 ∧ p.2 ≤ f ⁻¹ᵁ p.1}

/-- The cover of the source indexed by `normalizationLiftIndex`. -/
private noncomputable def normalizationLiftCover {X Z : Scheme.{u}} (f : Z ⟶ X) : Z.OpenCover :=
  Z.openCoverOfIsOpenCover (fun i : normalizationLiftIndex f => i.1.2) (by
    apply TopologicalSpace.IsOpenCover.mk
    ext z
    constructor
    · intro _
      trivial
    · intro _
      simp only [Opens.mem_iSup, SetLike.mem_coe]
      obtain ⟨_, ⟨U, hU, rfl⟩, hfzU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f z)) isOpen_univ
      obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ :=
        Z.isBasis_affineOpens.exists_subset_of_mem_open hfzU (f ⁻¹ᵁ U).2
      exact ⟨⟨(U, V), hU, hV, hVU⟩, hzV⟩)

/-- The chart ring map of one member of the cover. -/
private noncomputable def normalizationLiftChartHom {X Z : Scheme.{u}} (f : Z ⟶ X)
    (i : normalizationLiftIndex f) : Γ(X, i.1.1) →+* Γ(i.1.2.toScheme, ⊤) :=
  i.1.2.topIso.inv.hom.comp (f.appLE i.1.1 i.1.2 i.2.2.2).hom

/-- The generic-point hypothesis read on one member of the cover. -/
private theorem normalizationLiftChartHom_comap_minimalPrimes {X Z : Scheme.{u}} (f : Z ⟶ X)
    (hgeneric : ∀ η : genericPoints Z, f η.1 ∈ genericPoints X)
    (i : normalizationLiftIndex f) :
    ∀ q ∈ minimalPrimes Γ(i.1.2.toScheme, ⊤),
      Ideal.comap (normalizationLiftChartHom f i) q ∈ minimalPrimes Γ(X, i.1.1) := by
  intro q hq
  let V : Z.Opens := i.1.2
  let q' : Ideal Γ(Z, V) := Ideal.comap V.topIso.inv.hom q
  have hq' : q' ∈ minimalPrimes Γ(Z, V) := by
    have hbij : Function.Bijective V.topIso.inv.hom :=
      ConcreteCategory.bijective_of_isIso V.topIso.inv
    have hker : (⊥ : Ideal Γ(V, ⊤)).comap V.topIso.inv.hom = ⊥ := by
      change RingHom.ker V.topIso.inv.hom = ⊥
      exact (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
    have hq'' := Ideal.minimalPrimes_comap_of_surjective
      (f := V.topIso.inv.hom) hbij.2 (by simpa using hq)
    change (⊥ : Ideal Γ(Z, V)).IsMinimalPrime (Ideal.comap V.topIso.inv.hom q)
    rw [← hker]
    exact hq''
  have hr := comap_mem_minimalPrimes_appLE f i.1.1 V i.2.1 i.2.2.1 i.2.2.2 hgeneric q' hq'
  dsimp [normalizationLiftChartHom]
  rw [← Ideal.comap_comap]
  simpa [q'] using hr

/-- The affine-local lift on one member of the cover. -/
private noncomputable def normalizationLiftOnIndex {X Z : Scheme.{u}} [IsReduced X] [IsNormal Z]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (f : Z ⟶ X) (hgeneric : ∀ η : genericPoints Z, f η.1 ∈ genericPoints X)
    (i : normalizationLiftIndex f) : (i.1.2).toScheme ⟶ X.normalizationScheme hX :=
  letI : IsAffine i.1.2.toScheme := i.2.2.1
  letI : IsNormal i.1.2.toScheme := isNormal_open i.1.2
  affineLiftToNormalization hX i.1.1 i.2.1 (normalizationLiftChartHom f i)
    (normalizationLiftChartHom_comap_minimalPrimes f hgeneric i)

/-- For affine opens `V` of `Z` and `U` of `X` with `f V ⊆ U`, the map `Γ(X, U) → Γ(V, ⊤)` induces
the restriction of `f` to `V`. -/
private theorem isoSpec_hom_comp_specMap_appLE {X Z : Scheme.{u}} (f : Z ⟶ X) {U : X.Opens}
    {V : Z.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    [IsAffine V.toScheme] :
    V.toScheme.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (V.topIso.inv.hom.comp (f.appLE U V hVU).hom)) ≫ hU.fromSpec =
      V.ι ≫ f := by
  have hchart : V.toScheme.isoSpec.hom ≫ Spec.map V.topIso.inv = hV.isoSpec.hom := rfl
  have hmap : Spec.map (CommRingCat.ofHom (V.topIso.inv.hom.comp (f.appLE U V hVU).hom)) =
      Spec.map V.topIso.inv ≫ Spec.map (f.appLE U V hVU) :=
    Spec.map_comp (f.appLE U V hVU) V.topIso.inv
  refine (congrArg (fun φ ↦ V.toScheme.isoSpec.hom ≫ φ ≫ hU.fromSpec) hmap).trans ?_
  rw [Category.assoc, reassoc_of% hchart, IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU,
    IsAffineOpen.isoSpec_hom_fromSpec_assoc]

/-- The local lift lies over the given morphism. -/
private theorem normalizationLiftOnIndex_fac {X Z : Scheme.{u}} [IsReduced X] [IsNormal Z]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (f : Z ⟶ X) (hgeneric : ∀ η : genericPoints Z, f η.1 ∈ genericPoints X)
    (i : normalizationLiftIndex f) :
    normalizationLiftOnIndex hX f hgeneric i ≫ X.normalization hX = (i.1.2).ι ≫ f := by
  let : IsAffine i.1.2.toScheme := i.2.2.1
  let : IsNormal i.1.2.toScheme := isNormal_open i.1.2
  exact (affineLiftToNormalization_fac hX i.1.1 i.2.1 (normalizationLiftChartHom f i)
    (normalizationLiftChartHom_comap_minimalPrimes f hgeneric i)).trans
      (isoSpec_hom_comp_specMap_appLE f i.2.1 i.2.2.1 i.2.2.2)

/-- The local lift on one member of the cover is the only lift there. -/
private theorem normalizationLiftOnIndex_unique {X Z : Scheme.{u}} [IsReduced X] [IsNormal Z]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (f : Z ⟶ X) (hgeneric : ∀ η : genericPoints Z, f η.1 ∈ genericPoints X)
    (i : normalizationLiftIndex f) (g : i.1.2.toScheme ⟶ X.normalizationScheme hX)
    (hg : g ≫ X.normalization hX = i.1.2.ι ≫ f) :
    g = normalizationLiftOnIndex hX f hgeneric i := by
  let  : IsAffine i.1.2.toScheme := i.2.2.1
  let  : IsNormal i.1.2.toScheme := isNormal_open i.1.2
  exact affineLift_unique hX i.1.1 i.2.1 (i.1.2.ι ≫ f) (fun x ↦ i.2.2.2 x.2)
    (normalizationLiftChartHom f i)
    ((affineLiftToNormalization_fac hX i.1.1 i.2.1 (normalizationLiftChartHom f i)
      (normalizationLiftChartHom_comap_minimalPrimes f hgeneric i)).symm.trans
        (normalizationLiftOnIndex_fac hX f hgeneric i))
    (normalizationLiftChartHom_comap_minimalPrimes f hgeneric i) g hg

/-- Uniqueness of a lift to the normalization, for a reduced target. -/
private theorem normalization_lift_unique_of_isReduced {X Z : Scheme.{u}} [IsReduced X]
    [IsNormal Z]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (f : Z ⟶ X) (hgeneric : ∀ η : genericPoints Z, f η.1 ∈ genericPoints X)
    (g₁ g₂ : Z ⟶ X.normalizationScheme hX)
    (h₁ : g₁ ≫ X.normalization hX = f) (h₂ : g₂ ≫ X.normalization hX = f) : g₁ = g₂ := by
  apply (normalizationLiftCover f).hom_ext
  intro i
  exact (normalizationLiftOnIndex_unique hX f hgeneric i (i.1.2.ι ≫ g₁)
    (by simp [Category.assoc, h₁])).trans
      (normalizationLiftOnIndex_unique hX f hgeneric i (i.1.2.ι ≫ g₂)
        (by simp [Category.assoc, h₂])).symm

/-- The universal property of the normalization, for a reduced target. -/
private theorem existsUnique_lift_normalization_of_isReduced {X Z : Scheme.{u}} [IsReduced X]
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (f : Z ⟶ X) [IsNormal Z]
    (hgeneric : ∀ η : genericPoints Z, f η.1 ∈ genericPoints X) :
    ∃! g : Z ⟶ X.normalizationScheme hX, g ≫ X.normalization hX = f := by
  let 𝒰 := normalizationLiftCover f
  let g := normalizationLiftOnIndex hX f hgeneric
  have hg (i : 𝒰.I₀) : g i ≫ X.normalization hX = 𝒰.f i ≫ f :=
    normalizationLiftOnIndex_fac hX f hgeneric i
  have hglue (i j : 𝒰.I₀) :
      Limits.pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
        Limits.pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    let a := Limits.pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i
    have : IsNormal (Limits.pullback (𝒰.f i) (𝒰.f j)) := isNormal_of_isOpenImmersion a
    apply normalization_lift_unique_of_isReduced hX (a ≫ f)
    · intro η
      exact hgeneric ⟨a η.1,
        mem_genericPoints_of_generalizingMap a.isOpenEmbedding.generalizingMap η.2⟩
    · exact (Category.assoc _ _ _).trans
        ((congrArg (fun k => Limits.pullback.fst (𝒰.f i) (𝒰.f j) ≫ k) (hg i)).trans
          (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans
        ((congrArg (fun k => Limits.pullback.snd (𝒰.f i) (𝒰.f j) ≫ k) (hg j)).trans
          (Limits.pullback.condition_assoc f).symm)
  have hfac : 𝒰.glueMorphisms g hglue ≫ X.normalization hX = f := by
    apply 𝒰.hom_ext
    intro i
    rw [← Category.assoc, 𝒰.ι_glueMorphisms g hglue i]
    exact hg i
  exact ⟨_, hfac, fun g' hg' ↦ normalization_lift_unique_of_isReduced hX f hgeneric _ _ hg' hfac⟩

/-! ### Normalization of the reduction -/

/-- A homeomorphism `X' ⟶ X` that induces isomorphisms of residue fields induces an isomorphism of
the disjoint unions of the spectra of the residue fields at the generic points. -/
private theorem exists_genericPointResidueSpectrum_iso {X X' : Scheme.{u}} (α : X' ⟶ X)
    (e : X' ≃ₜ X) (he : ∀ x, α x = e x) (hres : ∀ x, IsIso (α.residueFieldMap x)) :
    ∃ E : Scheme.genericPointResidueSpectrum X' ≅ Scheme.genericPointResidueSpectrum X,
      E.hom ≫ Scheme.fromGenericPointResidueFields X =
        Scheme.fromGenericPointResidueFields X' ≫ α := by
  let points : genericPoints X' ≃ genericPoints X := e.toEquiv.subtypeEquiv fun x =>
    ⟨mem_genericPoints_of_generalizingMap e.isOpenEmbedding.generalizingMap, fun hx => by
      simpa using mem_genericPoints_of_generalizingMap e.symm.isOpenEmbedding.generalizingMap hx⟩
  let residueIso (ξ : genericPoints X') :
      X.residueField (e ξ.1) ≅ X'.residueField ξ.1 :=
    have := hres ξ.1
    (X.residueFieldCongr (he ξ.1)).symm ≪≫ asIso (α.residueFieldMap ξ.1)
  have hresidueIso (ξ : genericPoints X') :
      Spec.map (residueIso ξ).hom ≫ X.fromSpecResidueField (e ξ.1) =
        X'.fromSpecResidueField ξ.1 ≫ α := by
    dsimp [residueIso]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField (he ξ.1).symm]
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField α ξ.1
  refine ⟨Limits.Sigma.whiskerEquiv
    (g := fun η : genericPoints X => Spec (.of (X.residueField η.1))) points
    fun ξ => (Scheme.Spec.mapIso (residueIso ξ).op).symm, Limits.Sigma.hom_ext _ _ fun ξ => ?_⟩
  refine (Limits.Sigma.ι_comp_map'_assoc _ _ _ _).trans <| (congrArg (_ ≫ ·)
    (Scheme.genericPointResidueSpectrum_ι_fromGenericPointResidueFields X (points ξ))).trans ?_
  exact (hresidueIso ξ).trans
    (Scheme.genericPointResidueSpectrum_ι_fromGenericPointResidueFields_assoc X' ξ α).symm

namespace Scheme

/-- The universal property of the relative normalization of `f : W ⟶ X` over an integral `X`-scheme
`X'`, for a source `W'` isomorphic to `W`. -/
private theorem Hom.normalizationDesc_universalProperty_of_iso {W W' X X' : Scheme.{u}} (E : W' ≅ W)
    (f : W ⟶ X) [QuasiCompact f] [QuasiSeparated f] (f' : W' ⟶ X') (α : X' ⟶ X) [IsIntegralHom α]
    (h : f = (E.inv ≫ f') ≫ α) (T : Scheme.{u}) (j : W' ⟶ T) (q : T ⟶ X') (hq : IsIntegralHom q)
    (hj : j ≫ q = f') :
    ∃! k : f.normalization ⟶ T, (E.hom ≫ f.toNormalization) ≫ k = j ∧
      k ≫ q = f.normalizationDesc (E.inv ≫ f') α h := by
  simpa only [Category.assoc, ← Iso.eq_inv_comp] using
    f.normalizationDesc_universalProperty (E.inv ≫ f') α h T (E.inv ≫ j) q hq
      (by rw [Category.assoc, hj])

/-- **Stacks 035O.** The normalization of `X` is isomorphic over `X` to the normalization of its
reduction. -/
@[stacks 035O,
  stacks 0BXR "normalization of reduction"]
theorem exists_normalizationScheme_iso_reduction (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    ∃ e : X.normalizationScheme hX ≅
        X.nilradical.subscheme.normalizationScheme (X.finite_irreducibleComponents_reduction hX),
      e.hom ≫ X.nilradical.subscheme.normalization
          (X.finite_irreducibleComponents_reduction hX) ≫ X.nilradical.subschemeι =
        X.normalization hX := by
  classical
  let I := X.nilradical
  let α := I.subschemeι
  have hres (x : I.subscheme) : IsIso (α.residueFieldMap x) :=
    isIso_residueFieldMap_of_stalkMap_surjective α x (α.stalkMap_surjective x)
  obtain ⟨E, hE⟩ := exists_genericPointResidueSpectrum_iso α
    X.homeomorphNilradicalSubscheme (fun _ ↦ rfl) hres
  let hred := X.finite_irreducibleComponents_reduction hX
  let f := Scheme.fromGenericPointResidueFields X
  let f' := Scheme.fromGenericPointResidueFields I.subscheme
  have : QuasiCompact f := Scheme.quasiCompactFromGenericPointResidueFields X hX
  have : QuasiSeparated f := Scheme.quasiSeparatedFromGenericPointResidueFields X
  have : QuasiCompact f' :=
    Scheme.quasiCompactFromGenericPointResidueFields I.subscheme hred
  have : QuasiSeparated f' := Scheme.quasiSeparatedFromGenericPointResidueFields I.subscheme
  have hfactor : f = (E.inv ≫ f') ≫ α := by rw [Category.assoc, ← hE, E.inv_hom_id_assoc]
  let g := f.normalizationDesc (E.inv ≫ f') α hfactor
  have hi : (E.hom ≫ f.toNormalization) ≫ g = f' := by
    rw [Category.assoc, f.toNormalization_normalizationDesc (E.inv ≫ f') α hfactor,
      E.hom_inv_id_assoc]
  obtain ⟨e, he, -⟩ := (Scheme.Hom.normalization_universalProperty_iff_existsUnique_iso f'
    (E.hom ≫ f.toNormalization) g hi).1
      (Scheme.Hom.normalizationDesc_universalProperty_of_iso E f f' α hfactor)
  refine ⟨e, ?_⟩
  change (e.hom ≫ f'.fromNormalization) ≫ α = f.fromNormalization
  rw [he.2]
  exact f.normalizationDesc_comp (E.inv ≫ f') α hfactor

private theorem existsUnique_lift_normalization_aux {X Z : Scheme.{u}}
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) {f : Z ⟶ X}
    {f' : Z ⟶ X.nilradical.subscheme} (hf' : f' ≫ X.nilradical.subschemeι = f)
    {e : X.normalizationScheme hX ≅
      X.nilradical.subscheme.normalizationScheme (finite_irreducibleComponents_reduction X hX)}
    (he : e.hom ≫
        X.nilradical.subscheme.normalization (finite_irreducibleComponents_reduction X hX) ≫
          X.nilradical.subschemeι =
      X.normalization hX)
    {g : Z ⟶
      X.nilradical.subscheme.normalizationScheme (finite_irreducibleComponents_reduction X hX)}
    (huniq : ∀
      (y :
        Z ⟶
          X.nilradical.subscheme.normalizationScheme
            (finite_irreducibleComponents_reduction X hX)),
      (fun
              (g :
                Z ⟶
                  X.nilradical.subscheme.normalizationScheme
                    (finite_irreducibleComponents_reduction X hX)) ↦
            g ≫
                X.nilradical.subscheme.normalization
                  (finite_irreducibleComponents_reduction X hX) =
              f')
          y →
        y = g) :
    ∀ (y : Z ⟶ X.normalizationScheme hX),
      (fun (g : Z ⟶ X.normalizationScheme hX) ↦ g ≫ X.normalization hX = f) y → y = g ≫ e.inv := by
  let α := X.nilradical.subschemeι
  intro g' hg'
  have hcomp : (g' ≫ e.hom) ≫ X.nilradical.subscheme.normalization
      (X.finite_irreducibleComponents_reduction hX) = f' := by
    apply (cancel_mono α).1
    simpa only [α, Category.assoc, he, hf'] using hg'
  calc
    g' = (g' ≫ e.hom) ≫ e.inv := by simp
    _ = g ≫ e.inv := by rw [huniq (g' ≫ e.hom) hcomp]

/-- **Stacks Project, Tag 035Q part (4).** A morphism to `X` from a normal scheme each of whose
irreducible components dominates an irreducible component of `X` factors uniquely through the
normalization of `X`. -/
@[stacks 035Q "normalization_universal_property",
  ega "II 6.3.9" "special case",
  ega "IV 8.12.11" "special case"]
theorem existsUnique_lift_normalization {X Z : Scheme.{u}}
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (f : Z ⟶ X) [IsNormal Z]
    (hgeneric : ∀ η : genericPoints Z, f η.1 ∈ genericPoints X) :
    ∃! g : Z ⟶ X.normalizationScheme hX, g ≫ X.normalization hX = f := by
  let α := X.nilradical.subschemeι
  let eX := X.homeomorphNilradicalSubscheme
  have heX (x : X.nilradical.subscheme) : α x = eX x := rfl
  obtain ⟨f', hf', -⟩ := Scheme.existsUnique_lift_nilradical_subschemeι f
  have hf'generic :
      ∀ η : genericPoints Z, f' η.1 ∈ genericPoints X.nilradical.subscheme := by
    intro η
    have heX' : eX.symm (f η.1) = f' η.1 := by
      apply eX.injective
      rw [eX.apply_symm_apply, ← heX, ← Scheme.Hom.comp_apply, hf']
    rw [← heX']
    exact mem_genericPoints_of_generalizingMap
      eX.symm.isOpenEmbedding.generalizingMap (hgeneric η)
  obtain ⟨e, he⟩ := X.exists_normalizationScheme_iso_reduction hX
  have : IsReduced X.nilradical.subscheme := by
    simpa only [Scheme.IdealSheafData.vanishingIdeal_top] using
      Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal (X := X) ⊤
  obtain ⟨g, hg, huniq⟩ := existsUnique_lift_normalization_of_isReduced
    (X.finite_irreducibleComponents_reduction hX) f' hf'generic
  refine ⟨g ≫ e.inv, ?_, ?_⟩
  · rw [← he]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hg, hf']
  · exact existsUnique_lift_normalization_aux hX hf' he huniq

end Scheme

end AlgebraicGeometry

end
