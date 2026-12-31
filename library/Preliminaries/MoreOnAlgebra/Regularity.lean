/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/Regularity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.MoreOnAlgebra.GRing.Criteria
public import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormalSmoothness
public import Preliminaries.MoreOnAlgebra.GeometricallyRegular.FormallySmoothLiftBaseChange
public import SchemeTheory.PropertiesOfSchemes.Serre
import Preliminaries.MoreOnAlgebra.Derivation.Regularity

/-!
# Formally smooth local homomorphisms are regular

Let `f : A → B` be a local homomorphism of Noetherian local rings, and let the completion of `A` be
regular over `A`; for example, let `A` be complete.  If `B` is formally smooth over `A` for the
topology of the maximal ideal, `f` is regular.

The main case is that of a complete domain `A` of characteristic `p`.  Here `B` comes by a finite
base change from a regular ring.  Its derivations, extended from `A`, show that the generic fibre
stays regular under purely inseparable extensions.

## Main results

* `isRegularRingHom_tfae_of_isAdicComplete`: the equivalent conditions for complete rings.
* `isRegularRingHom_tfae_of_isRegularRingHom_adicCompletion`: the equivalent conditions if the
  completion of `A` is regular over `A`.

## References

* [Stacks Project, Tag 07PM](https://stacks.math.columbia.edu/tag/07PM)
* [Stacks Project, Tag 0H7U](https://stacks.math.columbia.edu/tag/0H7U)
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w

/-! ### Extension of derivations -/

/-- The product of `I M` and `I N` is `I (M × N)`. -/
private theorem smul_top_prod {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (I : Ideal R) :
    I • (⊤ : Submodule R (M × N)) =
      Submodule.prod (I • (⊤ : Submodule R M)) (I • (⊤ : Submodule R N)) := by
  apply le_antisymm
  · rw [Submodule.smul_le]
    intro r hr x _
    exact ⟨Submodule.smul_mem_smul hr (Submodule.mem_top : x.1 ∈ (⊤ : Submodule R M)),
      Submodule.smul_mem_smul hr (Submodule.mem_top : x.2 ∈ (⊤ : Submodule R N))⟩
  · intro x hx
    have h₁ : (x.1, (0 : N)) ∈ I • (⊤ : Submodule R (M × N)) := by
      apply Submodule.smul_induction_on
        (p := fun a : M ↦ (a, (0 : N)) ∈ I • (⊤ : Submodule R (M × N))) hx.1
      · intro r hr n hn
        convert Submodule.smul_mem_smul hr
          (show (n, (0 : N)) ∈ (⊤ : Submodule R (M × N)) from Submodule.mem_top) using 1
        simp
      · intro a b ha hb
        simpa only [Prod.mk_add_mk, add_zero] using (I • (⊤ : Submodule R (M × N))).add_mem ha hb
    have h₂ : ((0 : M), x.2) ∈ I • (⊤ : Submodule R (M × N)) := by
      apply Submodule.smul_induction_on
        (p := fun b : N ↦ ((0 : M), b) ∈ I • (⊤ : Submodule R (M × N))) hx.2
      · intro r hr n hn
        convert Submodule.smul_mem_smul hr
          (show ((0 : M), n) ∈ (⊤ : Submodule R (M × N)) from Submodule.mem_top) using 1
        simp
      · intro a b ha hb
        simpa only [Prod.mk_add_mk, zero_add] using (I • (⊤ : Submodule R (M × N))).add_mem ha hb
    convert (I • (⊤ : Submodule R (M × N))).add_mem h₁ h₂ using 1; simp

/-- A congruence in `M × N` modulo `I` is one in each factor. -/
private theorem smodEq_top_prod_iff {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (I : Ideal R) (x y : M × N) :
    x ≡ y [SMOD (I • (⊤ : Submodule R (M × N)))] ↔
      x.1 ≡ y.1 [SMOD (I • (⊤ : Submodule R M))] ∧
        x.2 ≡ y.2 [SMOD (I • (⊤ : Submodule R N))] := by
  simp only [SModEq.sub_mem, smul_top_prod, Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub]

/-- A product of two complete modules is complete. -/
private theorem isAdicComplete_prod {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (I : Ideal R) [IsAdicComplete I M] [IsAdicComplete I N] :
    IsAdicComplete I (M × N) := by
  refine { toIsHausdorff := ?_, toIsPrecomplete := ?_ }
  · constructor
    intro x hx
    have h := fun n ↦ (smodEq_top_prod_iff (I ^ n) x 0).1 (hx n)
    exact Prod.ext (IsHausdorff.haus inferInstance x.1 fun n ↦ (h n).1)
      (IsHausdorff.haus inferInstance x.2 fun n ↦ (h n).2)
  · constructor
    intro f hf
    obtain ⟨l₁, hl₁⟩ := IsPrecomplete.prec inferInstance
      fun {m n} hmn ↦ ((smodEq_top_prod_iff (I ^ m) (f m) (f n)).1 (hf hmn)).1
    obtain ⟨l₂, hl₂⟩ := IsPrecomplete.prec inferInstance
      fun {m n} hmn ↦ ((smodEq_top_prod_iff (I ^ m) (f m) (f n)).1 (hf hmn)).2
    exact ⟨(l₁, l₂), fun n ↦ (smodEq_top_prod_iff (I ^ n) _ _).2 ⟨hl₁ n, hl₂ n⟩⟩

/-- The dual numbers over a complete ring are complete. -/
private theorem isAdicComplete_trivSqZeroExt {B : Type*} [CommRing B] (m : Ideal B)
    [IsAdicComplete m B] :
    IsAdicComplete (m.map (TrivSqZeroExt.inlHom B B)) (TrivSqZeroExt B B) := by
  rw [← TrivSqZeroExt.algebraMap_eq_inlHom]
  exact (IsAdicComplete.map_algebraMap_iff m (TrivSqZeroExt B B)).2
    (show IsAdicComplete m (B × B) from isAdicComplete_prod m)

/-- The homomorphism `a ↦ f(a) + f(D a) ε` to the dual numbers for a derivation `D`. -/
private def derivationTangentMap {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (D : Derivation ℤ A A) : A →+* TrivSqZeroExt B B where
  toFun a := (f a, f (D a))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · change f (a + b) = f a + f b
      exact map_add f a b
    · change f (D (a + b)) = f (D a) + f (D b)
      simp
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · change f (a * b) = f a * f b
      exact map_mul f a b
    · change f (D (a * b)) = f a * f (D b) + f (D a) * f b
      simp [D.leibniz, mul_comm]

/-- A section `S → S[ε]` of the projection is given by a derivation. -/
private theorem exists_derivation_of_fst_eq {S : Type*} [CommRing S]
    (φ : S →+* TrivSqZeroExt S S) (hfst : ∀ s, (φ s).fst = s) :
    ∃ D : Derivation ℤ S S, ∀ s, D s = (φ s).snd := by
  refine ⟨Derivation.mk'
    ((TrivSqZeroExt.sndHom S S).toAddMonoidHom.comp φ.toAddMonoidHom).toIntLinearMap ?_,
    fun s ↦ rfl⟩
  intro a b
  change (φ (a * b)).snd = a * (φ b).snd + b * (φ a).snd
  rw [map_mul]
  change (φ a).fst * (φ b).snd + (φ a).snd * (φ b).fst = a * (φ b).snd + b * (φ a).snd
  rw [hfst a, hfst b]
  ring

/-- Let `A → B` be formally smooth for the `m`-adic topology, and let `F : E → B` have a section
`σ`, a kernel of square zero and a source that is complete for the image of `m`. Then every lift
`A → E` of `A → B` extends to a section `B → E`. -/
private theorem exists_section_of_formallySmoothNAdic {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] {f : A →+* B} (m : Ideal B) [IsAdicComplete m B]
    (hf : RingHom.FormallySmoothNAdic.{max u v} f m) {E : Type (max u v)} [CommRing E]
    (F : E →+* B) (σ : B →+* E) (hσ : ∀ b, F (σ b) = b) (hF : RingHom.ker F ^ 2 = ⊥)
    [IsAdicComplete (m.map σ) E] (g : A →+* E) (hg : F.comp g = f) :
    ∃ φ : B →+* E, (∀ b, F (φ b) = b) ∧ φ.comp f = g := by
  let : TopologicalSpace A := ⊥
  let : TopologicalSpace B := m.adicTopology
  let : TopologicalSpace E := (m.map σ).adicTopology
  have : DiscreteTopology A := ⟨rfl⟩
  have : IsTopologicalRing B := m.ringFilterBasis.isTopologicalRing
  have : IsLinearTopology B B := m.isLinearTopology
  have : IsTopologicalRing E := (m.map σ).ringFilterBasis.isTopologicalRing
  have hm : IsAdic m := rfl
  have hFσ : F.comp σ = RingHom.id B := RingHom.ext hσ
  have hF' : Continuous F := (RingHom.continuous_adic_iff F (m.map σ) m).2 ⟨1, le_rfl, by
    rw [pow_one]
    exact Ideal.map_le_iff_le_comap.1 (by rw [Ideal.map_map, hFσ, Ideal.map_id])⟩
  have hσ' : Continuous σ := (RingHom.continuous_adic_iff σ m (m.map σ)).2 ⟨1, le_rfl, by
    rw [pow_one]
    exact Ideal.le_comap_map⟩
  have : T2Space B := (IsAdic.isHausdorff_iff hm).1 inferInstance
  have hc : IsClosed (RingHom.ker F : Set E) := isClosed_singleton.preimage hF'
  obtain ⟨φ, -, hφ, hφF⟩ := exists_continuous_lift_of_isFormallySmooth_of_isAdic f m hm
    ((isFormallySmooth_iff_formallySmoothNAdic f m hm).2 hf) (m.map σ) rfl (RingHom.ker F) hc 2
    (by lia) (by simp [hF]) g continuous_of_discreteTopology ((Ideal.Quotient.mk _).comp σ)
    (continuous_quot_mk.comp hσ') (RingHom.ext fun a ↦ Ideal.Quotient.eq.2 <| by
      rw [RingHom.mem_ker, map_sub, hσ]
      exact sub_eq_zero.2 (RingHom.congr_fun hg a).symm)
  refine ⟨φ, fun b ↦ ?_, hφ⟩
  have h : φ b - σ b ∈ RingHom.ker F := Ideal.Quotient.eq.1 (RingHom.congr_fun hφF b)
  rwa [RingHom.mem_ker, map_sub, hσ, sub_eq_zero] at h

/-- Derivations extend along homomorphisms to complete rings that are formally smooth for the adic
topology. -/
private theorem exists_derivation_extension_of_formallySmoothNAdic
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) (m : Ideal B) [IsAdicComplete m B]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} f m) (D : Derivation ℤ A A) :
    ∃ D' : Derivation ℤ B B, ∀ a : A, D' (f a) = f (D a) := by
  let e : TrivSqZeroExt B B ≃+* ULift.{max u v} (TrivSqZeroExt B B) := ULift.ringEquiv.symm
  let F₀ : TrivSqZeroExt B B →+* B := (TrivSqZeroExt.fstHom B B B).toRingHom
  let F := F₀.comp e.symm.toRingHom
  let σ : B →+* ULift.{max u v} (TrivSqZeroExt B B) :=
    e.toRingHom.comp (TrivSqZeroExt.inlHom B B)
  have : IsAdicComplete (m.map σ) (ULift.{max u v} (TrivSqZeroExt B B)) := by
    rw [← Ideal.map_map]
    exact (IsAdicComplete.congr_ringEquiv _ e).2 (isAdicComplete_trivSqZeroExt m)
  have hF : RingHom.ker F ^ 2 = ⊥ := by
    have h : RingHom.ker F = (TrivSqZeroExt.kerIdeal B B).map e :=
      (show _ = (TrivSqZeroExt.kerIdeal B B).comap e.symm from rfl).trans (Ideal.comap_symm e)
    rw [h, ← Ideal.map_pow, TrivSqZeroExt.kerIdeal_sq, Ideal.map_bot]
  obtain ⟨φ, hφ, hφf⟩ := exists_section_of_formallySmoothNAdic m hfs F σ (fun _ ↦ rfl) hF
    (e.toRingHom.comp (derivationTangentMap f D)) (RingHom.ext fun _ ↦ rfl)
  obtain ⟨D', hD'⟩ := exists_derivation_of_fst_eq (e.symm.toRingHom.comp φ) hφ
  exact ⟨D', fun a ↦ (hD' (f a)).trans
    (congrArg (fun x ↦ (e.symm x).snd) (RingHom.congr_fun hφf a))⟩

/-! ### Generic fibres over complete domains -/

/-- A regular homomorphism from a local ring is flat with a geometrically regular special fibre. -/
private theorem flat_geometricallyRegular_specialFiber_of_isRegularRingHom
    {A : Type u} {B : Type v} [CommRing A] [IsLocalRing A] [CommRing B]
    [Algebra A B] (h : RingHom.IsRegular (algebraMap A B)) :
    Module.Flat A B ∧
      Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B) := by
  obtain ⟨hf, h⟩ := RingHom.isRegular_algebraMap_iff.mp h
  refine ⟨(RingHom.flat_algebraMap_iff).mp hf, ⟨?_⟩⟩
  intro K _ _ _
  let k := ResidueField A
  let k' := (maximalIdeal A).ResidueField
  let e : k ≃ₐ[A] k' := AlgEquiv.ofBijective (IsScalarTower.toAlgHom A k k')
    (maximalIdeal A).bijective_algebraMap_quotient_residueField
  let : Algebra k' K := ((algebraMap k K).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower k k' K := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap k K x = algebraMap k K (e.symm (e x))
    rw [e.symm_apply_apply]
  have : Algebra.EssFiniteType k' K := Algebra.EssFiniteType.of_comp k k' K
  have : Algebra.IsGeometricallyRegular k' (k' ⊗[A] B) := (h (maximalIdeal A)).2
  have : IsRegularRing (K ⊗[k'] (k' ⊗[A] B)) := inferInstance
  let : Algebra A K := ((algebraMap k K).comp (algebraMap A k)).toAlgebra
  have : IsScalarTower A k K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A k' K := IsScalarTower.to₁₃₄ A k k' K
  have : IsRegularRing (K ⊗[A] B) := IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A k' K K B).toRingEquiv
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A k K K B).symm.toRingEquiv

/-- A flat local algebra over a regular local ring with a geometrically regular special fibre is
regular. See also [SGA, 6 X 7.7]. -/
private theorem isRegularLocalRing_of_flat_geometricallyRegular_specialFiber
    {A : Type u} {B : Type v} [CommRing A] [IsRegularLocalRing A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    [Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B)] :
    IsRegularLocalRing B := by
  have : IsRegularRing (ResidueField A ⊗[A] B) := IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.lid (ResidueField A) (ResidueField A ⊗[A] B)).toRingEquiv
  have : IsRegularRing (ClosedFibre A B) := IsRegularRing.of_ringEquiv
    ((Algebra.TensorProduct.comm A (ResidueField A) B).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
        (maximalIdeal A)).symm.restrictScalars A)).toRingEquiv
  exact isRegularLocalRing_of_flat_of_closedFibre A B inferInstance
    (IsRegularLocalRing.of_isRegularRing_of_isLocalRing _) inferInstance

/-- A finite algebra over a complete local ring is complete for the image of the maximal ideal. -/
private theorem isAdicComplete_map_maximalIdeal_of_finite
    {R : Type u} {S : Type v} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    IsAdicComplete ((maximalIdeal R).map (algebraMap R S)) S := by
  rw [IsAdicComplete.map_algebraMap_iff, ← AdicCompletion.of_bijective_iff]
  refine ⟨AdicCompletion.of_injective_iff.mpr inferInstance, fun y ↦ ?_⟩
  obtain ⟨t, ht⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite (maximalIdeal R) S y
  have hrange : ∀ s : TensorProduct R (AdicCompletion (maximalIdeal R) R) S,
      AdicCompletion.ofTensorProduct (maximalIdeal R) S s ∈
        LinearMap.range (AdicCompletion.of (maximalIdeal R) S) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul r x =>
      obtain ⟨r0, hr0⟩ := (AdicCompletion.of_bijective_iff.mpr
        (inferInstance : IsAdicComplete (maximalIdeal R) R)).surjective r
      rw [AdicCompletion.ofTensorProduct_tmul, ← hr0]
      exact ⟨r0 • x, by rw [map_smul]; rfl⟩
    | add a b ha hb =>
      rw [map_add]
      exact (LinearMap.range (AdicCompletion.of (maximalIdeal R) S)).add_mem ha hb
  obtain ⟨x, hx⟩ := hrange t
  exact ⟨x, hx.trans ht⟩

/-- The generic fibre of a regular algebra is regular. -/
private theorem isRegularRing_tensorProduct_fractionRing
    {A : Type u} {B : Type v} (K : Type w)
    [CommRing A] [CommRing B] [IsRegularRing B] [Algebra A B]
    [Field K] [Algebra A K] [IsFractionRing A K] : IsRegularRing (K ⊗[A] B) := by
  let : Algebra B (K ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  exact isRegularRing_of_isLocalization
    (Algebra.algebraMapSubmonoid B (nonZeroDivisors A))

/-- Let `C` be a domain of finite type over a complete local ring, with fraction field `M`, and `S`
formally smooth over `C` and complete. If `f ∈ C` is not a `p`-th power in `M`, some derivation of a
localization of `S` that is an `M`-algebra maps `f` to a unit. -/
private theorem exists_derivation_isUnit_of_not_pow_fractionRing
    {A C : Type u} {S : Type v} {M : Type u} {U : Type w}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing C] [IsDomain C] [Algebra A C] [Algebra.FiniteType A C]
    {p : ℕ} [Fact p.Prime] [CharP C p]
    [CommRing S] [Algebra C S] (n : Ideal S) [IsAdicComplete n S]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} (algebraMap C S) n)
    [Field M] [Algebra C M] [IsFractionRing C M]
    [CommRing U] [Algebra S U] (Q : Submonoid S) [IsLocalization Q U]
    [Algebra C U] [IsScalarTower C S U] [Algebra M U] [IsScalarTower C M U]
    (f : C) (hf : ¬ ∃ x : M, algebraMap C M f = x ^ p) :
    ∃ D : Derivation ℤ U U, IsUnit (D (algebraMap C U f)) := by
  obtain ⟨D₀, hD₀⟩ :=
    exists_derivation_apply_ne_zero_of_not_pow_fractionRing (R := A) f hf
  obtain ⟨D₁, hD₁⟩ :=
    exists_derivation_extension_of_formallySmoothNAdic (algebraMap C S) n hfs D₀
  refine ⟨DCAG.DerivationExtension.locDeriv D₁ Q U, ?_⟩
  rw [IsScalarTower.algebraMap_apply C S U, DCAG.DerivationExtension.locDeriv_algebraMap, hD₁,
    ← IsScalarTower.algebraMap_apply C S U, IsScalarTower.algebraMap_apply C M U]
  exact (isUnit_iff_ne_zero.mpr
    (by simpa only [map_zero] using (IsFractionRing.injective C M).ne hD₀)).map
      (algebraMap M U)

open IsPurelyInseparable in
/-- For a purely inseparable `x` of exponent `n > 0`, the element `x ^ (p ^ n)` of `K` is not a
`p`-th power. -/
private theorem elemReduct_not_pow_of_elemExponent_pos
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsPurelyInseparable K L] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (x : L) (hx : 0 < elemExponent K x) :
    ¬ ∃ y : K, elemReduct K x = y ^ p := by
  rintro ⟨y, hy⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hx)
  have hpow := algebraMap_elemReduct_eq' K p x
  rw [hy, map_pow, hn, pow_succ, pow_mul] at hpow
  have heq : algebraMap K L y = x ^ p ^ n :=
    (frobenius_inj L p) hpow
  have hle : elemExponent K x ≤ n :=
    elemExponent_le_of_pow_mem' p (RingHom.mem_range.mpr ⟨y, heq⟩)
  lia

/-- The same for elements `f` of the fraction field `M`. -/
private theorem exists_derivation_isUnit_of_not_pow_field
    {A C : Type u} {S : Type v} {M : Type u} {U : Type w}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing C] [IsDomain C] [Algebra A C] [Algebra.FiniteType A C]
    {p : ℕ} [Fact p.Prime] [CharP C p]
    [CommRing S] [Algebra C S] (n : Ideal S) [IsAdicComplete n S]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} (algebraMap C S) n)
    [Field M] [Algebra C M] [IsFractionRing C M]
    [CommRing U] [Algebra S U] (Q : Submonoid S) [IsLocalization Q U]
    [Algebra C U] [IsScalarTower C S U] [Algebra M U] [IsScalarTower C M U]
    (f : M) (hf : ¬ ∃ x : M, f = x ^ p) :
    ∃ D : Derivation ℤ U U, IsUnit (D (algebraMap M U f)) := by
  obtain ⟨a, d, hd, heq⟩ := IsFractionRing.div_surjective C f
  have hdM : algebraMap C M d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let c := a * d ^ (p - 1)
  have hc : algebraMap C M c = f * (algebraMap C M d) ^ p := by
    rw [← heq]
    simp only [c, map_mul, map_pow]
    rw [show (algebraMap C M d) ^ p =
      (algebraMap C M d) ^ (p - 1) * algebraMap C M d by
        rw [← pow_succ, Nat.sub_add_cancel hp]]
    field_simp
  have hcnot : ¬ ∃ x : M, algebraMap C M c = x ^ p := by
    rintro ⟨x, hx⟩
    refine hf ⟨x / algebraMap C M d, ?_⟩
    rw [div_pow, ← hx, hc]
    exact (mul_div_cancel_right₀ f (pow_ne_zero _ hdM)).symm
  obtain ⟨D, hD⟩ := exists_derivation_isUnit_of_not_pow_fractionRing
    (A := A) (M := M) (U := U) n hfs Q c hcnot
  have hpU : (p : U) = 0 := by
    rw [← map_natCast (algebraMap C U), CharP.cast_eq_zero C p, map_zero]
  have hpow : D ((algebraMap M U (algebraMap C M d)) ^ p) = 0 := by
    simp [Derivation.leibniz_pow, nsmul_eq_mul, hpU]
  have hcU : algebraMap C U c =
      algebraMap M U f * (algebraMap M U (algebraMap C M d)) ^ p := by
    rw [IsScalarTower.algebraMap_apply C M U, hc, map_mul, map_pow]
  rw [hcU, D.leibniz, hpow, smul_zero, zero_add] at hD
  exact ⟨D, (IsUnit.mul_iff.mp hD).2⟩

open IsPurelyInseparable Polynomial in
/-- Let `D` be a derivation of the `K`-algebra `R` that maps `x ^ (p ^ n) ∈ K` to a unit, for a
purely inseparable `x` of exponent `n`. Then `R[X] ⧸ (minpoly K x)` is regular. -/
private theorem isRegularRing_adjoinRoot_minpoly {K L R : Type*} [Field K] [Field L] [Algebra K L]
    [IsPurelyInseparable K L] [CommRing R] [Algebra K R] [IsRegularRing R]
    (p : ℕ) [Fact p.Prime] [CharP K p] (x : L) (D : Derivation ℤ R R)
    (hD : IsUnit (D (algebraMap K R (elemReduct K x)))) :
    IsRegularRing (AdjoinRoot ((minpoly K x).map (algebraMap K R))) := by
  have h : (minpoly K x).map (algebraMap K R) =
      X ^ p ^ elemExponent K x - C (algebraMap K R (elemReduct K x)) := by
    simp [minpoly_eq' K p x]
  have H := isRegularRing_quotient_polynomial_sub_C_of_isUnit_derivation
    (algebraMap K R (elemReduct K x)) D hD ((X : Polynomial ℤ) ^ (p ^ elemExponent K x))
  rw [Polynomial.map_pow, Polynomial.map_X] at H
  rw [h]
  exact H

open IsPurelyInseparable IntermediateField Polynomial in
/-- Let `K(x)` be purely inseparable over `K`. If derivations of a regular `K`-algebra `R` map the
elements of `K` that are not `p`-th powers to units, `R ⊗ K(x)` is regular. -/
private theorem isRegularRing_tensorProduct_adjoin_of_exists_derivation
    {K L R : Type*} [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
    [CommRing R] [Algebra K R] [IsRegularRing R]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (hD : ∀ f : K, (¬ ∃ y : K, f = y ^ p) →
      ∃ D : Derivation ℤ R R, IsUnit (D (algebraMap K R f))) (x : L) :
    IsRegularRing (R ⊗[K] K⟮x⟯) := by
  classical
  by_cases hx : elemExponent K x = 0
  · have hxmem : x ∈ (⊥ : IntermediateField K L) := by
      refine ⟨elemReduct K x, ?_⟩
      simpa [hx] using algebraMap_elemReduct_eq' K p x
    rw [adjoin_simple_eq_bot_iff.mpr hxmem]
    exact IsRegularRing.of_ringEquiv
      ((Algebra.TensorProduct.rid K K R).symm.trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[K] R)
          (IntermediateField.botEquiv K L).symm)).toRingEquiv
  obtain ⟨D, hDunit⟩ := hD (elemReduct K x)
    (elemReduct_not_pow_of_elemExponent_pos p x (Nat.pos_of_ne_zero hx))
  have hreg := isRegularRing_adjoinRoot_minpoly p x D hDunit
  let f := minpoly K x
  let q := f.map (algebraMap K R)
  let t : Polynomial (R ⊗[K] K) := f.map
    (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := K)).toRingHom
  let e₁ : R ⊗[K] AdjoinRoot f ≃ₐ[R] AdjoinRoot t := AdjoinRoot.tensorAlgEquiv f t rfl
  let e₂ : AdjoinRoot t ≃ₐ[R] AdjoinRoot q :=
    AdjoinRoot.mapAlgEquiv (Algebra.TensorProduct.rid K R R) t q
      (Associated.of_eq (by
        rw [Polynomial.map_map]
        congr 1
        ext a
        simp [Algebra.smul_def]))
  have : IsRegularRing (R ⊗[K] AdjoinRoot f) :=
    IsRegularRing.of_ringEquiv (e₁.trans e₂).symm.toRingEquiv
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[K] R)
      (adjoinRootEquivAdjoin K (Algebra.IsIntegral.isIntegral x))).toRingEquiv

/-- Let `A` be a complete local domain with fraction field `K`, and `B` complete and formally smooth
over `A`. For an element `f` of a finite extension `M` of `K` that is not a `p`-th power, some
derivation of `B ⊗ M` maps `f` to a unit. -/
private theorem exists_derivation_isUnit_tensorProduct_of_not_pow
    {A K M : Type u} {B : Type v}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Algebra A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field M] [Algebra K M] [Algebra A M] [IsScalarTower A K M] [Module.Finite K M]
    (p : ℕ) [Fact p.Prime] [CharP M p]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} (algebraMap A B) (maximalIdeal B))
    (f : M) (hf : ¬ ∃ x : M, f = x ^ p) :
    ∃ D : Derivation ℤ (B ⊗[A] M) (B ⊗[A] M),
      IsUnit (D (1 ⊗ₜ[A] f)) := by
  obtain ⟨C, hCfin, hCfrac⟩ :=
    Algebra.exists_finite_subalgebra_isFractionRing A K M
  have : CharP C p := C.subtype.charP Subtype.val_injective p
  let S := B ⊗[A] C
  let U := B ⊗[A] M
  let : Algebra C S := Algebra.TensorProduct.rightAlgebra
  let : Algebra M U := Algebra.TensorProduct.rightAlgebra
  let : Algebra C U := ((algebraMap M U).comp (algebraMap C M)).toAlgebra
  have hCMU : IsScalarTower C M U := IsScalarTower.of_algebraMap_eq' rfl
  let F : S →ₐ[A] U := Algebra.TensorProduct.map (AlgHom.id A B)
    (IsScalarTower.toAlgHom A C M)
  let : Algebra S U := F.toRingHom.toAlgebra
  have hCSU : IsScalarTower C S U := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower B S U := .of_algebraMap_eq fun _ ↦ rfl
  let Q : Submonoid S := (nonZeroDivisors C).map
    (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := C))
  have : IsLocalization Q U := IsLocalization.tensorProduct_tensorProduct_right A B
    (nonZeroDivisors C) M (RingHom.ext fun _ ↦ rfl)
  let n : Ideal S := (maximalIdeal B).map (algebraMap B S)
  have : IsAdicComplete n S := isAdicComplete_map_maximalIdeal_of_finite
  have hs : RingHom.FormallySmoothNAdic.{max u v} (algebraMap C S) n :=
    RingHom.FormallySmoothNAdic.baseChange (R' := C) (maximalIdeal B) hfs
  exact @exists_derivation_isUnit_of_not_pow_field A C S M U
    _ _ _ _ _ _ _ _ p _ _ _ _ n _ hs _ _ _ _ _ Q _ _ hCSU _ hCMU f hf

open IntermediateField in
/-- Let `L` be finite and purely inseparable over `K`, and `R` a regular `K`-algebra. If, for every
intermediate field `M`, derivations of `M ⊗ R` map the elements of `M` that are not `p`-th powers to
units, `L ⊗ R` is regular. -/
private theorem isRegularRing_tensorProduct_of_exists_derivation
    {K L R : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] [IsPurelyInseparable K L]
    [CommRing R] [Algebra K R] [IsRegularRing R]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (hD : ∀ (M : IntermediateField K L) (f : M), (¬ ∃ y : M, f = y ^ p) →
      ∃ D : Derivation ℤ (M ⊗[K] R) (M ⊗[K] R), IsUnit (D (f ⊗ₜ[K] 1))) :
    IsRegularRing (L ⊗[K] R) := by
  have h : ∀ M : IntermediateField K L, IsRegularRing (M ⊗[K] R) := by
    apply IntermediateField.induction_on_adjoin
    · exact IsRegularRing.of_ringEquiv
        ((Algebra.TensorProduct.lid K R).symm.trans
          (Algebra.TensorProduct.congr (IntermediateField.botEquiv K L).symm
            (AlgEquiv.refl : R ≃ₐ[K] R))).toRingEquiv
    · intro M x hM
      let : CommRing (M ⊗[K] R) := inferInstance
      let : Algebra M (M ⊗[K] R) := Algebra.TensorProduct.leftAlgebra
      have : IsRegularRing (M ⊗[K] R) := hM
      have : IsRegularRing ((M ⊗[K] R) ⊗[M] M⟮x⟯) :=
        isRegularRing_tensorProduct_adjoin_of_exists_derivation
          (K := M) (L := L) (R := M ⊗[K] R) p (hD M) x
      have : IsRegularRing (M⟮x⟯ ⊗[M] (M ⊗[K] R)) :=
        IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm M (M ⊗[K] R) M⟮x⟯).toRingEquiv
      exact IsRegularRing.of_ringEquiv
        (Algebra.TensorProduct.cancelBaseChange K M M M⟮x⟯ R).toRingEquiv
  have := h ⊤
  exact IsRegularRing.of_ringEquiv
    (Algebra.TensorProduct.congr (IntermediateField.topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L)
      (AlgEquiv.refl : R ≃ₐ[K] R)).toRingEquiv

/-- Such derivations pass along isomorphisms of rings. -/
private theorem exists_derivation_isUnit_of_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (x : R)
    (h : ∃ D : Derivation ℤ R R, IsUnit (D x)) :
    ∃ D : Derivation ℤ S S, IsUnit (D (e x)) := by
  obtain ⟨D, hD⟩ := h
  let : Differential R := ⟨D⟩
  refine ⟨(Differential.equiv e.symm).deriv, ?_⟩
  change IsUnit (e (D (e.symm (e x))))
  rw [e.symm_apply_apply]
  exact hD.map e

/-- Let `A` be a complete local domain, and `B` regular, complete and formally smooth over `A`. Then
the generic fibre is geometrically regular. -/
private theorem isGeometricallyRegular_genericFiber_of_formallySmoothNAdic
    {A K : Type u} {B : Type v}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsRegularRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Algebra A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} (algebraMap A B) (maximalIdeal B)) :
    Algebra.IsGeometricallyRegular K (K ⊗[A] B) := by
  have : IsRegularRing (K ⊗[A] B) := isRegularRing_tensorProduct_fractionRing K
  obtain hzero | ⟨p, hp, hchar⟩ := CharP.exists' K
  · have := hzero
    exact DCAG.GRing.isGeometricallyRegular_of_perfectField _ _
  constructor
  apply (Algebra.forall_isRegularRing_tensorProduct_essFiniteType_iff_finite_isPurelyInseparable
    K (K ⊗[A] B)).mpr
  intro L _ _ _ _
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  apply isRegularRing_tensorProduct_of_exists_derivation (K := K) (L := L) p
  intro M f hf
  let : Algebra A M := ((algebraMap K M).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K M := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨D, hD⟩ := exists_derivation_isUnit_tensorProduct_of_not_pow
    (A := A) (K := K) (M := M) p hfs f hf
  let e : (B ⊗[A] M) ≃+* (M ⊗[K] (K ⊗[A] B)) :=
    (Algebra.TensorProduct.comm A B M).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange A K K M B).symm.toRingEquiv
  exact exists_derivation_isUnit_of_ringEquiv
    (R := B ⊗[A] M) (S := M ⊗[K] (K ⊗[A] B)) e (1 ⊗ₜ[A] f) ⟨D, hD⟩

/-! ### Reduction to a regular base -/

/-- A finite local algebra over a complete Noetherian local ring is complete. -/
private theorem isAdicComplete_maximalIdeal_of_finite
    {R S : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R]
    [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S] :
    IsAdicComplete (maximalIdeal S) S := by
  let J := (maximalIdeal R).map (algebraMap R S)
  have hcomp : IsAdicComplete J S := isAdicComplete_map_maximalIdeal_of_finite
  have hJ : J ≤ maximalIdeal S :=
    (IsAdicComplete.le_jacobson_bot J).trans
      (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top))
  have : IsArtinianRing (S ⧸ J) := by
    have : Module.Finite R (S ⧸ J) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ R J).toLinearMap
        (Ideal.Quotient.mkₐ_surjective R J)
    let : Algebra (R ⧸ maximalIdeal R) (S ⧸ J) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    have : IsScalarTower R (R ⧸ maximalIdeal R) (S ⧸ J) := inferInstance
    have : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ J) :=
      Module.Finite.of_restrictScalars_finite R _ _
    let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
    exact IsArtinianRing.of_finite (R ⧸ maximalIdeal R) (S ⧸ J)
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hJ)
  have : IsLocalRing (S ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hjac : (⊥ : Ideal (S ⧸ J)).jacobson = (maximalIdeal S).map (Ideal.Quotient.mk J) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := S ⧸ J)
  rw [hjac, ← Ideal.map_pow] at hN
  have hpow : maximalIdeal S ^ N ≤ J := by
    simpa only [Ideal.mk_ker] using (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk J)).mp hN
  exact (isAdicComplete_iff_of_pow_le J (maximalIdeal S) (c := 1) (d := N + 1)
    (by lia) (by lia) (by simpa using hJ)
    ((Ideal.pow_le_pow_right (Nat.le_succ N)).trans hpow) S).mp hcomp

/-- An isomorphism of residue fields is purely inseparable. -/
private theorem isPurelyInseparable_residueField_of_bijective
    {R A : Type*} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
    (f : R →+* A) [IsLocalHom f] (hres : Function.Bijective (ResidueField.map f)) :
    @IsPurelyInseparable (ResidueField R) (ResidueField A) _ _ (ResidueField.map f).toAlgebra := by
  let : Algebra (ResidueField R) (ResidueField A) := (ResidueField.map f).toAlgebra
  exact (AlgEquiv.ofBijective (Algebra.ofId (ResidueField R) (ResidueField A))
    hres).isPurelyInseparable

/-- Let `A` be finite over `R` with the same residue field, and `C` complete. Then `C ⊗ A` is
complete for the image of the maximal ideal of `A`. -/
private theorem isAdicComplete_tensorProduct_of_finite
    {R A C : Type*} [CommRing R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [Algebra R A] [Module.Finite R A]
    [IsLocalHom (algebraMap R A)]
    [CommRing C] [IsNoetherianRing C] [IsLocalRing C]
    [IsAdicComplete (maximalIdeal C) C] [Algebra R C]
    [IsLocalHom (algebraMap R C)]
    (hres : Function.Bijective (ResidueField.map (algebraMap R A))) :
    IsAdicComplete ((maximalIdeal A).map
      (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := A)).toRingHom)
      (C ⊗[R] A) := by
  obtain ⟨hloc, hleft, hright⟩ := isLocalRing_tensorProduct_of_isIntegral R C A
    (Or.inl (isPurelyInseparable_residueField_of_bijective _ hres))
  have : IsNoetherianRing (C ⊗[R] A) := IsNoetherianRing.of_finite C (C ⊗[R] A)
  have hc : IsAdicComplete (maximalIdeal (C ⊗[R] A)) (C ⊗[R] A) :=
    isAdicComplete_maximalIdeal_of_finite (R := C)
  exact isAdicComplete_of_le_of_fg_of_isAdicComplete
    (Ideal.map_le_iff_le_comap.mpr (fun x hx ↦ map_nonunit _ x hx)) hc
    (IsNoetherian.noetherian _)

/-- A formally smooth homomorphism of complete local rings is flat with a geometrically regular
special fibre. -/
private theorem flat_geometricallyRegular_of_formallySmoothNAdic
    {A : Type u} {B : Type v}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* B) [IsLocalHom f]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} f (maximalIdeal B)) :
    letI : Algebra A B := f.toAlgebra
    Module.Flat A B ∧ Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B) :=
  ((flat_geometricallyRegular_specialFiber_formallySmooth_tfae f).out 3 1).mp hfs

/-- Let `A` be a complete local domain and `B` complete and formally smooth over `A`. There are a
regular complete local domain `R` over which `A` is finite, and a regular `C` that is formally
smooth over `R`, with `C ⊗ A = B`. -/
private theorem exists_regularLocal_formallySmooth_tensorProduct
    {A : Type u} {B : Type v}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    (g : A →+* B) [IsLocalHom g]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} g (maximalIdeal B)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsRegularLocalRing R)
      (_ : IsAdicComplete (maximalIdeal R) R) (f : R →+* A)
      (_ : IsLocalHom f),
      Function.Injective f ∧ f.Finite ∧
      ∃ (C : Type (max u v)) (_ : CommRing C) (_ : IsRegularLocalRing C)
        (_ : IsAdicComplete (maximalIdeal C) C) (a : R →+* C)
        (_ : IsLocalHom a) (c : C →+* B),
        c.comp a = g.comp f ∧
        RingHom.FormallySmoothNAdic.{max u v} a (maximalIdeal C) ∧
        (letI : Algebra R A := f.toAlgebra
         letI : Algebra R C := a.toAlgebra
         ∃ t : C ⊗[R] A →+* B, Function.Bijective t ∧
           t.comp (Algebra.TensorProduct.includeRight
             (R := R) (A := C) (B := A)).toRingHom = g) := by
  obtain ⟨d, Λ, hΛ, hdomΛ, _, hreg, hcomp, f, hfinj, hfinite, hres⟩ :=
    IsLocalRing.exists_injective_finite_mvPowerSeries A
  let R := MvPowerSeries (Fin d) Λ
  have : IsDomain R := Function.Injective.isDomain f hfinj
  let : Algebra R A := f.toAlgebra
  have : Module.Finite R A := hfinite
  have hfint : f.IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have hflocal : IsLocalHom f := hfint.isLocalHom hfinj
  have hresbij : Function.Bijective (ResidueField.map f) := by
    refine ⟨(ResidueField.map f).injective, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := hres x
    exact ⟨residue R y, (ResidueField.map_residue f y).trans hy⟩
  let : Algebra A B := g.toAlgebra
  have hbar := ((flat_geometricallyRegular_specialFiber_formallySmooth_tfae g).out 3 2).1 hfs
  obtain ⟨C, hC, hnC, hlC, hcC, a, ha, c, hclocal, hcomm, hs, _, t, q,
      hnD, hlD, htC, htA, hqt, _, _, _, _, _, hqbij⟩ :=
    exists_completeLocal_formallySmooth_lift_with_baseChange f g hresbij hbar.2
  let : Algebra R C := a.toAlgebra
  obtain ⟨_, _⟩ := flat_geometricallyRegular_of_formallySmoothNAdic a hs
  have hCreg : IsRegularLocalRing C := isRegularLocalRing_of_flat_geometricallyRegular_specialFiber
    (A := R)
  refine ⟨R, inferInstance, inferInstance, hreg, hcomp, f, hflocal, hfinj, hfinite,
    C, hC, hCreg, hcC, a, ha, c, hcomm, hs, ?_⟩
  have hi : Function.Bijective (algebraMap (C ⊗[R] A)
      (AdicCompletion ((maximalIdeal A).map
        (Algebra.TensorProduct.includeRight (R := R) (A := C) (B := A)).toRingHom) (C ⊗[R] A))) :=
    AdicCompletion.of_bijective_iff.2 (isAdicComplete_tensorProduct_of_finite hresbij)
  exact ⟨t, hqt ▸ (hqbij (RingHom.flat_algebraMap_iff.2 hbar.1)).comp hi, htA⟩

/-- Let `A` be a complete local domain with fraction field `K`, and `B` complete and formally smooth
over `A`. Then the generic fibre is geometrically regular. See also [EGA, IV 7.5.4]. -/
private theorem isGeometricallyRegular_genericFiber_of_completeLocal
    {A K : Type u} {B : Type v}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Algebra A B]
    [IsLocalHom (algebraMap A B)]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} (algebraMap A B) (maximalIdeal B)) :
    Algebra.IsGeometricallyRegular K (K ⊗[A] B) := by
  obtain ⟨R, hR, hdR, hrR, hcR, f, hf, hinj, hfin,
    C, hC, hrC, hcC, a, ha, c, hcomm, hs, t, ht, htA⟩ :=
    exists_regularLocal_formallySmooth_tensorProduct (algebraMap A B) hfs
  let : Algebra R A := f.toAlgebra
  let : Algebra R C := a.toAlgebra
  have : Module.Finite R A := hfin
  let : Algebra R K := ((algebraMap A K).comp f).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
    ((IsFractionRing.injective A K).comp hinj)
  let K₀ := FractionRing R
  let : Algebra K₀ K := FractionRing.liftAlgebra R K
  have : IsScalarTower R K₀ K := FractionRing.isScalarTower_liftAlgebra R K
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have : Algebra.EssFiniteType R K := Algebra.EssFiniteType.comp R A K
  have : Algebra.EssFiniteType K₀ K := Algebra.EssFiniteType.of_comp R K₀ K
  have : IsRegularRing C := (IsLocalRing.isRegularRing_tfae.out 1 3).mp hrC
  have : Algebra.IsGeometricallyRegular K₀ (K₀ ⊗[R] C) :=
    isGeometricallyRegular_genericFiber_of_formallySmoothNAdic (A := R) hs
  let e : A ⊗[R] C ≃ₐ[A] B :=
    { __ := (Algebra.TensorProduct.comm R A C).toRingEquiv.trans (RingEquiv.ofBijective t ht)
      commutes' := RingHom.congr_fun htA }
  have :=
    DCAG.GeometricallyRegular.SeparableBase.isGeometricallyRegular_tensorProduct K₀ K (K₀ ⊗[R] C)
  exact .of_algEquiv ((Algebra.TensorProduct.cancelBaseChange R K₀ K K C).trans
    ((Algebra.TensorProduct.cancelBaseChange R A K K C).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl e)))

/-! ### Regularity of formally smooth homomorphisms -/

/-- The fibre of `B` at a prime ideal `p` is the generic fibre of `B ⊗ A ⧸ p` over `A ⧸ p`. -/
private theorem isGeometricallyRegular_fiber_of_quotient {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] (p : Ideal A) [p.IsPrime]
    (h : letI := Algebra.TensorProduct.rightAlgebra (R := A) (A := B) (B := A ⧸ p)
      Algebra.IsGeometricallyRegular p.ResidueField (p.ResidueField ⊗[A ⧸ p] (B ⊗[A] (A ⧸ p)))) :
    Algebra.IsGeometricallyRegular p.ResidueField (p.Fiber B) := by
  let := Algebra.TensorProduct.rightAlgebra (R := A) (A := B) (B := A ⧸ p)
  let e : B ⊗[A] (A ⧸ p) ≃ₐ[A ⧸ p] (A ⧸ p) ⊗[A] B :=
    { __ := (Algebra.TensorProduct.comm A B (A ⧸ p)).toRingEquiv
      commutes' := fun _ ↦ rfl }
  exact .of_algEquiv ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
    (Algebra.TensorProduct.cancelBaseChange A (A ⧸ p) p.ResidueField p.ResidueField B))

/-- A local homomorphism of complete Noetherian local rings that is formally smooth is regular. -/
private theorem isRegularRingHom_of_formallySmoothNAdic
    {A : Type u} {B : Type v}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Algebra A B]
    [IsLocalHom (algebraMap A B)]
    (hfs : RingHom.FormallySmoothNAdic.{max u v} (algebraMap A B) (maximalIdeal B)) :
    RingHom.IsRegular (algebraMap A B) := by
  apply RingHom.isRegular_algebraMap_iff.mpr
  refine ⟨(flat_geometricallyRegular_of_formallySmoothNAdic (algebraMap A B) hfs).1, fun p hp ↦ ?_⟩
  let A' := A ⧸ p
  have : IsLocalRing A' := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal A') A' := isAdicComplete_maximalIdeal_of_finite (R := A)
  have : IsLocalHom (algebraMap A A') :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hres : Function.Bijective (ResidueField.map (algebraMap A A')) := by
    refine ⟨(ResidueField.map (algebraMap A A')).injective, fun x ↦ ?_⟩
    obtain ⟨y, rfl⟩ := residue_surjective x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨residue A z, ResidueField.map_residue _ z⟩
  obtain ⟨hloc, hleft, hright⟩ := isLocalRing_tensorProduct_of_isIntegral A B A'
    (Or.inl (isPurelyInseparable_residueField_of_bijective _ hres))
  let T := B ⊗[A] A'
  let : Algebra A' T := Algebra.TensorProduct.rightAlgebra
  have : IsNoetherianRing T := IsNoetherianRing.of_finite B T
  have : IsAdicComplete (maximalIdeal T) T := isAdicComplete_maximalIdeal_of_finite (R := B)
  have hsur : Function.Surjective (algebraMap B T) :=
    Algebra.TensorProduct.includeLeft_surjective (R := A) (T := A') B B
      Ideal.Quotient.mk_surjective
  have hs : RingHom.FormallySmoothNAdic.{max u v} (algebraMap A' T) (maximalIdeal T) := by
    have hs := RingHom.FormallySmoothNAdic.baseChange (R' := A') (maximalIdeal B) hfs
    change RingHom.FormallySmoothNAdic.{max u v} (algebraMap A' T)
      ((maximalIdeal B).map (algebraMap B T)) at hs
    rwa [IsLocalRing.map_maximalIdeal_of_surjective _ hsur] at hs
  have hfiber := isGeometricallyRegular_fiber_of_quotient p
    (isGeometricallyRegular_genericFiber_of_completeLocal (A := A') hs)
  exact ⟨hfiber.isNoetherianRing, hfiber⟩

/-- Let `f : A → B` be a local homomorphism of Noetherian complete local rings, let `k` be the
residue field of `A`, and `B̄ = k ⊗ B`.  Equivalent are:

1. `f` is regular;
2. `f` is flat, and `B̄` is geometrically regular over `k`;
3. `f` is flat, and `B̄` is formally smooth over `k` for the topology of the maximal ideal;
4. `f` is formally smooth for the topology of the maximal ideal.

See also [EGA, 0 19.7.1], [EGA, 0 19.0.2], [EGA, IV 7.5.3] and [SGA, 1 III 1.7]. -/
@[stacks 07PM, ega "IV 7.5.4" "(i)"]
theorem isRegularRingHom_tfae_of_isAdicComplete
    {A : Type u} {B : Type v}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* B) [IsLocalHom f] :
    letI : Algebra A B := f.toAlgebra
    let k := ResidueField A
    let Bbar := k ⊗[A] B
    List.TFAE [
      RingHom.IsRegular f,
      Module.Flat A B ∧ Algebra.IsGeometricallyRegular k Bbar,
      Module.Flat A B ∧
        RingHom.FormallySmoothNAdic.{max u v}
          (algebraMap k Bbar) (maximalIdeal Bbar),
      RingHom.FormallySmoothNAdic.{max u v} f (maximalIdeal B)] := by
  let : Algebra A B := f.toAlgebra
  have h := flat_geometricallyRegular_specialFiber_formallySmooth_tfae f
  tfae_have 1 → 2 := flat_geometricallyRegular_specialFiber_of_isRegularRingHom
  tfae_have 2 ↔ 3 := h.out 1 2
  tfae_have 3 ↔ 4 := h.out 2 3
  tfae_have 4 → 1 := isRegularRingHom_of_formallySmoothNAdic
  tfae_finish

/-- A Noetherian local ring and its completion have the same quotients by the powers of the maximal
ideals. -/
private theorem bijectiveModPow_maximalIdeal (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : InfinitesimalLifting.BijectiveModPow
      (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) (maximalIdeal _) := by
  rw [AdicCompletion.maximalIdeal_eq_map]
  exact InfinitesimalLifting.bijectiveModPow_adicCompletion _
    (maximalIdeal R).fg_of_isNoetherianRing

/-- Let the completion of `A` be regular over `A`. A local homomorphism `A → B` of Noetherian local
rings that is formally smooth is regular. -/
private theorem isRegularRingHom_of_isRegularRingHom_adicCompletion {A : Type u} {B : Type v}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hA : RingHom.IsRegular (algebraMap A (AdicCompletion (maximalIdeal A) A)))
    (hf : RingHom.FormallySmoothNAdic.{max u v} f (maximalIdeal B)) : RingHom.IsRegular f := by
  let A' := AdicCompletion (maximalIdeal A) A
  let B' := AdicCompletion (maximalIdeal B) B
  let f' : A' →+* B' := adicCompletionMap f _ _ (map_maximalIdeal_le f)
  have hf' : f'.comp (algebraMap A A') = (algebraMap B B').comp f :=
    adicCompletionMap_comp_algebraMap f _ _ _
  have hle : (maximalIdeal A').map f' ≤ maximalIdeal B' := by
    rw [AdicCompletion.maximalIdeal_eq_map, AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hf',
      ← Ideal.map_map]
    exact Ideal.map_mono (map_maximalIdeal_le f)
  have : IsLocalHom f' := ((local_hom_TFAE f').out 3 1).1 hle
  have hs : RingHom.FormallySmoothNAdic.{max u v} f' (maximalIdeal B') := by
    refine (bijectiveModPow_maximalIdeal A).formallySmoothNAdic_of_comp hle ?_
    exact hf' ▸ (bijectiveModPow_maximalIdeal B).formallySmoothNAdic hf
  have h' : RingHom.IsRegular f' :=
    ((isRegularRingHom_tfae_of_isAdicComplete f').out 4 1).1 hs
  have hc : RingHom.IsRegular ((algebraMap B B').comp f) := by
    rw [← hf']
    refine RingHom.IsRegular.comp _ _ hA h' fun p _ ↦ ?_
    let : Algebra A B' := (f'.comp (algebraMap A A')).toAlgebra
    exact DCAG.Flatness.NormalFibreAscent.isNoetherianRing_fiber p
  have hB : Module.FaithfullyFlat B B' := AdicCompletion.faithfullyFlat_of_le_ringJacobson
    (maximalIdeal B) (by rw [ringJacobson_eq_maximalIdeal])
  exact RingHom.isRegular_of_comp_of_flat_of_surjectiveOnSpec f (algebraMap B B') hc
    (RingHom.flat_algebraMap_iff.2 hB.toFlat) PrimeSpectrum.comap_surjective_of_faithfullyFlat

/-- The equivalences of `isRegularRingHom_tfae_of_isAdicComplete` hold for Noetherian local rings
`A` and `B` if the completion of `A` is regular over `A`. See also [EGA, IV 7.5.3] and [SGA, 1 III
1.3]. -/
@[stacks 0H7U, ega "0 19.0.2" "I, A→A^∧ regular", ega "0 19.7.1" "A → A^ regular",
  ega "IV 7.5.4" "(i)"]
theorem isRegularRingHom_tfae_of_isRegularRingHom_adicCompletion
    {A : Type u} {B : Type v}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (f : A →+* B) [IsLocalHom f]
    (hA : RingHom.IsRegular (algebraMap A (AdicCompletion (maximalIdeal A) A))) :
    letI : Algebra A B := f.toAlgebra
    let k := ResidueField A
    let Bbar := k ⊗[A] B
    List.TFAE [
      RingHom.IsRegular f,
      Module.Flat A B ∧ Algebra.IsGeometricallyRegular k Bbar,
      Module.Flat A B ∧
        RingHom.FormallySmoothNAdic.{max u v}
          (algebraMap k Bbar) (maximalIdeal Bbar),
      RingHom.FormallySmoothNAdic.{max u v} f (maximalIdeal B)] := by
  let : Algebra A B := f.toAlgebra
  have h := flat_geometricallyRegular_specialFiber_formallySmooth_tfae f
  tfae_have 1 → 2 := flat_geometricallyRegular_specialFiber_of_isRegularRingHom
  tfae_have 2 ↔ 3 := h.out 1 2
  tfae_have 3 ↔ 4 := h.out 2 3
  tfae_have 4 → 1 := isRegularRingHom_of_isRegularRingHom_adicCompletion f hA
  tfae_finish
