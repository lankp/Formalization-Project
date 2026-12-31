/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/PermanenceOfProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SetTheory.ENat.WithBotNatCast
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.MvPowerSeries.Ideal
public import Mathlib.RingTheory.LocalRing.LocalSubring
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Mathlib.RingTheory.LocalProperties.InjectiveDimension
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finset.Functor
public import Mathlib.Algebra.Module.Presentation.Tensor
public import Mathlib.Algebra.Module.Presentation.Finite
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Flat.AdicFiltration
public import Preliminaries.CommutativeAlgebra.Flat.QuotientMap
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.Tags.StacksAttribute

/-!
# Permanence of local properties under adic completion

## References

* [Stacks Project, Tag 07NV](https://stacks.math.columbia.edu/tag/07NV)
* [Stacks Project, Tag 07NW](https://stacks.math.columbia.edu/tag/07NW)
* [Stacks Project, Tag 07NX](https://stacks.math.columbia.edu/tag/07NX)
* [Stacks Project, Tag 07NY](https://stacks.math.columbia.edu/tag/07NY)
* [Stacks Project, Tag 0AP1](https://stacks.math.columbia.edu/tag/0AP1)
* [Stacks Project, Tag 07NZ](https://stacks.math.columbia.edu/tag/07NZ)
* [Stacks Project, Tag 0FIZ](https://stacks.math.columbia.edu/tag/0FIZ)
* [Stacks Project, Tag 0C23](https://stacks.math.columbia.edu/tag/0C23)
* [Stacks Project, Tag 0C4G](https://stacks.math.columbia.edu/tag/0C4G)
* [Stacks Project, Tag 0AGX](https://stacks.math.columbia.edu/tag/0AGX)
-/

@[expose] public section

section
open DCAG.Flatness.NilpotentFibreCriterion

/-! ### Dimension -/

section

section

open IsLocalRing

/-- Stacks 07NV. A Noetherian local ring and its completion at the maximal ideal have the
same Krull dimension. See also [EGA, IV 7.3.19]. -/
@[stacks 07NV]
theorem ringKrullDim_adicCompletion_maximalIdeal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    ringKrullDim A = ringKrullDim (AdicCompletion (maximalIdeal A) A) := by
  let B := AdicCompletion (maximalIdeal A) A
  have hnoeth : IsNoetherianRing B := by infer_instance
  have hgd : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat
  have hlo : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(maximalIdeal_comap (algebraMap A B)).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal A) (maximalIdeal B)
  have hm : maximalIdeal B = (maximalIdeal A).map (algebraMap A B) := by
    dsimp [B]
    exact AdicCompletion.maximalIdeal_eq_map
  have : Nontrivial (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.mpr (hm ▸ (maximalIdeal.isMaximal B).ne_top)
  have hf : (maximalIdeal B).map
      (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) = ⊥ := by
    rw [hm]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by simp)
  have hdim : (maximalIdeal B).height = (maximalIdeal A).height := by
    rw [hf] at h
    simpa using h
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A),
    ← maximalIdeal_height_eq_ringKrullDim (R := B)]
  exact_mod_cast hdim.symm

end

end

/-! ### Regularity -/

section

section

/-- Stacks 07NY. A Noetherian local ring is regular if and only if its completion at the
maximal ideal is regular. See also [EGA, 0 17.3.8.1]. -/
@[stacks 07NY, ega "0 17.1.5"]
theorem isRegularLocalRing_iff_adicCompletion_maximalIdeal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    IsRegularLocalRing A ↔
      IsRegularLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) := by
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff,
    AdicCompletion.spanFinrank_maximalIdeal_eq,
    ← ringKrullDim_adicCompletion_maximalIdeal]

end

end

/-! ### Discrete valuation rings -/

section

section

/-- Stacks 0AP1. A Noetherian local ring is a discrete valuation ring if and only if its
completion at the maximal ideal is a discrete valuation ring. -/
@[stacks 0AP1]
theorem isDiscreteValuationRing_iff_adicCompletion_maximalIdeal {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    (∃ _ : IsDomain A, IsDiscreteValuationRing A) ↔
      ∃ _ : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal A) A),
        IsDiscreteValuationRing (AdicCompletion (IsLocalRing.maximalIdeal A) A) := by
  let B := AdicCompletion (IsLocalRing.maximalIdeal A) A
  calc
    (∃ _ : IsDomain A, IsDiscreteValuationRing A) ↔
        IsRegularLocalRing A ∧ ringKrullDim A = 1 :=
      (isDiscreteValuationRing_tfae A).out 1 3
    _ ↔ IsRegularLocalRing B ∧ ringKrullDim B = 1 := by
      apply and_congr
      · exact isRegularLocalRing_iff_adicCompletion_maximalIdeal
      · rw [ringKrullDim_adicCompletion_maximalIdeal]
    _ ↔ (∃ _ : IsDomain B, IsDiscreteValuationRing B) :=
      (isDiscreteValuationRing_tfae B).out 3 1

end

end

/-! ### Flat homomorphisms -/

section

section

end

section

section

open TensorProduct

universe u v w

open AlgebraTensorModule

/-- The completion of a Noetherian local ring at its maximal ideal is faithfully flat. See also
[SGA, 3 VIIB 5.5.2]. -/
private lemma faithfullyFlat_completion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    Module.FaithfullyFlat R (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

private theorem flat_quotientMap_iff_flat_quotient {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) :
    (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map).Flat ↔
      Module.Flat (R ⧸ I) (S ⧸ (I • (⊤ : Submodule R S))) := by
  let e₀ := TensorProduct.quotTensorEquivQuotSMul S I
  let e : ((R ⧸ I) ⊗[R] S) ≃ₗ[R ⧸ I] (S ⧸ (I • (⊤ : Submodule R S))) :=
    { e₀ with
      map_smul' := by
        rintro ⟨r⟩ x
        exact e₀.map_smul r x }
  change (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S))).Flat ↔ _
  rw [RingHom.flat_algebraMap_iff]
  exact (Module.Flat.equiv_iff
    ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv.trans e))

/-- For a Noetherian local ring `R` with maximal ideal `𝔪`, the kernel of the evaluation of the
`𝔪`-adic completion of `R` onto `R ⧸ 𝔪 ^ n` is the `n`-th power of the maximal ideal of the
completion. -/
lemma AdicCompletion.ker_evalₐ_eq_pow_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n).toRingHom =
      IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal R) R) ^ n := by
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
  ext x
  rw [RingHom.mem_ker]
  change AdicCompletion.evalₐ (IsLocalRing.maximalIdeal R) n x = 0 ↔ _
  rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval
      (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing]
  have heq : IsLocalRing.maximalIdeal R ^ n * ⊤ = IsLocalRing.maximalIdeal R ^ n := by simp
  have hinj : Function.Injective (Ideal.Quotient.factor (le_of_eq heq)) := by
    simpa [RingHom.injective_iff_ker_eq_bot, Ideal.Quotient.factor_ker] using
      Ideal.map_mk_eq_bot_of_le (le_of_eq heq.symm)
  simpa [← AdicCompletion.factor_eval_eq_evalₐ] using map_eq_zero_iff _ hinj

/-- For a Noetherian local ring `R` with maximal ideal `𝔪`, the quotient of the `𝔪`-adic
completion of `R` by the `n`-th power of its maximal ideal is isomorphic to `R ⧸ 𝔪 ^ n`. -/
noncomputable def AdicCompletion.quotientEquiv (R : Type*) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (n : ℕ) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R ⧸
        IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal R) R) ^ n ≃+*
      R ⧸ IsLocalRing.maximalIdeal R ^ n :=
  Ideal.quotEquivOfEq (AdicCompletion.ker_evalₐ_eq_pow_maximalIdeal R n).symm |>.trans
    (RingHom.quotientKerEquivOfSurjective (AdicCompletion.surjective_evalₐ _ n))

/-- `AdicCompletion.quotientEquiv` sends the class of the image of `r : R` in the completion to the
class of `r`. -/
lemma AdicCompletion.quotientEquiv_mk (R : Type*) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (n : ℕ) (r : R) :
    AdicCompletion.quotientEquiv R n
        (Ideal.Quotient.mk _ (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R) r)) =
      Ideal.Quotient.mk _ r := by
  change AdicCompletion.quotientEquiv R n
      (Ideal.Quotient.mk _ (AdicCompletion.of (IsLocalRing.maximalIdeal R) R r)) = _
  simp only [AdicCompletion.quotientEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  change AdicCompletion.evalₐ _ n (AdicCompletion.of _ R r) = _
  exact AdicCompletion.evalₐ_of _ n r

private theorem isLocalization_atMaximal (R : Type u) [CommRing R] [IsLocalRing R] :
    IsLocalization.AtPrime R (IsLocalRing.maximalIdeal R) :=
  IsLocalization.self fun _ hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx

/-- A ring map from the completion of a Noetherian local ring `A` that is flat over `A` is flat
modulo the powers of the maximal ideal. -/
private theorem flat_quotientMap_of_flat_comp_algebraMap {A : Type u} {C : Type v} [CommRing A]
    [CommRing C] [IsLocalRing A] [IsNoetherianRing A]
    (φ : AdicCompletion (IsLocalRing.maximalIdeal A) A →+* C) (hφ : (φ.comp (algebraMap A _)).Flat)
    (n : ℕ) :
    (Ideal.quotientMap ((IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A) ^
      n).map φ) φ Ideal.le_comap_map).Flat := by
  have hK : (IsLocalRing.maximalIdeal A ^ n).map (φ.comp (algebraMap A _)) =
      (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A) ^ n).map φ := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, Ideal.map_map]
  let e := (AdicCompletion.quotientEquiv A n).symm
  have he : (Ideal.quotientMap _ φ Ideal.le_comap_map).comp e.toRingHom =
      (Ideal.quotEquivOfEq hK).toRingHom.comp
        (Ideal.quotientMap _ (φ.comp (algebraMap A _)) Ideal.le_comap_map) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun a ↦ ?_)
    have ha : e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A _ a) :=
      (RingEquiv.symm_apply_eq _).mpr (AdicCompletion.quotientEquiv_mk A n a).symm
    exact congrArg (Ideal.quotientMap _ φ Ideal.le_comap_map) ha
  refine (RingHom.Flat.comp_iff_of_bijective_right (g := e.toRingHom) e.bijective).mp ?_
  rw [he]
  exact (RingHom.flat_quotientMap _ hφ _).comp (.of_bijective (Ideal.quotEquivOfEq hK).bijective)

/-- The map of completions is local. -/
private theorem map_maximalIdeal_adicCompletion_le {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    {f : A →+* B} [IsLocalHom f]
    {fc : (AdicCompletion (IsLocalRing.maximalIdeal A) A) →+* (AdicCompletion
      (IsLocalRing.maximalIdeal B) B)}
    (hcomm : fc.comp (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)) = (algebraMap
      B (AdicCompletion (IsLocalRing.maximalIdeal B) B)).comp f) :
    (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A)).map fc
      ≤ IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal B) B) := by
  rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hcomm,
    ← Ideal.map_map, AdicCompletion.maximalIdeal_eq_map]
  exact Ideal.map_mono (IsLocalRing.map_maximalIdeal_le f)

/-- Stacks 0C4G. A local homomorphism of Noetherian local rings is flat if and only if the
induced homomorphism between their completions at the maximal ideals is flat. See also
[SGA, 3 VIIB 1.3.4]. -/
@[stacks 0C4G]
theorem adicCompletionMap_flat_iff {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] (f : A →+* B) [IsLocalHom f] :
    (adicCompletionMap f (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)
      (IsLocalRing.map_maximalIdeal_le f)).Flat ↔ f.Flat := by
  let Ac := AdicCompletion (IsLocalRing.maximalIdeal A) A
  let Bc := AdicCompletion (IsLocalRing.maximalIdeal B) B
  let fc : Ac →+* Bc := adicCompletionMap f _ _ (IsLocalRing.map_maximalIdeal_le f)
  have hcomm : fc.comp (algebraMap A Ac) = (algebraMap B Bc).comp f :=
    adicCompletionMap_comp_algebraMap f _ _ _
  constructor
  · intro hfc
    let : Algebra A B := f.toAlgebra
    let : Algebra A Bc := ((algebraMap B Bc).comp f).toAlgebra
    have : IsScalarTower A B Bc := IsScalarTower.of_algebraMap_eq' rfl
    have : Module.Flat A Bc := RingHom.flat_algebraMap_iff.mp
      (hcomm ▸ RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance) hfc :
        ((algebraMap B Bc).comp f).Flat)
    have : Module.FaithfullyFlat B Bc := faithfullyFlat_completion B
    exact RingHom.flat_algebraMap_iff.mpr (flat_of_flat_of_faithfullyFlat Bc)
  · intro hf
    have hg : (fc.comp (algebraMap A Ac)).Flat := by
      rw [hcomm]
      exact hf.comp (RingHom.flat_algebraMap_iff.mpr
        (AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal B)))
    let : Algebra Ac Bc := fc.toAlgebra
    have : IsLocalization.AtPrime Bc (IsLocalRing.maximalIdeal Bc) := isLocalization_atMaximal Bc
    have : IsLocalizedModule (IsLocalRing.maximalIdeal Bc).primeCompl
        (LinearMap.id : Bc →ₗ[Bc] Bc) :=
      isLocalizedModule_id _ _ Bc
    exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_flat_quotient_pow
      (IsLocalRing.maximalIdeal Ac) Bc
      (fun n ↦ (flat_quotientMap_iff_flat_quotient _).mp
        (flat_quotientMap_of_flat_comp_algebraMap fc hg (n + 1)))
      (IsLocalRing.maximalIdeal Bc) (map_maximalIdeal_adicCompletion_le hcomm) Bc LinearMap.id)

end

end

end

/-! ### Flat local homomorphisms that induce an isomorphism of completions -/

section

section

open CategoryTheory IsLocalRing AdicCompletion

universe u v

/-- A flat module has vanishing first Tor. -/
private theorem isZero_tor_ulift_of_flat {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] {I : Ideal A} :
    Limits.IsZero
      (((Tor (ModuleCat.{max u v} (ULift.{v} A)) 1).obj
      (ModuleCat.of (ULift.{v} A) (ULift.{u} B))).obj
      (ModuleCat.of (ULift.{v} A) (ULift.{v} (A ⧸ I)))) := by
  let : Module.Flat (ULift.{v} A) (ULift.{u} B) := by
    rw [Module.Flat.ulift_left_iff, Module.Flat.ulift_right_iff]
    exact ‹Module.Flat A B›
  exact torIsoTor'.tor_flat_isZero (R := ULift.{v} A)
    (ModuleCat.of (ULift.{v} A) (ULift.{u} B))
    (ModuleCat.of (ULift.{v} A) (ULift.{v} (A ⧸ I))) 0

/-- If the residue fields agree, then the residue field of `B` is finite over `A`. -/
private theorem finite_residueField_of_bijective {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (hres : Function.Bijective (ResidueField.map (algebraMap A B))) :
    Module.Finite A (ResidueField B) := by
  apply Module.Finite.of_surjective (Algebra.linearMap A _)
  intro y
  obtain ⟨x, hx⟩ := hres.surjective y
  obtain ⟨a, rfl⟩ := residue_surjective x
  refine ⟨a, ?_⟩
  change residue B (algebraMap A B a) = _
  simpa only [IsLocalRing.ResidueField.map_residue] using hx

/-- If the residue fields agree, then each element of the completion of `B` is congruent to an
element of `A` modulo the kernel of the evaluation in degree one. -/
private theorem exists_algebraMap_sub_mem_ker_evalOneₐ {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (hres : Function.Bijective (ResidueField.map (algebraMap A B))) {J : Ideal B}
    (hJ : J = maximalIdeal B) (y : AdicCompletion J B) :
    ∃ a : A, algebraMap B _ (algebraMap A B a) - y ∈
      RingHom.ker (AdicCompletion.evalOneₐ J).toRingHom := by
  subst hJ
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ _ y)
  obtain ⟨x, hx⟩ := hres.surjective (residue B b)
  obtain ⟨a, rfl⟩ := residue_surjective x
  refine ⟨a, ?_⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun (AdicCompletion.evalOneₐ_comp_algebraMap_eq_mk _) _).trans
    (hx.trans hb)

/-- The comparison of the `I`-adic completion of `B` as an `A`-module with its completion as a ring
is linear over the completion of `A`. -/
private theorem adicCompletionLinearEquivMap_smul {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] (I : Ideal A) (x : AdicCompletion I A) (y : AdicCompletion I B) :
    adicCompletionLinearEquivMap I B (x • y) =
      completionMap (B := B) I x * adicCompletionLinearEquivMap I B y := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule A A)) (x.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule A B)) (y.val n)
  have hL : (x • y).val n = Submodule.Quotient.mk (algebraMap A B a * b) := by
    rw [AdicCompletion.smul_eval, ← ha, ← hb]
    exact congrArg Submodule.Quotient.mk (Algebra.smul_def a b)
  rw [adicCompletionLinearEquivMap_val, hL, quotEquivMapPow_mk, AdicCompletion.val_mul,
    val_completionMap I n x a ha.symm, adicCompletionLinearEquivMap_val, ← hb, quotEquivMapPow_mk]
  simp

/-- The maximal ideal of the completion of `A` generates the kernel of the evaluation in degree one
of the completion of `B`. -/
private theorem map_maximalIdeal_completionMap {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [Algebra A B] (hfg : (maximalIdeal A).FG)
    [IsLocalRing (AdicCompletion (maximalIdeal A) A)] :
    (maximalIdeal (AdicCompletion (maximalIdeal A) A)).map
        (completionMap (B := B) (maximalIdeal A)).toRingHom =
      RingHom.ker (AdicCompletion.evalOneₐ ((maximalIdeal A).map (algebraMap A B))).toRingHom := by
  have hc : (completionMap (B := B) (maximalIdeal A)).toRingHom.comp (algebraMap A _) =
      (algebraMap B _).comp (algebraMap A B) :=
    RingHom.ext (completionMap_algebraMap (B := B) (maximalIdeal A))
  rw [AdicCompletion.maximalIdeal_eq_map_of_fg hfg, Ideal.map_map, hc, ← Ideal.map_map]
  exact (AdicCompletion.ker_evalOneₐ_eq_map _ (hfg.map _)).symm

/-- If `A → B` is flat, `𝔪_A B = 𝔪_B` and the residue fields agree, then the map of completions is
bijective. -/
private theorem bijective_completionMap {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hfg : (maximalIdeal A).FG) (hmax : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : Function.Bijective (ResidueField.map (algebraMap A B))) :
    Function.Bijective (completionMap (B := B) (maximalIdeal A)) := by
  let I := maximalIdeal A
  have : Module.Finite A (B ⧸ I.map (algebraMap A B)) :=
    hmax ▸ finite_residueField_of_bijective hres
  obtain ⟨-, hfinite⟩ := AdicCompletion.nonempty_algEquiv_map_and_finite (R := A) (S := B) hfg
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  obtain ⟨-, hflat⟩ := AdicCompletion.isNoetherianRing_and_flat_of_flat_quotient
    I hfg inferInstance (inferInstance : Module.Flat (A ⧸ I) (B ⧸ I • (⊤ : Submodule A B)))
    isZero_tor_ulift_of_flat
  have : IsLocalRing (AdicCompletion I A) := AdicCompletion.isLocalRing_of_fg hfg
  let : Algebra (AdicCompletion I A) (AdicCompletion (I.map (algebraMap A B)) B) :=
    (completionMap (B := B) I).toRingHom.toAlgebra
  let E : AdicCompletion I B ≃ₗ[AdicCompletion I A] AdicCompletion (I.map (algebraMap A B)) B :=
    { __ := adicCompletionLinearEquivMap I B, map_smul' := adicCompletionLinearEquivMap_smul I }
  have := hfinite.equiv E
  have := Module.Flat.of_linearEquiv E.symm
  have := Module.free_of_flat_of_isLocalRing (R := AdicCompletion I A)
    (P := AdicCompletion (I.map (algebraMap A B)) B)
  have hker := map_maximalIdeal_completionMap (B := B) hfg
  refine Module.Free.bijective_algebraMap_of_finrank_eq_one ?_
  let : Field (AdicCompletion I A ⧸ maximalIdeal (AdicCompletion I A)) := Ideal.Quotient.field _
  rw [← IsLocalRing.finrank_quotient_map]
  refine Module.finrank_of_bijective_algebraMap ⟨?_, fun z ↦ ?_⟩
  · have : Nontrivial (B ⧸ I.map (algebraMap A B)) :=
      Ideal.Quotient.nontrivial_iff.mpr (hmax ▸ (maximalIdeal.isMaximal B).ne_top)
    have := Ideal.Quotient.nontrivial_iff.mpr (hker ▸ RingHom.ker_ne_top _)
    exact RingHom.injective _
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := exists_algebraMap_sub_mem_ker_evalOneₐ hres hmax y
    rw [← completionMap_algebraMap, ← hker] at ha
    exact ⟨Ideal.Quotient.mk _ (algebraMap A _ a), Ideal.Quotient.eq.mpr ha⟩

/-- Stacks 0AGX. A flat local homomorphism which identifies the maximal ideals and induces an
isomorphism of residue fields induces an isomorphism of adic completions. -/
@[stacks 0AGX]
theorem exists_adicCompletion_ringEquiv_of_flat
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hfg : (maximalIdeal A).FG)
    (hmax : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : Function.Bijective (ResidueField.map (algebraMap A B))) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B,
      ∀ a : A,
        e (algebraMap A (AdicCompletion (maximalIdeal A) A) a) =
          algebraMap B (AdicCompletion (maximalIdeal B) B) (algebraMap A B a) := by
  have : Module.Finite A (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
    rw [hmax]
    exact finite_residueField_of_bijective hres
  obtain ⟨⟨e⟩, -⟩ := AdicCompletion.nonempty_algEquiv_map_and_finite (R := A) (S := B) hfg
  refine ⟨(RingEquiv.ofBijective _ (bijective_completionMap hfg hmax hres)).trans
    e.symm.toRingEquiv, fun a ↦ ?_⟩
  exact (AlgEquiv.symm_apply_eq e).mpr
    ((completionMap_algebraMap (B := B) (maximalIdeal A) a).trans (e.commutes _).symm)

end

end

end

universe u v

namespace DCAG.AdicCompletion

/-- A ring map `f : A →+* B` with `f(I) ⊆ J` inducing bijections `A ⧸ I ^ n ≃ B ⧸ J ^ n` for all `n`
induces a bijection on the completions. -/
theorem adicCompletionMap_bijective_of_quotientMap_pow_bijective
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) (J : Ideal B)
    (hIJ : I.map f ≤ J)
    (h : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap (J ^ n) f (Ideal.map_le_iff_le_comap.mp
      ((Ideal.map_pow f I n).trans_le (Ideal.pow_right_mono hIJ n))))) :
    Function.Bijective (adicCompletionMap f I J hIJ) := by
  let e (n : ℕ) : A ⧸ I ^ n ≃+* B ⧸ J ^ n := RingEquiv.ofBijective _ (h n)
  have he {m n : ℕ} (hmn : m ≤ n) (x : A ⧸ I ^ n) :
      Ideal.Quotient.factorPow J hmn (e n x) = e m (Ideal.Quotient.factorPow I hmn x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have heval (n : ℕ) (x : AdicCompletion I A) :
      AdicCompletion.evalₐ J n (adicCompletionMap f I J hIJ x) = e n (AdicCompletion.evalₐ I n x) :=
    adicCompletionMap_evalₐ f I J hIJ n x
  refine ⟨fun x y hxy ↦ AdicCompletion.ext_evalₐ fun n ↦ (e n).injective ?_, fun y ↦ ?_⟩
  · rw [← heval, ← heval, hxy]
  · refine ⟨AdicCompletion.liftRingHom I
      (fun n ↦ (e n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom)
      (fun {m n} hmn ↦ RingHom.ext fun x ↦ (e m).injective ?_) y,
      AdicCompletion.ext_evalₐ fun n ↦ ?_⟩
    · change e m (Ideal.Quotient.factorPow I hmn ((e n).symm (AdicCompletion.evalₐ _ n x))) =
        e m ((e m).symm (AdicCompletion.evalₐ _ m x))
      rw [← he, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
        AdicCompletion.factorPow_evalₐ]
    · rw [heval, AdicCompletion.evalₐ_liftRingHom]
      exact (e n).apply_symm_apply _

/-- A ring map `f : A →+* B` inducing a bijection `A ⧸ I ^ n ≃ B ⧸ (I ^ n).map f` for every `n`
induces a bijection on the `I`-adic completions. -/
theorem adicCompletionMap_bijective_of_quotientMap_bijective
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A)
    (h : ∀ n : ℕ, Function.Bijective
      (Ideal.quotientMap ((I ^ n).map f) f Ideal.le_comap_map)) :
    Function.Bijective
      (adicCompletionMap f I (I.map f) le_rfl) := by
  refine adicCompletionMap_bijective_of_quotientMap_pow_bijective f I _ le_rfl fun n ↦ ?_
  have hq : (Ideal.quotEquivOfEq (Ideal.map_pow f I n)).toRingHom.comp
      (Ideal.quotientMap ((I ^ n).map f) f Ideal.le_comap_map) =
      Ideal.quotientMap ((I.map f) ^ n) f
        (Ideal.map_le_iff_le_comap.mp (Ideal.map_pow f I n).le) := by
    ext x
    rfl
  rw [← hq]
  exact (Ideal.quotEquivOfEq (Ideal.map_pow f I n)).bijective.comp (h n)

end DCAG.AdicCompletion
