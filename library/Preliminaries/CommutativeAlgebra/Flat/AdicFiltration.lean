/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/AdicFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.BaseChangeSquare
public import Preliminaries.CommutativeAlgebra.Flat.TensorProductFiniteness
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees

/-!
# Lifting flatness along the filtration by the powers of an ideal

Let `I` be an ideal of `R` and let `M` be an `R`-module.

* If `M/IM` is flat over `R/I` and `M ⊗_R I^n/I^{n+1} → I^nM/I^{n+1}M` is injective for
  `n = 1, …, k`, then `M/I^{k+1}M` is flat over `R/I^{k+1}`.
* Let `R → S` be a map of Noetherian rings and let `M` be a finite `S`-module such that `M/IⁿM` is
  flat over `R/Iⁿ` for all `n ≥ 1`. Then `M_q` is flat over `R` for every prime `q ⊇ IS`.

## Main results

* `Module.Flat.of_flat_quotient_pow`: the second statement.

## References

* [Stacks Project, Tag 0AS8](https://stacks.math.columbia.edu/tag/0AS8)
* [Stacks Project, Tag 0523](https://stacks.math.columbia.edu/tag/0523)

## Tags

flat module, local criterion of flatness, Artin-Rees, adic filtration, graded piece, ideal power,
localization
-/

@[expose] public section

universe u v

open TensorProduct

namespace DCAG.Flatness.AdicFiltrationLifting

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- If `R → S` is surjective, so is the induced map `I → I S` for any ideal `I` of `R`. -/
private theorem idealMap_surjective_of_surjective {S : Type*} [CommRing S] [Algebra R S]
    (hsurj : Function.Surjective (algebraMap R S)) (I : Ideal R) :
    Function.Surjective (Algebra.idealMap S I) := fun z ↦ by
  obtain ⟨y, hy, hyz⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp z.2
  exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩

end DCAG.Flatness.AdicFiltrationLifting

/-! ## Flatness modulo powers of an ideal -/

namespace DCAG.Flatness.ArtinReesLocalization

open TensorProduct

/-- The image of `M ⊗_R N → M ⊗_R I` lies in `Iⁿ · (M ⊗_R I)` for any submodule `N` of `I`
contained in `Iⁿ⁺¹`. -/
private theorem lTensor_range_subtype_le_pow_smul_top {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (I : Ideal R) (n : ℕ) (N : Submodule R (↥I))
    (hN : N ≤ Submodule.comap I.subtype (I ^ (n + 1))) :
    LinearMap.range (LinearMap.lTensor M N.subtype)
      ≤ I ^ n • (⊤ : Submodule R (M ⊗[R] ↥I)) := by
  have hP : Submodule.map I.subtype (I ^ n • (⊤ : Submodule R ↥I)) = I ^ (n + 1) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, pow_succ,
      Ideal.smul_eq_mul]
  have hsub : Submodule.comap I.subtype (I ^ (n + 1)) ≤ I ^ n • (⊤ : Submodule R ↥I) := by
    rw [← hP, Submodule.comap_map_eq_of_injective Subtype.val_injective]
  have key : ∀ (m : M) (y : ↥I), y ∈ I ^ n • (⊤ : Submodule R ↥I) →
      m ⊗ₜ[R] y ∈ I ^ n • (⊤ : Submodule R (M ⊗[R] ↥I)) := by
    intro m y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr z _
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul m x => simpa using key m _ (hsub (hN x.2))
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv

/-- If `M/Iⁿ⁺¹M` is flat over `R/Iⁿ⁺¹` for every `n`, then every element of the kernel of
`M ⊗_R I → M` lies in `Iⁿ · (M ⊗_R I)`. -/
private theorem mem_pow_smul_top_of_lTensor_subtype_eq_zero {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (hflat : ∀ n : ℕ,
      Module.Flat (R ⧸ I ^ (n + 1)) (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))))
    (n : ℕ) {x : M ⊗[R] ↥I} (hx : LinearMap.lTensor M I.subtype x = 0) :
    x ∈ I ^ n • (⊤ : Submodule R (M ⊗[R] ↥I)) := by
  set L : Ideal R := I ^ (n + 1) with hL
  have hsurj : Function.Surjective (algebraMap R (R ⧸ L)) := Ideal.Quotient.mk_surjective
  have : Module.Flat (R ⧸ L) (M ⧸ (L • (⊤ : Submodule R M))) := hflat n
  have hbc : Module.Flat (R ⧸ L) ((R ⧸ L) ⊗[R] M) :=
    Module.Flat.of_linearEquiv
      (LinearEquiv.extendScalarsOfSurjective hsurj (TensorProduct.quotTensorEquivQuotSMul M L))
  set π : ↥I →ₗ[R] ↥(I.map (algebraMap R (R ⧸ L))) := Algebra.idealMap (R ⧸ L) I with hπ
  have hinj : Function.Injective (LinearMap.lTensor M
      ((I.map (algebraMap R (R ⧸ L))).subtype.restrictScalars R)) := by
    rw [LinearMap.lTensor_inj_iff_rTensor_inj]
    exact rTensor_subtype_baseChange_inj _ hbc
  have hπsurj : Function.Surjective π :=
    DCAG.Flatness.AdicFiltrationLifting.idealMap_surjective_of_surjective hsurj I
  have hxπ : LinearMap.lTensor M π x = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show ((I.map (algebraMap R (R ⧸ L))).subtype.restrictScalars R) ∘ₗ π
        = (Algebra.linearMap R (R ⧸ L)) ∘ₗ I.subtype from by ext y; rfl,
      LinearMap.lTensor_comp, LinearMap.comp_apply, hx, map_zero]
  have hmem : x ∈ LinearMap.range (LinearMap.lTensor M (LinearMap.ker π).subtype) := by
    rw [← LinearMap.exact_iff.mp
      (lTensor_exact M (LinearMap.exact_subtype_ker_map π) hπsurj)]
    exact hxπ
  refine lTensor_range_subtype_le_pow_smul_top I n (LinearMap.ker π) (fun y hy ↦ ?_) hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hy)

/-- An element of `⋂ₙ Jⁿ N`, for `N` a finite module over a Noetherian ring `S` and `J` an ideal
contained in a prime `q`, is killed by an element outside `q`. -/
private theorem exists_mem_primeCompl_smul_eq_zero {S : Type*} [CommRing S] [IsNoetherianRing S]
    {N : Type*} [AddCommGroup N] [Module S N] [Module.Finite S N] (J q : Ideal S) [q.IsPrime]
    (hq : J ≤ q) {z : N} (hz : z ∈ krullIntersection N J) :
    ∃ t : q.primeCompl, (t : S) • z = 0 := by
  obtain ⟨g, hgq, hg⟩ := exists_notMem_localized_krullIntersection_eq_bot (M := N) J q hq
  have h0 : IsLocalizedModule.mk'
      (LocalizedModule.mkLinearMap (Submonoid.powers g) N) z (1 : Submonoid.powers g) = 0 := by
    rw [← Submodule.mem_bot (Localization (Submonoid.powers g)), ← hg]
    exact ⟨z, hz, 1, rfl⟩
  obtain ⟨t, ht⟩ := (IsLocalizedModule.mk'_eq_zero'
    (LocalizedModule.mkLinearMap (Submonoid.powers g) N) (1 : Submonoid.powers g)).mp h0
  obtain ⟨k, hk⟩ := t.2
  exact ⟨⟨t, hk ▸ pow_mem hgq k⟩, by simpa [Submonoid.smul_def] using ht⟩

/-- Let `R → S` be a map of Noetherian rings and let `M` be a finite `S`-module such that `M/IⁿM` is
flat over `R/Iⁿ` for all `n ≥ 1`. Then `M_q ⊗_R I → M_q ⊗_R R` is injective for every prime
`q ⊇ IS`. -/
private theorem lTensor_subtype_injective_of_isLocalizedModule {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M]
    (hflat : ∀ n : ℕ,
      Module.Flat (R ⧸ I ^ (n + 1)) (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))))
    (q : Ideal S) [q.IsPrime] (hq : I.map (algebraMap R S) ≤ q)
    (Mq : Type*) [AddCommGroup Mq] [Module R Mq] [Module S Mq] [IsScalarTower R S Mq]
    (f : M →ₗ[S] Mq) [IsLocalizedModule.AtPrime q f] :
    Function.Injective (LinearMap.lTensor Mq I.subtype) := by
  have : Module.Finite S (M ⊗[R] ↥I) := Module.Finite.tensorProduct_right R S M ↥I
  refine DCAG.Flat.LocalCriterion.lTensor_injective_of_isLocalizedModule q.primeCompl f
    I.subtype fun z hz ↦
    exists_mem_primeCompl_smul_eq_zero (I.map (algebraMap R S)) q hq ?_
  simp only [krullIntersection, Submodule.mem_iInf]
  intro n
  change z ∈ Submodule.restrictScalars R
    ((I.map (algebraMap R S)) ^ n • (⊤ : Submodule S (M ⊗[R] ↥I)))
  rw [← Ideal.map_pow, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  exact mem_pow_smul_top_of_lTensor_subtype_eq_zero I hflat n hz

/-- Under the hypotheses of `Module.Flat.of_flat_quotient_pow`, the localization
`LocalizedModule q.primeCompl M` is flat over `R`. See also [EGA, 0 10.2.1]. -/
private theorem flat_of_flat_quotient_pow_localizedModule {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M]
    (hflat : ∀ n : ℕ,
      Module.Flat (R ⧸ I ^ (n + 1)) (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))))
    (q : Ideal S) [q.IsPrime] (hq : I.map (algebraMap R S) ≤ q) :
    Module.Flat R (LocalizedModule q.primeCompl M) := by
  let A := Localization.AtPrime (q.comap (algebraMap R S))
  let B := Localization.AtPrime q
  let Mq := LocalizedModule q.primeCompl M
  let f : M →ₗ[S] Mq := LocalizedModule.mkLinearMap q.primeCompl M
  let _ : Algebra A B :=
    (Localization.localRingHom (q.comap (algebraMap R S)) q (algebraMap R S) rfl).toAlgebra
  have _ : IsLocalHom (algebraMap A B) :=
    Localization.isLocalHom_localRingHom (q.comap (algebraMap R S)) q (algebraMap R S) rfl
  let _ : Module A Mq := Module.compHom _ (algebraMap A B)
  have _ : IsScalarTower A B Mq := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦
    (Localization.localRingHom_to_map _ q (algebraMap R S) rfl r).symm
  have : IsScalarTower R A Mq := .to₁₂₄ R A B Mq
  have hIA : I.map (algebraMap R A) ≠ ⊤ := fun hcon ↦
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top <| top_le_iff.mp <| by
      rw [← hcon, ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mp hq)
  have hinj : Function.Injective (LinearMap.rTensor Mq (I.map (algebraMap R A)).subtype) :=
    Ideal.rTensor_subtype_map_injective A I Mq (by
      rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
      exact lTensor_subtype_injective_of_isLocalizedModule I M hflat q hq Mq f)
  have hquot : Module.Flat (A ⧸ I.map (algebraMap R A))
      (Mq ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A Mq))) :=
    DCAG.Flatness.flat_quotient_map_of_isLocalization (q.comap (algebraMap R S)).primeCompl A I Mq
      (DCAG.Flat.LocalCriterion.flat_quotient_of_isLocalizedModule I q.primeCompl f
        (pow_one I ▸ hflat 0))
  have : Module.Flat A Mq :=
    .of_rTensor_subtype_injective_of_flat_quotient B Mq (I.map (algebraMap R A)) hIA hinj hquot
  have : Module.Flat R A := IsLocalization.flat A (q.comap (algebraMap R S)).primeCompl
  exact Module.Flat.trans R A Mq

end DCAG.Flatness.ArtinReesLocalization

/-! ## The statement of `Module.Flat.of_flat_quotient_pow` -/

namespace Module.Flat

/-- Let `R → S` be a map of Noetherian rings, `I` an ideal of `R` and `M` a finite `S`-module. If
`M/IⁿM` is flat over `R/Iⁿ` for all `n ≥ 1`, then `M_q` is flat over `R` for every prime
`q ⊇ IS`. See also [EGA, 0 10.2.1]. -/
@[stacks 0523]
theorem of_flat_quotient_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M]
    (hflat : ∀ n : ℕ,
      Module.Flat (R ⧸ I ^ (n + 1)) (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M))))
    (q : Ideal S) [q.IsPrime] (hq : I.map (algebraMap R S) ≤ q)
    (Mq : Type*) [AddCommGroup Mq] [Module R Mq] [Module S Mq] [IsScalarTower R S Mq]
    (f : M →ₗ[S] Mq) [IsLocalizedModule.AtPrime q f] :
    Module.Flat R Mq :=
  have : Module.Flat R (LocalizedModule q.primeCompl M) :=
    DCAG.Flatness.ArtinReesLocalization.flat_of_flat_quotient_pow_localizedModule I M hflat q hq
  Module.Flat.of_linearEquiv
    ((IsLocalizedModule.linearEquiv q.primeCompl f
      (LocalizedModule.mkLinearMap q.primeCompl M)).restrictScalars R)

end Module.Flat
