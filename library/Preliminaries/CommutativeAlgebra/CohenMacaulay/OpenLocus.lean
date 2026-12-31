/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/OpenLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Ideal
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Locus
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Composition
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFP
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Preliminaries.CommutativeAlgebra.RelativeDimension.QuasiFinite
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeNeTop
public import Preliminaries.CommutativeAlgebra.Flat.FibreCriterionNilpotent

/-!
# Openness of Cohen–Macaulay loci

## Main results

* `Algebra.isOpen_setOf_isMaximalCohenMacaulay_fiber_and_relativeDimensionAt_eq`: let `R → S` be
  flat of finite presentation; the set of primes `𝔮` of `S` with Cohen–Macaulay fibre ring and
  `dim_𝔮(S/R) = d` is open.
* `Algebra.isOpen_setOf_isMaximalCohenMacaulay_fiber_and_dense_fiber`: the set of primes with
  Cohen–Macaulay fibre ring is open, and dense in every fibre.
* `PrimeSpectrum.isOpen_setOf_isMaximalCohenMacaulay_localization`: the Cohen–Macaulay locus of a
  finite type algebra over a field is open.

## Implementation notes

The fibre ring at a prime `𝔮` of `S` over `𝔭` is the localization of `S ⧸ 𝔭S` at the image of `𝔮`.

## References

* [Stacks Project, Tag 00RF](https://stacks.math.columbia.edu/tag/00RF)
* [Stacks Project, Tag 00RG](https://stacks.math.columbia.edu/tag/00RG)
* [Stacks Project, Tag 00RH](https://stacks.math.columbia.edu/tag/00RH)
* [Stacks Project, Tag 00RI](https://stacks.math.columbia.edu/tag/00RI)
-/

@[expose] public section

open IsLocalRing Algebra.TensorProduct TensorProduct

universe u v

/-- The fibre ring `S_𝔮/𝔭S_𝔮` computed from any model `Y` of `S_𝔮`. -/
noncomputable def fiberRingEquiv (R : Type*) {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) [q.IsPrime] (Y : Type*) [CommRing Y] [Algebra S Y]
    [IsLocalization.AtPrime Y q] [Algebra R Y] [IsScalarTower R S Y] :
    (Y ⧸ (q.under R).map (algebraMap R Y)) ≃+*
      Localization.AtPrime (q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R S)))) := by
  set I := (q.under R).map (algebraMap R S)
  have : (q.map (Ideal.Quotient.mk I)).LiesOver q :=
    ⟨.trans (by simp [I, ← RingHom.ker_eq_comap_bot, Ideal.map_comap_le])
      (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).symm⟩
  have hsub := Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective
    (q.map (Ideal.Quotient.mk I)) q Ideal.Quotient.mk_surjective
  refine (Ideal.quotEquivOfEq (R := Y) (J := I.map (algebraMap S Y))
    (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])).trans ?_
  have : IsLocalization (q.map (Ideal.Quotient.mk I)).primeCompl
      (Y ⧸ I.map (algebraMap S Y)) := hsub ▸ inferInstance
  exact (IsLocalization.algEquiv (q.map (Ideal.Quotient.mk I)).primeCompl _
    (Localization.AtPrime (q.map (Ideal.Quotient.mk I)))).toRingEquiv

/-- Cohen–Macaulayness of the fibre ring is local on `Spec S`. -/
private theorem isMaximalCohenMacaulay_fiberRing_comap_iff (R : Type*) {S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (M : Submonoid S) (T : Type*) [CommRing T] [Algebra S T]
    [IsLocalization M T] [Algebra R T] [IsScalarTower R S T] (q : Ideal T) [q.IsPrime] :
    Module.IsMaximalCohenMacaulay
        (Localization.AtPrime ((q.comap (algebraMap S T)).map (Ideal.Quotient.mk
          (((q.comap (algebraMap S T)).under R).map (algebraMap R S)))))
        (Localization.AtPrime ((q.comap (algebraMap S T)).map (Ideal.Quotient.mk
          (((q.comap (algebraMap S T)).under R).map (algebraMap R S))))) ↔
      Module.IsMaximalCohenMacaulay
        (Localization.AtPrime (q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R T)))))
        (Localization.AtPrime (q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R T))))) := by
  have : IsLocalization.AtPrime (Localization.AtPrime q) (q.comap (algebraMap S T)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ q
  have hunder : (q.comap (algebraMap S T)).under R = q.under R := by
    rw [Ideal.under, Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  have e₁ := fiberRingEquiv R (q.comap (algebraMap S T)) (Localization.AtPrime q)
  have e₂ := fiberRingEquiv R q (Localization.AtPrime q)
  have e₃ : (Localization.AtPrime q ⧸ ((q.comap (algebraMap S T)).under R).map
      (algebraMap R (Localization.AtPrime q))) ≃+*
      (Localization.AtPrime q ⧸ (q.under R).map (algebraMap R (Localization.AtPrime q))) :=
    Ideal.quotEquivOfEq (by rw [hunder])
  have : IsLocalRing (Localization.AtPrime q ⧸ (q.under R).map
      (algebraMap R (Localization.AtPrime q))) := e₂.symm.isLocalRing
  have : IsLocalRing (Localization.AtPrime q ⧸ ((q.comap (algebraMap S T)).under R).map
      (algebraMap R (Localization.AtPrime q))) := e₁.symm.isLocalRing
  rw [← Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e₁,
    ← Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e₂,
    Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e₃]

/-- For a ring map of finite type the relative dimension at a prime is a natural number. -/
theorem Algebra.exists_relativeDimensionAt_eq_natCast (R : Type*) {S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime] :
    ∃ n : ℕ, Algebra.relativeDimensionAt R q = n := by
  obtain ⟨Q, hQ, hQq⟩ := Ideal.Fiber.exists_comap_includeRight_eq q (q.under R) rfl
  rw [Algebra.relativeDimensionAt_eq_topologicalKrullDimAt q (q.under R) rfl Q hQq]
  have h0 : 0 ≤ topologicalKrullDimAt (PrimeSpectrum ((q.under R).Fiber S)) ⟨Q, hQ⟩ :=
    topologicalKrullDimAt_nonneg _
  have hle : topologicalKrullDimAt (PrimeSpectrum ((q.under R).Fiber S)) ⟨Q, hQ⟩ ≤
      ringKrullDim ((q.under R).Fiber S) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact topologicalKrullDimAt_le_topologicalKrullDim _
  have hne := ne_top_of_le_ne_top (ringKrullDim_ne_top_of_finiteType
    (κ := (q.under R).ResidueField)) hle
  generalize topologicalKrullDimAt (PrimeSpectrum ((q.under R).Fiber S)) ⟨Q, hQ⟩ = a at h0 hne
  induction a with
  | bot => exact absurd h0 (by simp)
  | coe a =>
    induction a with
    | top => exact absurd rfl hne
    | coe n => exact ⟨n, rfl⟩

section FiberLocalization

variable {R X : Type*} [CommRing R] [CommRing X] [Algebra R X] (p : Ideal R) [p.IsPrime]
  (r : Ideal X) [r.IsPrime] [r.LiesOver p] (J : Ideal (Localization.AtPrime r))

/-- The residue field `κ(𝔭)` maps to `X_𝔯/𝔭X_𝔯`. -/
noncomputable def residueFieldToQuotient
    (hJ : J = p.map (algebraMap R (Localization.AtPrime r))) :
    p.ResidueField →ₐ[R] Localization.AtPrime r ⧸ J :=
  Ideal.ResidueField.liftₐ p (Algebra.ofId R _)
    (fun a ha ↦ by
      rw [RingHom.mem_ker, Algebra.ofId_apply,
        IsScalarTower.algebraMap_apply R (Localization.AtPrime r) (Localization.AtPrime r ⧸ J),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, hJ]
      exact Ideal.mem_map_of_mem _ ha)
    (fun a ha ↦ by
      have hr : algebraMap R X a ∉ r := by
        rwa [← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def r p]
      have hu : IsUnit (algebraMap R (Localization.AtPrime r) a) := by
        rw [IsScalarTower.algebraMap_apply R X]
        exact IsLocalization.map_units _ (⟨_, hr⟩ : r.primeCompl)
      change IsUnit (Algebra.ofId R _ a)
      rw [Algebra.ofId_apply,
        IsScalarTower.algebraMap_apply R (Localization.AtPrime r) (Localization.AtPrime r ⧸ J)]
      exact hu.map _)

/-- The canonical map from the fibre `κ(𝔭) ⊗_R X` to `X_𝔯/𝔭X_𝔯`. -/
noncomputable def fiberToQuotient
    (hJ : J = p.map (algebraMap R (Localization.AtPrime r))) :
    p.Fiber X →ₐ[R] Localization.AtPrime r ⧸ J :=
  Algebra.TensorProduct.lift (residueFieldToQuotient p r J hJ)
    ((IsScalarTower.toAlgHom R (Localization.AtPrime r) (Localization.AtPrime r ⧸ J)).comp
      (IsScalarTower.toAlgHom R X (Localization.AtPrime r))) fun _ _ ↦ Commute.all _ _

/-- The map `κ(𝔭) ⊗_R X → X_𝔯/𝔭X_𝔯` sends `1 ⊗ x` to the class of `x`. -/
theorem fiberToQuotient_tmul (hJ : J = p.map (algebraMap R (Localization.AtPrime r)))
    (x : X) :
    fiberToQuotient p r J hJ (1 ⊗ₜ x) = Ideal.Quotient.mk J (algebraMap X _ x) := by
  simp [fiberToQuotient]

/-- The ideal `𝔭X` dies in the fibre `κ(𝔭) ⊗_R X`. -/
theorem includeRight_eq_zero_of_mem (x : X) (hx : x ∈ p.map (algebraMap R X)) :
    (includeRight : X →ₐ[R] p.Fiber X) x = 0 := by
  have : p.map (algebraMap R X) ≤ RingHom.ker (includeRight : X →ₐ[R] p.Fiber X).toRingHom := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change includeRight (algebraMap R X a) = 0
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R p.ResidueField,
      Ideal.algebraMap_residueField_eq_zero.mpr ha, map_zero]
  exact this hx

omit [p.IsPrime] in
/-- The ideal `𝔭X_𝔯` lies in the maximal ideal of `X_𝔯`. -/
private lemma le_maximalIdeal_of_eq_map (hJ : J = p.map (algebraMap R (Localization.AtPrime r))) :
    J ≤ maximalIdeal (Localization.AtPrime r) := by
  rw [hJ, Ideal.map_le_iff_le_comap]
  intro a ha
  rwa [Ideal.mem_comap, IsScalarTower.algebraMap_apply R X,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime r) r,
    ← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def r p]

/-- The prime of the fibre `κ(𝔭) ⊗_R X` cut out by the maximal ideal of `X_𝔯/𝔭X_𝔯` is the prime `𝔓`
corresponding to `𝔯`. -/
private lemma comap_maximalIdeal_fiberToQuotient [IsLocalRing (Localization.AtPrime r ⧸ J)]
    (hJ : J = p.map (algebraMap R (Localization.AtPrime r))) (P : Ideal (p.Fiber X)) [P.IsPrime]
    (hP : P.comap (includeRight : X →ₐ[R] p.Fiber X).toRingHom = r) :
    (maximalIdeal (Localization.AtPrime r ⧸ J)).comap (fiberToQuotient p r J hJ) = P := by
  have : ((maximalIdeal (Localization.AtPrime r ⧸ J)).comap
      (fiberToQuotient p r J hJ)).IsPrime := Ideal.comap_isPrime _ _
  refine congrArg PrimeSpectrum.asIdeal ((PrimeSpectrum.preimageEquivFiber R X
    (⟨p, ‹_›⟩ : PrimeSpectrum R)).symm.injective (a₁ := ⟨_, this⟩) (a₂ := ⟨P, ‹_›⟩)
    (Subtype.ext (PrimeSpectrum.ext ?_)))
  change Ideal.comap _ _ = Ideal.comap _ _
  rw [hP]
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap]
  change fiberToQuotient p r J hJ (1 ⊗ₜ x) ∈ _ ↔ _
  rw [fiberToQuotient_tmul,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime r) r x,
    ← IsLocalRing.map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := J)),
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun h ↦ ⟨_, h, rfl⟩⟩
  rw [Ideal.Quotient.eq] at hyx
  simpa using (maximalIdeal (Localization.AtPrime r)).sub_mem hy
    (le_maximalIdeal_of_eq_map p r J hJ hyx)

/-- If two elements of the fibre `κ(𝔭) ⊗_R X` have the same image in `X_𝔯/𝔭X_𝔯`, then their
products with some element outside `𝔓` agree. -/
private lemma exists_mul_eq_mul_of_fiberToQuotient_eq
    (hJ : J = p.map (algebraMap R (Localization.AtPrime r))) (P : Ideal (p.Fiber X)) [P.IsPrime]
    (hP : P.comap (includeRight : X →ₐ[R] p.Fiber X).toRingHom = r) {a b : p.Fiber X}
    (hab : fiberToQuotient p r J hJ a = fiberToQuotient p r J hJ b) :
    ∃ c : P.primeCompl, c * a = c * b := by
  obtain ⟨u, hu, t, ht⟩ := Ideal.Fiber.exists_smul_eq_one_tmul p (a - b)
  have h0 : Ideal.Quotient.mk J (algebraMap X (Localization.AtPrime r) t) = 0 := by
    rw [← fiberToQuotient_tmul p r J hJ, ← ht, Algebra.smul_def, map_mul, map_sub, hab, sub_self,
      mul_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, hJ,
    IsScalarTower.algebraMap_eq R X (Localization.AtPrime r),
    ← Ideal.map_map, IsLocalization.algebraMap_mem_map_algebraMap_iff r.primeCompl] at h0
  obtain ⟨v, hv, hvt⟩ := h0
  have hvP : (1 ⊗ₜ[R] v : p.Fiber X) ∉ P := fun h ↦ hv (hP ▸ h)
  have huP : algebraMap R (p.Fiber X) u ∉ P := by
    refine fun h ↦ (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ h ?_)
    rw [IsScalarTower.algebraMap_apply R p.ResidueField]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (by
      rwa [Ne, Ideal.algebraMap_residueField_eq_zero]))
  refine ⟨⟨(1 ⊗ₜ v) * algebraMap R (p.Fiber X) u,
    (inferInstance : P.IsPrime).mul_notMem hvP huP⟩, ?_⟩
  rw [← sub_eq_zero, ← mul_sub, mul_assoc, ← Algebra.smul_def, ht]
  change (includeRight : X →ₐ[R] p.Fiber X) v * includeRight t = 0
  rw [← map_mul]
  exact includeRight_eq_zero_of_mem p _ hvt

/-- `X_𝔯/𝔭X_𝔯` is the localization of the fibre `κ(𝔭) ⊗_R X` at the prime `𝔓` corresponding to
`𝔯`. -/
theorem isLocalization_fiberToQuotient
    (hJ : J = p.map (algebraMap R (Localization.AtPrime r)))
    (P : Ideal (p.Fiber X)) [P.IsPrime]
    (hP : P.comap (includeRight : X →ₐ[R] p.Fiber X).toRingHom = r) :
    letI := (fiberToQuotient p r J hJ).toRingHom.toAlgebra
    IsLocalization.AtPrime (Localization.AtPrime r ⧸ J) P := by
  let := (fiberToQuotient p r J hJ).toRingHom.toAlgebra
  have : Nontrivial (Localization.AtPrime r ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (le_maximalIdeal_of_eq_map p r J hJ))
  have : IsLocalRing (Localization.AtPrime r ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  rw [IsLocalization.AtPrime, isLocalization_iff]
  refine ⟨fun y ↦ ?_, fun z ↦ ?_, exists_mul_eq_mul_of_fiberToQuotient_eq p r J hJ P hP⟩
  · exact IsLocalRing.notMem_maximalIdeal.mp fun h ↦
      y.2 (comap_maximalIdeal_fiberToQuotient p r J hJ P hP ▸ h)
  · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective r.primeCompl w
    have hs : (1 ⊗ₜ[R] (s : X) : p.Fiber X) ∈ P.primeCompl := fun h ↦ s.2 (hP ▸ h)
    refine ⟨⟨1 ⊗ₜ x, ⟨_, hs⟩⟩, ?_⟩
    change _ * fiberToQuotient p r J hJ (1 ⊗ₜ (s : X)) = fiberToQuotient p r J hJ (1 ⊗ₜ x)
    rw [fiberToQuotient_tmul, fiberToQuotient_tmul, ← map_mul, IsLocalization.mk'_spec]

end FiberLocalization

/-- For a finitely presented `R`-algebra `X` and a prime `𝔯` of `X` over `𝔭`, the local ring map
`R_𝔭 → X_𝔯` is essentially of finite presentation: `X_𝔯` is a localization of `R_𝔭 ⊗_R X`. -/
@[ega "IV 1.3.10" "partial"]
theorem essentiallyOfFinitePresentation_localRingHom {R X : Type*} [CommRing R] [CommRing X]
    [Algebra R X] [Algebra.FinitePresentation R X] (p : Ideal R) [p.IsPrime] (r : Ideal X)
    [r.IsPrime] [r.LiesOver p] :
    letI := Localization.AtPrime.algebraOfLiesOver p r
    (algebraMap (Localization.AtPrime p)
      (Localization.AtPrime r)).EssentiallyOfFinitePresentation := by
  let := Localization.AtPrime.algebraOfLiesOver p r
  let : Algebra X (Localization.AtPrime p ⊗[R] X) := Algebra.TensorProduct.rightAlgebra
  let f : Localization.AtPrime p ⊗[R] X →ₐ[Localization.AtPrime p] Localization.AtPrime r :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (IsScalarTower.toAlgHom R X _)
      fun _ _ ↦ .all _ _
  let : Algebra (Localization.AtPrime p ⊗[R] X) (Localization.AtPrime r) := f.toRingHom.toAlgebra
  have : IsScalarTower (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] X)
      (Localization.AtPrime r) := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have : IsScalarTower X (Localization.AtPrime p ⊗[R] X) (Localization.AtPrime r) :=
    .of_algebraMap_eq fun x ↦ by
      change _ = f (1 ⊗ₜ x)
      simp [f]
  have hle : Algebra.algebraMapSubmonoid X p.primeCompl ≤ r.primeCompl := by
    rintro _ ⟨a, ha, rfl⟩
    change algebraMap R X a ∉ r
    rwa [← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def r p]
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.AtPrime p ⊗[R] X)
    (Localization.AtPrime r) _ _ hle
  exact ⟨Localization.AtPrime p ⊗[R] X, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, this⟩

/-- The two spellings `M/IM` of the base change of a `B`-algebra `M` to `B/I` have the same
flatness over `B/I`. -/
theorem flat_quotient_smul_top_iff {B M : Type*} [CommRing B] [CommRing M] [Algebra B M]
    (IB : Ideal B) (IM : Ideal M) (h : IB.map (algebraMap B M) = IM)
    [Algebra (B ⧸ IB) (M ⧸ IM)] [IsScalarTower B (B ⧸ IB) (M ⧸ IM)] :
    Module.Flat (B ⧸ IB) (M ⧸ (IB • (⊤ : Submodule B M))) ↔ Module.Flat (B ⧸ IB) (M ⧸ IM) := by
  have hsmul : IB • (⊤ : Submodule B M) = IM.restrictScalars B := by
    rw [Ideal.smul_top_eq_map, h]
  exact Module.Flat.equiv_iff (LinearEquiv.extendScalarsOfSurjective
    (fun y ↦ Ideal.Quotient.mk_surjective y)
    ((Submodule.quotEquivOfEq _ _ hsmul).trans (Submodule.Quotient.restrictScalarsEquiv B IM)))

section Core

open Localization.AtPrime

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {σ : Type*} [Finite σ]
  [Algebra (MvPolynomial σ R) T] [IsScalarTower R (MvPolynomial σ R) T]

omit [Finite σ] in
/-- If `R[t_1, …, t_d] → T` is quasi-finite, then so is `κ(𝔭)[t_1, …, t_d] → κ(𝔭) ⊗_R T`. -/
private theorem quasiFinite_aeval_fiber [Algebra.QuasiFinite (MvPolynomial σ R) T] (p : Ideal R)
    [p.IsPrime] :
    (MvPolynomial.aeval (R := p.ResidueField) fun i ↦
      (1 ⊗ₜ algebraMap (MvPolynomial σ R) T (.X i) : p.Fiber T)).toRingHom.QuasiFinite := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ p.ResidueField) :=
    MvPolynomial.algebraMvPolynomial
  let : Algebra (MvPolynomial σ p.ResidueField) (p.Fiber T) :=
    (MvPolynomial.aeval fun i ↦ 1 ⊗ₜ algebraMap (MvPolynomial σ R) T (.X i)).toRingHom.toAlgebra
  let g : MvPolynomial σ R →ₐ[R] p.Fiber T := includeRight.comp (IsScalarTower.toAlgHom R _ T)
  let : Algebra (MvPolynomial σ R) (p.Fiber T) := g.toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial σ R) (MvPolynomial σ p.ResidueField) (p.Fiber T) :=
    .of_algebraMap_eq' <| by
      refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_ <;>
        rw [RingHom.comp_apply, MvPolynomial.algebraMap_def]
      · simp [RingHom.algebraMap_toAlgebra, g, Algebra.TensorProduct.algebraMap_apply]
      · simp [RingHom.algebraMap_toAlgebra, g]
  let F : MvPolynomial σ p.ResidueField ⊗[MvPolynomial σ R] T →ₐ[MvPolynomial σ p.ResidueField]
      p.Fiber T := Algebra.TensorProduct.lift (Algebra.ofId _ _)
        { (includeRight : T →ₐ[R] p.Fiber T) with commutes' := fun _ ↦ rfl } fun _ _ ↦ .all _ _
  refine Algebra.QuasiFinite.of_surjective_algHom F fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul c t =>
    refine ⟨MvPolynomial.C c ⊗ₜ t, ?_⟩
    trans (MvPolynomial.aeval fun i ↦ 1 ⊗ₜ algebraMap (MvPolynomial σ R) T (.X i))
      (MvPolynomial.C c) * (1 ⊗ₜ t : p.Fiber T)
    · exact Algebra.TensorProduct.lift_tmul ..
    · simp [Algebra.TensorProduct.algebraMap_apply]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add F a b⟩

omit [Finite σ] in
/-- `R[t_1, …, t_d]_𝔯/𝔭R[t_1, …, t_d]_𝔯` is a localization of `κ(𝔭)[t_1, …, t_d]`. -/
private theorem exists_isLocalization_quotient_map (p : Ideal R) [p.IsPrime]
    (r : Ideal (MvPolynomial σ R)) [r.IsPrime] [r.LiesOver p] (J : Ideal (Localization.AtPrime r))
    (hJ : J = p.map (algebraMap R (Localization.AtPrime r))) :
    ∃ S : Submonoid (MvPolynomial σ p.ResidueField),
      letI := (MvPolynomial.eval₂Hom (residueFieldToQuotient p r J hJ).toRingHom fun i ↦
        Ideal.Quotient.mk J (algebraMap (MvPolynomial σ R) _ (MvPolynomial.X i))).toAlgebra
      IsLocalization S (Localization.AtPrime r ⧸ J) := by
  obtain ⟨P, _, hP⟩ := Ideal.Fiber.exists_comap_includeRight_eq r p (r.over_def p).symm
  let : Algebra (p.Fiber (MvPolynomial σ R)) (Localization.AtPrime r ⧸ J) :=
    (fiberToQuotient p r J hJ).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (Localization.AtPrime r ⧸ J) P :=
    isLocalization_fiberToQuotient p r J hJ P hP
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := σ) R p.ResidueField).toRingEquiv
  refine ⟨P.primeCompl.map e, ?_⟩
  convert IsLocalization.isLocalization_of_base_ringEquiv P.primeCompl
    (Localization.AtPrime r ⧸ J) e
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · have : e.symm (.C a) = a ⊗ₜ 1 :=
      AlgEquiv.commutes (MvPolynomial.algebraTensorAlgEquiv R _).symm a
    simp [this, RingHom.algebraMap_toAlgebra, fiberToQuotient]
  · simp [e, RingHom.algebraMap_toAlgebra, fiberToQuotient]

omit [Finite σ] [IsScalarTower R (MvPolynomial σ R) T] in
/-- The two maps from `κ(𝔭)[t_1, …, t_d]` to `T_𝔯/𝔭T_𝔯`, through the fibre `κ(𝔭) ⊗_R T` and through
`B_𝔯'/𝔭B_𝔯'` for `B = R[t_1, …, t_d]`, agree. -/
private lemma fiberToQuotient_comp_aeval (p : Ideal R) [p.IsPrime] (r' : Ideal (MvPolynomial σ R))
    [r'.IsPrime] [r'.LiesOver p] (r : Ideal T) [r.IsPrime] [r.LiesOver p]
    [Algebra (Localization.AtPrime r') (Localization.AtPrime r)]
    [IsScalarTower (MvPolynomial σ R) (Localization.AtPrime r') (Localization.AtPrime r)]
    [IsScalarTower R (Localization.AtPrime r') (Localization.AtPrime r)]
    {J' : Ideal (Localization.AtPrime r')} {J : Ideal (Localization.AtPrime r)}
    (hJ' : J' = p.map (algebraMap R (Localization.AtPrime r')))
    (hJ : J = p.map (algebraMap R (Localization.AtPrime r)))
    (hle : J' ≤ J.comap (algebraMap (Localization.AtPrime r') (Localization.AtPrime r))) :
    (fiberToQuotient p r J hJ).toRingHom.comp (MvPolynomial.aeval
        fun i ↦ (1 ⊗ₜ algebraMap (MvPolynomial σ R) T (.X i) : p.Fiber T)).toRingHom =
      (Ideal.quotientMap J _ hle).comp
        (MvPolynomial.eval₂Hom (residueFieldToQuotient p r' J' hJ').toRingHom fun i ↦
          Ideal.Quotient.mk J' (algebraMap (MvPolynomial σ R) _ (.X i))) := by
  have h : (residueFieldToQuotient p r J hJ).toRingHom =
      (Ideal.quotientMap J _ hle).comp (residueFieldToQuotient p r' J' hJ').toRingHom := by
    ext a
    change residueFieldToQuotient p r J hJ (algebraMap R _ a) =
      Ideal.quotientMap J _ hle (residueFieldToQuotient p r' J' hJ' (algebraMap R _ a))
    rw [AlgHom.commutes, AlgHom.commutes, Ideal.quotientMap_algebraMap,
      ← IsScalarTower.algebraMap_apply R (Localization.AtPrime r')]
    exact IsScalarTower.algebraMap_apply R (Localization.AtPrime r) _ a
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · refine Eq.trans ?_ (congr($h a).trans
      (congrArg (Ideal.quotientMap J _ hle) (MvPolynomial.eval₂Hom_C ..).symm))
    simp [fiberToQuotient]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
      fiberToQuotient_tmul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    refine Eq.trans ?_ (Ideal.quotientMap_mk ..).symm
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- Let `R → T` be flat of finite presentation and let `R[t_1, …, t_d] → T` be a map of
`R`-algebras. For a prime `𝔯` of `T` over `𝔯'` and `𝔭`, the local ring `T_𝔯` is flat over `R[t_1, …,
t_d]_𝔯'` if and only if it is so modulo `𝔭`. -/
private theorem flat_localization_iff_flat_quotient [Module.Flat R T]
    [Algebra.FinitePresentation R T] (p : Ideal R) [p.IsPrime] (r' : Ideal (MvPolynomial σ R))
    [r'.IsPrime] [r'.LiesOver p] (r : Ideal T) [r.IsPrime] [r.LiesOver p] [r.LiesOver r']
    {J' : Ideal (Localization.AtPrime r')} {J : Ideal (Localization.AtPrime r)}
    (hJ' : J' = p.map (algebraMap R (Localization.AtPrime r')))
    (hJ : J = p.map (algebraMap R (Localization.AtPrime r))) :
    letI := algebraOfLiesOver r' r
    ∀ [Algebra (Localization.AtPrime r' ⧸ J') (Localization.AtPrime r ⧸ J)]
      [IsScalarTower (Localization.AtPrime r') (Localization.AtPrime r' ⧸ J')
        (Localization.AtPrime r ⧸ J)],
      Module.Flat (Localization.AtPrime r') (Localization.AtPrime r) ↔
        Module.Flat (Localization.AtPrime r' ⧸ J') (Localization.AtPrime r ⧸ J) := by
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime r') := algebraOfLiesOver p r'
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime r) := algebraOfLiesOver p r
  let : Algebra (Localization.AtPrime r') (Localization.AtPrime r) := algebraOfLiesOver r' r
  intro _ _
  have h𝔪 : maximalIdeal (Localization.AtPrime p) = p.map (algebraMap R (Localization.AtPrime p)) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal p _).symm
  replace hJ' : J' = (maximalIdeal (Localization.AtPrime p)).map (algebraMap _ _) := by
    rw [hJ', h𝔪, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hJJ : J'.map (algebraMap (Localization.AtPrime r') (Localization.AtPrime r)) = J := by
    rw [hJ', hJ, h𝔪, Ideal.map_map, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  rw [← flat_quotient_smul_top_iff J' J hJJ]
  refine ⟨fun _ ↦ Module.Flat.quotient_smul_top J', fun hflat ↦ ?_⟩
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime r')) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have : IsLocalHom (algebraMap (Localization.AtPrime r') (Localization.AtPrime r)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have : Module.Flat R (Localization.AtPrime r) := Module.Flat.trans R T _
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime r) :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl _).mpr this
  subst hJ'
  exact (Module.flat_algebra_and_flat_of_flat_quotient_maximalIdeal
    (R := Localization.AtPrime p) (S := Localization.AtPrime r')
    (S' := Localization.AtPrime r) (M := Localization.AtPrime r)
    (essentiallyOfFinitePresentation_localRingHom p r')
    (essentiallyOfFinitePresentation_localRingHom p r)).2

/-- Let `R[t_1, …, t_d] → T` be a quasi-finite map of `R`-algebras with `T` of finite presentation.
For a prime `𝔯` of `T` over `𝔭`, the ring `T_𝔯/𝔭T_𝔯` is flat over `κ(𝔭)[t_1, …, t_d]` if and only if
it is Cohen–Macaulay and `dim_𝔯(T/R) = d`. -/
private theorem flat_quotient_iff_isMaximalCohenMacaulay_and_relativeDimensionAt_eq
    [Algebra.FinitePresentation R T] [Algebra.QuasiFinite (MvPolynomial σ R) T] (r : Ideal T)
    [r.IsPrime] {IM : Ideal (Localization.AtPrime r)}
    (hIM : IM = (r.under R).map (algebraMap R (Localization.AtPrime r))) :
    letI : Algebra (MvPolynomial σ (r.under R).ResidueField) (Localization.AtPrime r ⧸ IM) :=
      ((fiberToQuotient (r.under R) r IM hIM).toRingHom.comp (MvPolynomial.aeval fun i ↦
        (1 ⊗ₜ algebraMap (MvPolynomial σ R) T (.X i) : (r.under R).Fiber T)).toRingHom).toAlgebra
    Module.Flat (MvPolynomial σ (r.under R).ResidueField) (Localization.AtPrime r ⧸ IM) ↔
      Module.IsMaximalCohenMacaulay
          (Localization.AtPrime (r.map (Ideal.Quotient.mk ((r.under R).map (algebraMap R T)))))
          (Localization.AtPrime (r.map (Ideal.Quotient.mk ((r.under R).map (algebraMap R T))))) ∧
        Algebra.relativeDimensionAt R r = Nat.card σ := by
  subst hIM
  obtain ⟨PT, hPT, hPTr⟩ := Ideal.Fiber.exists_comap_includeRight_eq r (r.under R) rfl
  let : Algebra ((r.under R).Fiber T) (Localization.AtPrime r ⧸
      (r.under R).map (algebraMap R (Localization.AtPrime r))) :=
    (fiberToQuotient (r.under R) r _ rfl).toRingHom.toAlgebra
  have := isLocalization_fiberToQuotient (r.under R) r _ rfl PT hPTr
  have : IsLocalRing (Localization.AtPrime r ⧸
      (r.under R).map (algebraMap R (Localization.AtPrime r))) :=
    IsLocalization.AtPrime.isLocalRing _ PT
  let : Algebra (MvPolynomial σ (r.under R).ResidueField) ((r.under R).Fiber T) :=
    (MvPolynomial.aeval fun i ↦ 1 ⊗ₜ algebraMap (MvPolynomial σ R) T (.X i)).toRingHom.toAlgebra
  have : IsScalarTower (r.under R).ResidueField (MvPolynomial σ (r.under R).ResidueField)
      ((r.under R).Fiber T) :=
    .of_algebraMap_eq fun c ↦ (AlgHom.commutes (MvPolynomial.aeval _) c).symm
  let : Algebra (MvPolynomial σ (r.under R).ResidueField) (Localization.AtPrime r ⧸
      (r.under R).map (algebraMap R (Localization.AtPrime r))) :=
    ((fiberToQuotient (r.under R) r _ rfl).toRingHom.comp (MvPolynomial.aeval fun i ↦
      (1 ⊗ₜ algebraMap (MvPolynomial σ R) T (.X i) : (r.under R).Fiber T)).toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial σ (r.under R).ResidueField) ((r.under R).Fiber T)
      (Localization.AtPrime r ⧸ (r.under R).map (algebraMap R (Localization.AtPrime r))) :=
    .of_algebraMap_eq' rfl
  have : Algebra.QuasiFinite (MvPolynomial σ (r.under R).ResidueField) ((r.under R).Fiber T) :=
    quasiFinite_aeval_fiber (r.under R)
  rw [← Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv
      (fiberRingEquiv R r (Localization.AtPrime r)),
    Algebra.relativeDimensionAt_eq_topologicalKrullDimAt r (r.under R) rfl PT hPTr,
    ← Algebra.relativeDimensionAt_eq_topologicalKrullDimAt_of_field (r.under R).ResidueField PT]
  exact Module.Flat.atPrime_iff_isMaximalCohenMacaulay_and_relativeDimensionAt_eq
    (k := (r.under R).ResidueField) (S := (r.under R).Fiber T) (σ := σ) PT
    (Localization.AtPrime r ⧸ (r.under R).map (algebraMap R (Localization.AtPrime r)))

/-- Let `R → T` be flat of finite presentation and let `R[t_1, …, t_d] → T` be a quasi-finite map of
`R`-algebras. For a prime `𝔯` of `T`, the local ring `T_𝔯` is flat over `R[t_1, …, t_d]` if and only
if the fibre ring `T_𝔯/𝔭T_𝔯` is Cohen–Macaulay and `dim_𝔯(T/R) = d`. -/
theorem flat_localization_iff [Module.Flat R T] [Algebra.FinitePresentation R T]
    [Algebra.QuasiFinite (MvPolynomial σ R) T] (r : Ideal T) [r.IsPrime] :
    Module.Flat (MvPolynomial σ R) (Localization.AtPrime r) ↔
      Module.IsMaximalCohenMacaulay
          (Localization.AtPrime (r.map (Ideal.Quotient.mk ((r.under R).map (algebraMap R T)))))
          (Localization.AtPrime (r.map (Ideal.Quotient.mk ((r.under R).map (algebraMap R T))))) ∧
        Algebra.relativeDimensionAt R r = Nat.card σ := by
  set p := r.under R with hp
  set r' := r.under (MvPolynomial σ R) with hr'
  have : r.LiesOver p := ⟨rfl⟩
  have : r.LiesOver r' := ⟨rfl⟩
  have : r'.LiesOver p := ⟨by rw [hr', Ideal.under_under]⟩
  let : Algebra (Localization.AtPrime r') (Localization.AtPrime r) := algebraOfLiesOver r' r
  set IB := p.map (algebraMap R (Localization.AtPrime r')) with hIB
  set IM := p.map (algebraMap R (Localization.AtPrime r)) with hIM
  let : Algebra (MvPolynomial σ p.ResidueField) (Localization.AtPrime r ⧸ IM) :=
    ((fiberToQuotient p r IM hIM).toRingHom.comp (MvPolynomial.aeval fun i ↦
      (1 ⊗ₜ algebraMap (MvPolynomial σ R) T (.X i) : p.Fiber T)).toRingHom).toAlgebra
  let : Algebra (MvPolynomial σ p.ResidueField) (Localization.AtPrime r' ⧸ IB) :=
    (MvPolynomial.eval₂Hom (residueFieldToQuotient p r' IB hIB).toRingHom fun i ↦
      Ideal.Quotient.mk IB (algebraMap (MvPolynomial σ R) _ (.X i))).toAlgebra
  obtain ⟨S, hS⟩ := exists_isLocalization_quotient_map p r' IB hIB
  have hle : IB ≤ IM.comap (algebraMap (Localization.AtPrime r') (Localization.AtPrime r)) :=
    Ideal.map_le_iff_le_comap.mpr (by
      rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]; exact Ideal.le_comap_map)
  let : Algebra (Localization.AtPrime r' ⧸ IB) (Localization.AtPrime r ⧸ IM) :=
    Ideal.Quotient.algebraQuotientOfLEComap hle
  have : IsScalarTower (MvPolynomial σ p.ResidueField) (Localization.AtPrime r' ⧸ IB)
      (Localization.AtPrime r ⧸ IM) :=
    .of_algebraMap_eq' (fiberToQuotient_comp_aeval p r' r hIB hIM hle)
  have : IsScalarTower (Localization.AtPrime r') (Localization.AtPrime r' ⧸ IB)
      (Localization.AtPrime r ⧸ IM) := .of_algebraMap_eq' rfl
  refine Iff.trans ?_ (flat_quotient_iff_isMaximalCohenMacaulay_and_relativeDimensionAt_eq r hIM)
  rw [← Module.flat_iff_of_isLocalization (Localization.AtPrime r') r'.primeCompl,
    ← Module.flat_iff_of_isLocalization (Localization.AtPrime r' ⧸ IB) S]
  exact flat_localization_iff_flat_quotient p r' r hIB hIM

end Core

/-- A local ring of dimension zero is Cohen–Macaulay. -/
theorem Module.isMaximalCohenMacaulay_self_of_ringKrullDim_eq_zero {A : Type*} [CommRing A]
    [IsLocalRing A]
    (h : ringKrullDim A = 0) : Module.IsMaximalCohenMacaulay A A := by
  have hI : maximalIdeal A • (⊤ : Submodule A A) ≠ ⊤ := by
    rw [smul_eq_mul, Ideal.mul_top]; exact (maximalIdeal.isMaximal A).ne_top
  have hle := Module.depth_le_supportDim A (maximalIdeal A) A hI
  rw [Module.supportDim_self_eq_ringKrullDim, h] at hle
  rw [Module.IsMaximalCohenMacaulay, h]
  exact le_antisymm hle (by simp)

/-- The local ring of a ring at a minimal prime is Cohen–Macaulay. -/
private theorem isMaximalCohenMacaulay_localization_of_mem_minimalPrimes {S : Type*} [CommRing S]
    (q : Ideal S) [q.IsPrime] (hq : q ∈ minimalPrimes S) :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  refine Module.isMaximalCohenMacaulay_self_of_ringKrullDim_eq_zero ?_
  simp [IsLocalization.AtPrime.ringKrullDim_eq_height q, Ideal.height_eq_zero_iff.mpr hq]

/-- The fibre ring at a prime which is minimal in its fibre is Cohen–Macaulay. -/
private theorem isMaximalCohenMacaulay_fiberRing_of_mem_minimalPrimes (R : Type*) {S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] (q : Ideal S) [q.IsPrime]
    (hq : q ∈ ((q.under R).map (algebraMap R S)).minimalPrimes) :
    Module.IsMaximalCohenMacaulay
      (Localization.AtPrime (q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R S)))))
      (Localization.AtPrime (q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R S))))) := by
  set I := (q.under R).map (algebraMap R S)
  rw [Ideal.minimalPrimes_eq_comap] at hq
  obtain ⟨m, hm, hmq⟩ := hq
  have hmap : q.map (Ideal.Quotient.mk I) = m := by
    rw [← hmq, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have : q.map (Ideal.Quotient.mk I) ∈ minimalPrimes (S ⧸ I) := hmap ▸ hm
  exact isMaximalCohenMacaulay_localization_of_mem_minimalPrimes _ this

private theorem flat_atPrime_iff_isMaximalCohenMacaulay_comap
    (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S] {d : ℕ} (g : S)
    [Algebra (MvPolynomial (Fin d) R) (Localization.Away g)]
    [IsScalarTower R (MvPolynomial (Fin d) R) (Localization.Away g)]
    [Algebra.QuasiFinite (MvPolynomial (Fin d) R) (Localization.Away g)]
    [Module.Flat R (Localization.Away g)] [Algebra.FinitePresentation R (Localization.Away g)]
    (r : PrimeSpectrum (Localization.Away g)) :
    r ∈ {r : PrimeSpectrum (Localization.Away g) |
      Module.Flat (MvPolynomial (Fin d) R) (Localization.AtPrime r.asIdeal)} ↔
      Module.IsMaximalCohenMacaulay
          (Localization.AtPrime ((PrimeSpectrum.comap (algebraMap S _) r).asIdeal.map
            (Ideal.Quotient.mk (((PrimeSpectrum.comap (algebraMap S _) r).asIdeal.under R).map
              (algebraMap R S)))))
          (Localization.AtPrime ((PrimeSpectrum.comap (algebraMap S _) r).asIdeal.map
            (Ideal.Quotient.mk (((PrimeSpectrum.comap (algebraMap S _) r).asIdeal.under R).map
              (algebraMap R S))))) ∧
        Algebra.relativeDimensionAt R (PrimeSpectrum.comap (algebraMap S _) r).asIdeal = d := by
  rw [Set.mem_ofPred_eq, flat_localization_iff, Nat.card_fin]
  have hrel := Algebra.relativeDimensionAt_comap_eq (R := R) g (Localization.Away g) r.asIdeal
  exact and_congr (isMaximalCohenMacaulay_fiberRing_comap_iff R (Submonoid.powers g) _
    r.asIdeal).symm ⟨fun h ↦ hrel.trans h, fun h ↦ hrel.symm.trans h⟩

/-- **Stacks 00RH.** Let `R → S` be flat of finite presentation and let `d ≥ 0`. The set of primes
`𝔮` of `S` such that, with `𝔭 = R ∩ 𝔮`, the fibre ring `S_𝔮/𝔭S_𝔮` is Cohen–Macaulay and
`dim_𝔮(S/R) = d` is open in `Spec S`. -/
@[stacks 00RH,
  ega "IV 12.1.7" "(iii)"]
theorem Algebra.isOpen_setOf_isMaximalCohenMacaulay_fiber_and_relativeDimensionAt_eq
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.FinitePresentation R S] (d : ℕ) :
    IsOpen {q : PrimeSpectrum S |
      Module.IsMaximalCohenMacaulay
          (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
            ((q.asIdeal.under R).map (algebraMap R S)))))
          (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
            ((q.asIdeal.under R).map (algebraMap R S))))) ∧
        Algebra.relativeDimensionAt R q.asIdeal = d} := by
  rw [isOpen_iff_forall_mem_open]
  rintro q ⟨hCM, hdim⟩
  -- Lemma 00QE: after localizing, `S` is quasi-finite over `R[t_1, …, t_d]`
  obtain ⟨g, hg, φ, hqf⟩ := Algebra.exists_quasiFinite_mvPolynomial_away q.asIdeal hdim
  let : Algebra (MvPolynomial (Fin d) R) (Localization.Away g) := φ.toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial (Fin d) R) (Localization.Away g) :=
    .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have : Algebra.QuasiFinite (MvPolynomial (Fin d) R) (Localization.Away g) := hqf
  have : Module.Flat R (Localization.Away g) := Module.Flat.trans R S _
  have : Algebra.FinitePresentation R (Localization.Away g) :=
    Algebra.FinitePresentation.trans R S _
  have : Algebra.FinitePresentation (MvPolynomial (Fin d) R) (Localization.Away g) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R _ _
  -- the flat locus of `R[t_1, …, t_d] → S_g` is open (Theorem 00RC)
  set U := {r : PrimeSpectrum (Localization.Away g) |
    Module.Flat (MvPolynomial (Fin d) R) (Localization.AtPrime r.asIdeal)}
  have hU : IsOpen U := by
    convert Module.isOpen_setOf_flat_localizedModule_atPrime (R := MvPolynomial (Fin d) R)
      (S := Localization.Away g) (M := Localization.Away g) using 1
  have hemb := PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away g) g
  obtain ⟨qT, rfl⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away g))) := by
    rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g]
  have key := flat_atPrime_iff_isMaximalCohenMacaulay_comap (d := d) R g
  exact ⟨PrimeSpectrum.comap (algebraMap S (Localization.Away g)) '' U,
    fun x ⟨r, hr, hrx⟩ ↦ hrx ▸ (key r).mp hr, hemb.isOpenMap _ hU,
    ⟨qT, (key qT).mpr ⟨hCM, hdim⟩, rfl⟩⟩

/-- For `R → S` flat of finite presentation, the set of primes with Cohen–Macaulay fibre ring is
open. -/
private theorem isOpen_setOf_isMaximalCohenMacaulay_fiber (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [Algebra.FinitePresentation R S] :
    IsOpen {q : PrimeSpectrum S |
      Module.IsMaximalCohenMacaulay
          (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
            ((q.asIdeal.under R).map (algebraMap R S)))))
          (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
            ((q.asIdeal.under R).map (algebraMap R S)))))} := by
  convert isOpen_iUnion fun d : ℕ ↦
    Algebra.isOpen_setOf_isMaximalCohenMacaulay_fiber_and_relativeDimensionAt_eq R S d using 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun h ↦ (Algebra.exists_relativeDimensionAt_eq_natCast R q.asIdeal).imp
    fun d hd ↦ ⟨h, hd⟩,
    fun ⟨_, h, _⟩ ↦ h⟩

/-- Over a field the fibre ring at `𝔮` is the local ring `S_𝔮`. -/
private theorem isMaximalCohenMacaulay_fiberRing_iff_of_field (k : Type*)
    {S : Type*} [Field k] [CommRing S] [Algebra k S] (q : Ideal S) [q.IsPrime] :
    Module.IsMaximalCohenMacaulay
        (Localization.AtPrime (q.map (Ideal.Quotient.mk ((q.under k).map (algebraMap k S)))))
        (Localization.AtPrime (q.map (Ideal.Quotient.mk ((q.under k).map (algebraMap k S))))) ↔
      Module.IsMaximalCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  have hbot : (q.under k).map (algebraMap k (Localization.AtPrime q)) = ⊥ := by
    rw [Ideal.eq_bot_of_prime (q.under k), Ideal.map_bot]
  have e := (fiberRingEquiv k q (Localization.AtPrime q)).symm.trans
    ((Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot _))
  exact Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e

/-- **Stacks 00RF.** Let `S` be a finite type algebra over a field `k`. The set of primes `𝔮` of
`S` such that the local ring `S_𝔮` is Cohen–Macaulay is open in `Spec S`. -/
@[stacks 00RF,
  ega "IV 6.11.3" "affine over field, F=O_X",
  ega "IV 12.1.7" "(iii), over a field"]
theorem PrimeSpectrum.isOpen_setOf_isMaximalCohenMacaulay_localization (k S : Type*) [Field k]
    [CommRing S] [Algebra k S] [Algebra.FiniteType k S] :
    IsOpen {q : PrimeSpectrum S |
      Module.IsMaximalCohenMacaulay (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q.asIdeal)} := by
  have : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  convert isOpen_setOf_isMaximalCohenMacaulay_fiber k S using 1
  ext q
  exact (isMaximalCohenMacaulay_fiberRing_iff_of_field k q.asIdeal).symm

/-- **Stacks 00RI.** Let `R → S` be flat of finite presentation. The set `W` of primes `𝔮` of `S`
at which the fibre ring `S_𝔮 ⊗_R κ(𝔭)`, `𝔭 = R ∩ 𝔮`, is Cohen–Macaulay is open in `Spec S`, and
for every prime `𝔭` of `R` its trace on the fibre `Spec S ×_{Spec R} {𝔭}` of `Spec S → Spec R` is
dense in that fibre. -/
@[stacks 00RI,
  sga "4 XVIII 2.3" "affine case",
  ega "IV 12.1.1" "(vi), affine, F=O_X", ega "IV 12.1.7" "(iii), affine flat"]
theorem Algebra.isOpen_setOf_isMaximalCohenMacaulay_fiber_and_dense_fiber
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [Algebra.FinitePresentation R S] :
    IsOpen {q : PrimeSpectrum S |
      Module.IsMaximalCohenMacaulay
          (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
            ((q.asIdeal.under R).map (algebraMap R S)))))
          (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
            ((q.asIdeal.under R).map (algebraMap R S)))))} ∧
    ∀ p : PrimeSpectrum R,
      Dense ((↑) ⁻¹' {q : PrimeSpectrum S |
        Module.IsMaximalCohenMacaulay
          (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
            ((q.asIdeal.under R).map (algebraMap R S)))))
          (Localization.AtPrime (q.asIdeal.map (Ideal.Quotient.mk
            ((q.asIdeal.under R).map (algebraMap R S)))))} :
        Set (PrimeSpectrum.comap (algebraMap R S) ⁻¹' {p})) := by
  refine ⟨?_, fun p x ↦ ?_⟩
  · exact isOpen_setOf_isMaximalCohenMacaulay_fiber R S
  · -- a point of the fibre specializes from a minimal point of the fibre, which lies in the set
    have hx : x.1.asIdeal.under R = p.asIdeal := congrArg PrimeSpectrum.asIdeal x.2
    obtain ⟨m, hm, hmx⟩ := Ideal.exists_minimalPrimes_le
      (I := p.asIdeal.map (algebraMap R S)) (J := x.1.asIdeal)
      (by rw [Ideal.map_le_iff_le_comap, ← hx])
    have : m.IsPrime := hm.1.1
    have hmp : m.under R = p.asIdeal := le_antisymm
      (hx ▸ Ideal.comap_mono hmx) (Ideal.map_le_iff_le_comap.mp hm.1.2)
    let m' : PrimeSpectrum.comap (algebraMap R S) ⁻¹' {p} := ⟨⟨m, this⟩, PrimeSpectrum.ext hmp⟩
    have hsp : m' ⤳ x := by
      rw [← Topology.IsInducing.subtypeVal.specializes_iff]
      exact (PrimeSpectrum.le_iff_specializes _ _).mp hmx
    refine closure_mono (Set.singleton_subset_iff.mpr ?_) (specializes_iff_mem_closure.mp hsp)
    change Module.IsMaximalCohenMacaulay _ _
    exact isMaximalCohenMacaulay_fiberRing_of_mem_minimalPrimes R m (by rwa [hmp])
