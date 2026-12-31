/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Module.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Defs.Comparison
public import Preliminaries.MoreOnAlgebra.Perfect.Basic

/-!
# Perfect modules and finite resolutions

## Main results

* `DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution`: a module is perfect if and
  only if it has a finite resolution by finite projective modules.

## References

* [Stacks Project, Tag 066Q](https://stacks.math.columbia.edu/tag/066Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

universe u v w

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

/-- The sequence `0 → Zⁱ(P) → Pⁱ → Zⁱ⁺¹(P) → 0` is exact if `P` is exact in degree `i + 1`. -/
private theorem shortExact_cycles_of_exactAt
    {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (i : ℤ) (h : P.ExactAt (i + 1)) :
    (ShortComplex.mk (P.iCycles i) (P.toCycles i (i + 1)) (by
      rw [← cancel_mono (P.iCycles (i + 1)), Category.assoc,
        HomologicalComplex.toCycles_i, HomologicalComplex.iCycles_d, zero_comp])).ShortExact where
  exact := by
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
      (fun {W} k hk ↦ P.liftCycles' k (i + 1) (by simp) ?_) ?_ ?_)
    · rw [← HomologicalComplex.toCycles_i (K := P) (i := i) (j := i + 1),
        ← Category.assoc, hk, zero_comp]
    · intro W k hk
      simp
    · intro W k hk m hm
      rw [← cancel_mono (P.iCycles i)]
      simpa using hm
  mono_f := inferInstance
  epi_g := Preadditive.epi_of_isZero_cokernel' _
    (P.homologyIsCokernel (i := i) (j := i + 1) (by simp)) h.isZero_homology

/-- The cycles of `P` in degree `k` are finite projective if `P` is bounded above, exact above
degree `k`, and has finite projective terms in the degrees `≥ k`. -/
private theorem finiteProjective_cycles_of_boundedAbove
    {R : Type u} [Ring R] (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (k b : ℤ) [P.IsStrictlyLE b] (hP : ∀ i, k ≤ i → finiteProjective R (P.X i))
    (hexact : ∀ i, k < i → P.ExactAt i) : finiteProjective R (P.cycles k) := by
  have h (n : ℕ) (i : ℤ) (hi : k ≤ i) (hb : b < i + n) : finiteProjective R (P.cycles i) := by
    induction n generalizing i with
    | zero =>
      exact finiteProjective_of_isZero
        (IsZero.of_mono (P.iCycles i) (P.isZero_of_isStrictlyLE b i (by simpa using hb)))
    | succ n ih =>
      have := (ih (i + 1) (by lia) (by push_cast at hb ⊢; lia)).2
      let s := (shortExact_cycles_of_exactAt P i (hexact (i + 1) (by lia))).splittingOfProjective
      have hs : s.r.hom.comp (P.iCycles i).hom = LinearMap.id := ModuleCat.hom_ext_iff.mp s.f_r
      have := (hP i hi).1
      have := (hP i hi).2
      exact ⟨.of_surjective s.r.hom fun x ↦ ⟨(P.iCycles i).hom x, LinearMap.congr_fun hs x⟩,
        .of_split (P.iCycles i).hom s.r.hom hs⟩
  exact h (b - k + 1).toNat k le_rfl (by lia)

/-- A chain complex that is exact in positive degrees and whose homology in degree `0` is `M`
underlies a resolution of `M`. -/
private theorem exists_resolution_of_homology
    {R : Type u} [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
    (C : ChainComplex (ModuleCat.{v} R) ℕ)
    (e : C.homology 0 ≅ ModuleCat.of R M)
    (hexact : ∀ n : ℕ, C.ExactAt (n + 1)) :
    ∃ F : ModuleResolution R M, F.complex = C := by
  let q := C.isoHomologyι₀.symm ≪≫ e
  let α : C.X 0 ⟶ ModuleCat.of R M := C.pOpcycles 0 ≫ q.hom
  have hα : C.d 1 0 ≫ α = 0 := by simp [α]
  let π := (C.toSingle₀Equiv (ModuleCat.of R M)).symm ⟨α, hα⟩
  have hπ : QuasiIso π := by
    refine ⟨fun n ↦ ?_⟩
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff,
        ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl]
      change (ShortComplex.mk (C.d 1 0) α hα).Exact ∧ Epi α
      refine ⟨?_, inferInstance⟩
      let S := ShortComplex.mk (C.d 1 0) (C.pOpcycles 0) (C.d_pOpcycles 1 0)
      let T := ShortComplex.mk (C.d 1 0) α hα
      let f : S ⟶ T := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := q.hom }
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mp
        (ShortComplex.exact_of_g_is_cokernel S (C.opcyclesIsCokernel 1 0 (by simp)))
    | succ n =>
      exact (quasiIsoAt_iff_exactAt' π (n + 1)
        (ChainComplex.exactAt_succ_single_obj (ModuleCat.of R M) n)).mpr (hexact n)
  exact ⟨⟨C, fun _ ↦ inferInstance, π, hπ⟩, rfl⟩

/-- A module with a finite resolution by finite projective modules is perfect. -/
private theorem resolution_isPerfectModule
    {R : Type u} [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
    (d : ℕ) (F : ModuleResolution R M) (hF : ∀ i, finiteProjective R (F.complex.X i))
    (hzero : ∀ i : ℕ, d < i → IsZero (F.complex.X i)) :
    IsPerfectModule (R := R) M := by
  let P := F.complex.extend ComplexShape.embeddingDownNat
  have : QuasiIso F.π := F.quasiIso
  have hP (i : ℤ) : finiteProjective R (P.X i) := by
    by_cases h : ∃ n, ComplexShape.embeddingDownNat.f n = i
    · obtain ⟨n, hn⟩ := h
      exact (finiteProjective R).prop_of_iso (F.complex.extendXIso _ hn).symm (hF n)
    · exact finiteProjective_of_isZero (F.complex.isZero_extend_X _ i (by simpa using h))
  refine ⟨P, -(d : ℤ), 0, ?_, inferInstance, fun i ↦ (hP i).1, fun i ↦ (hP i).2, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (hzero (-i).toNat (by lia)).of_iso (F.complex.extendXIso _ (by simp; lia))
  · let q := HomologicalComplex.extendMap F.π ComplexShape.embeddingDownNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat (ModuleCat.of R M) 0 0
        rfl).hom
    have : QuasiIso q := by
      dsimp [q]
      infer_instance
    exact ⟨(DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{v} R) 0).app
      (ModuleCat.of R M) ≪≫ (asIso (DerivedCategory.Q.map q)).symm⟩

private noncomputable def homologyIsoOfQIsoSingle {R : Type u} [CommRing R] {M : ModuleCat.{v} R}
    (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (e : (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M ≅ DerivedCategory.Q.obj P)
    (i : ℤ) : P.homology i ≅ (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M) :=
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) i).app P).symm ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).mapIso e.symm

private theorem exactAt_of_Q_iso_single {R : Type u} [CommRing R] {M : ModuleCat.{v} R}
    (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (e : (DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj M ≅ DerivedCategory.Q.obj P)
    (i : ℤ) (hi : i ≠ 0) : P.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  apply IsZero.of_iso _ (homologyIsoOfQIsoSingle P e i)
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact DerivedCategory.isZero_of_isGE _ 0 i hi
  · exact DerivedCategory.isZero_of_isLE _ 0 i hi

private noncomputable def truncLEHomologyIso {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℕ) :
    (P.truncLE' (ComplexShape.embeddingUpIntLE 0)).homology n ≅ P.homology (-(n : ℤ)) := by
  let emb := ComplexShape.embeddingUpIntLE 0
  let C := P.truncLE' emb
  have : QuasiIsoAt (P.ιTruncLE 0) (-(n : ℤ)) :=
    P.quasiIsoAt_ιTruncLE 0 (-(n : ℤ)) (by lia)
  exact (C.extendHomologyIso emb (j := n) (by simp [emb])).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (-(n : ℤ))).mapIso
      (P.truncLEIso emb).symm ≪≫
    isoOfQuasiIsoAt (P.ιTruncLE 0) (-(n : ℤ))

/-- A module is perfect if and only if it has a finite resolution by finite projective modules. -/
@[stacks 066Q]
theorem isPerfectModule_iff_exists_finite_projective_resolution
    {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    IsPerfectModule (R := R) M ↔
      ∃ (d : ℕ) (F : ModuleResolution R M),
        (∀ i : ℕ, Module.Finite R (F.complex.X i) ∧ Module.Projective R (F.complex.X i)) ∧
          ∀ i : ℕ, d < i → IsZero (F.complex.X i) := by
  constructor
  · rintro ⟨P, a, b, hGE, hLE, hfinite, hprojective, ⟨e⟩⟩
    let H := homologyIsoOfQIsoSingle P e
    have hexact := exactAt_of_Q_iso_single P e
    have hP (i : ℤ) : finiteProjective R (P.X i) := ⟨hfinite i, hprojective i⟩
    have hP₀ := finiteProjective_cycles_of_boundedAbove P 0 b (fun i _ ↦ hP i)
      fun i hi ↦ hexact i hi.ne'
    let emb := ComplexShape.embeddingUpIntLE 0
    let C := P.truncLE' emb
    let E := truncLEHomologyIso P
    let e0 : C.homology 0 ≅ ModuleCat.of R M := E 0 ≪≫ H 0 ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{v} R) 0).app
          (ModuleCat.of R M)
    obtain ⟨F, hF⟩ := exists_resolution_of_homology M C e0 (fun n ↦ by
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact IsZero.of_iso (hexact (-((n + 1 : ℕ) : ℤ)) (by lia)).isZero_homology (E (n + 1)))
    refine ⟨(-a).toNat, F, fun n ↦ ?_, fun n hn ↦ ?_⟩ <;> rw [hF]
    · cases n with
      | zero =>
        exact (finiteProjective R).prop_of_iso (P.truncLE'XIsoCycles emb (by simp [emb])
          (by simp [emb, ComplexShape.boundaryLE_embeddingUpIntLE_iff])).symm hP₀
      | succ n =>
        exact (finiteProjective R).prop_of_iso (P.truncLE'XIso emb (by simp [emb])
          (by simp [emb, ComplexShape.boundaryLE_embeddingUpIntLE_iff])).symm
            (hP (-((n + 1 : ℕ) : ℤ)))
    · exact (P.isZero_of_isStrictlyGE a (-(n : ℤ)) (by lia)).of_iso (P.truncLE'XIso emb
        (by simp [emb])
        (by simpa [emb, ComplexShape.boundaryLE_embeddingUpIntLE_iff] using (by lia : n ≠ 0)))
  · rintro ⟨d, F, hF, hzero⟩
    exact resolution_isPerfectModule M d F hF hzero

end DCAG.Perfect
