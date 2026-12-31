/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Free/Basis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Preliminaries.Tags.EgaSgaAttribute
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# A generating submodule of a finite free module contains a basis

Let `R → S` be a map from a local ring with maximal ideal `m` and infinite residue field to a
semi-local ring such that `m S` lies in the Jacobson radical of `S`. Let `M` be a finite free
`S`-module.

## Main results

* `contains_sBasis_of_generates`: an `R`-submodule of `M` that generates `M` over `S` contains an
  `S`-basis of `M`.
-/

@[expose] public section

section

variable {R : Type*} (S : Type*) {M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- An `R`-submodule `N` of the `S`-module `M` generates `M` over `S`. -/
def GeneratesAsSModule (N : Submodule R M) : Prop :=
  Submodule.span S (N : Set M) = ⊤

omit [Algebra R S] [IsScalarTower R S M] in
/-- `N` generates `M` over `S` if and only if its span over `S` is `M`. -/
theorem generatesAsSModule_iff {N : Submodule R M} :
    GeneratesAsSModule S N ↔ Submodule.span S (N : Set M) = ⊤ := .rfl

/-- An `R`-submodule `N` of the `S`-module `M` contains a finite basis of `M` over `S`. -/
def ContainsSBasis (N : Submodule R M) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) S M), ∀ i, b i ∈ N

end

/-- Let `R` be a local ring with maximal ideal `m` and infinite residue field, and let `P i` be
finitely many submodules of an `R`-module `N` that contain `m N`. If the union of the `P i` is `N`,
then one of them is `N`. -/
private theorem exists_eq_top_of_iUnion_eq_univ {R N ι : Type*} [CommRing R] [IsLocalRing R]
    [Infinite (IsLocalRing.ResidueField R)] [AddCommGroup N] [Module R N] [Finite ι]
    {P : ι → Submodule R N} (hP : ∀ i, IsLocalRing.maximalIdeal R • ⊤ ≤ P i)
    (h : ⋃ i, (P i : Set N) = Set.univ) : ∃ i, P i = ⊤ := by
  by_contra hne
  push Not at hne
  have := Fintype.ofFinite ι
  obtain ⟨i, -, hi⟩ := Submodule.exists_finiteIndex_of_cover (s := Finset.univ) (p := P) (by simpa)
  have : Finite (N ⧸ P i) := AddSubgroup.finite_quotient_of_finiteIndex
  obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 (hne i))
  let f : R →ₗ[R] N ⧸ P i := LinearMap.toSpanSingleton R _ ((P i).mkQ x)
  have hf : LinearMap.ker f = IsLocalRing.maximalIdeal R := by
    refine ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (fun h ↦ hx ?_) fun r hr ↦ ?_).symm
    · have : f 1 = 0 := by rw [← LinearMap.mem_ker, h]; trivial
      simpa [f] using this
    · rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hP i (Submodule.smul_mem_smul hr trivial))
  have : Finite (R ⧸ LinearMap.ker f) := .of_injective _ (LinearMap.ker_eq_bot.1
    (Submodule.ker_liftQ_eq_bot _ f le_rfl le_rfl))
  rw [hf] at this
  exact this.not_infinite ‹Infinite (IsLocalRing.ResidueField R)›

open TensorProduct in
/-- Elements of a finite module `M` whose images generate `M ⊗ S ⧸ 𝔪` for every maximal ideal `𝔪` of
`S` generate `M`. -/
private theorem span_eq_top_of_forall_maximal {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [Module.Finite S M] {s : Set M}
    (h : ∀ 𝔪 : Ideal S, 𝔪.IsMaximal →
      Submodule.span (S ⧸ 𝔪) (TensorProduct.mk S (S ⧸ 𝔪) M 1 '' s) = ⊤) :
    Submodule.span S s = ⊤ := by
  by_contra hne
  obtain ⟨K, hK, hle⟩ := (eq_top_or_exists_le_coatom (Submodule.span S s)).resolve_left hne
  have : IsSimpleModule S (M ⧸ K) := isSimpleModule_iff_isCoatom.2 hK
  set 𝔪 := Module.annihilator S (M ⧸ K)
  have h𝔪 := h 𝔪 IsSimpleModule.annihilator_isMaximal
  set f := TensorProduct.mk S (S ⧸ 𝔪) M 1
  have hmap : (Submodule.span S s).map f = ⊤ := by
    rw [Submodule.map_span, ← Submodule.restrictScalars_span S (S ⧸ 𝔪) Ideal.Quotient.mk_surjective,
      h𝔪, Submodule.restrictScalars_top]
  have hf : Function.Surjective f := TensorProduct.mk_surjective S M _ Ideal.Quotient.mk_surjective
  have hker : LinearMap.ker f ≤ K := by
    rw [LinearMap.ker_tensorProductMk, Submodule.smul_le]
    intro r hr x _
    exact (Submodule.Quotient.mk_eq_zero K).1 (Module.mem_annihilator.1 hr (K.mkQ x))
  refine hK.1 (top_le_iff.1 ?_)
  rw [← (LinearMap.map_eq_top_iff (LinearMap.range_eq_top.2 hf)).1 hmap]
  exact sup_le hle hker

section

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module S M]
  [Module R M] [IsScalarTower R S M] [IsLocalRing R] [Infinite (IsLocalRing.ResidueField R)]

omit [Algebra R S] [IsScalarTower R S M] [IsLocalRing R]
  [Infinite (IsLocalRing.ResidueField R)] in
/-- Let `N` generate the free module `M` over `S`, let `𝔪` be a maximal ideal of `S`, and let `v` be
a family of fewer elements of `M` than its rank. Then the image in `M ⊗ S ⧸ 𝔪` of some element of
`N` is not in the span of the images of `v`. -/
private theorem exists_mk_notMem_span_of_lt_finrank [Module.Free S M]
    {N : Submodule R M} (hN : Submodule.span S (N : Set M) = ⊤) (𝔪 : Ideal S) [𝔪.IsMaximal] {n : ℕ}
    (hn : n < Module.finrank S M) (v : Fin n → M) :
    ∃ x ∈ N, TensorProduct.mk S (S ⧸ 𝔪) M 1 x ∉
      Submodule.span (S ⧸ 𝔪) (Set.range fun j ↦ TensorProduct.mk S (S ⧸ 𝔪) M 1 (v j)) := by
  by_contra h
  push Not at h
  let _ := Ideal.Quotient.field 𝔪
  have hle : Submodule.span S (N : Set M) ≤ ((Submodule.span (S ⧸ 𝔪)
      (Set.range fun j ↦ TensorProduct.mk S (S ⧸ 𝔪) M 1 (v j))).restrictScalars S).comap
        (TensorProduct.mk S (S ⧸ 𝔪) M 1) := Submodule.span_le.2 h
  have hspan := finrank_le_of_span_eq_top (R := S ⧸ 𝔪) (M := TensorProduct S (S ⧸ 𝔪) M)
    (v := fun j ↦ TensorProduct.mk S (S ⧸ 𝔪) M 1 (v j)) (eq_top_iff.2 fun y _ ↦ by
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective S M _ Ideal.Quotient.mk_surjective y
    exact hle (hN ▸ Submodule.mem_top))
  have := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  rw [Module.finrank_baseChange, Fintype.card_fin] at hspan
  lia

/-- Let `N` generate `M` over `S`. For `n` at most the rank of `M` there are `n` elements of `N`
whose images in `M ⊗ S ⧸ 𝔪` are linearly independent for every maximal ideal `𝔪` of `S`. -/
private theorem exists_linearIndependent_mk_of_le_finrank [Finite (MaximalSpectrum S)]
    (hmS : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ≤ Ring.jacobson S)
    [Module.Free S M] [Module.Finite S M] {N : Submodule R M}
    (hN : Submodule.span S (N : Set M) = ⊤) {n : ℕ} (hn : n ≤ Module.finrank S M) :
    ∃ v : Fin n → M, (∀ j, v j ∈ N) ∧ ∀ i : MaximalSpectrum S,
      LinearIndependent (S ⧸ i.asIdeal) fun j ↦ TensorProduct.mk S (S ⧸ i.asIdeal) M 1 (v j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, fun _ ↦ linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨v, hvN, hv⟩ := ih (by lia)
    let f (i : MaximalSpectrum S) := TensorProduct.mk S (S ⧸ i.asIdeal) M 1
    let P (i : MaximalSpectrum S) : Submodule R N :=
      (((Submodule.span (S ⧸ i.asIdeal) (Set.range fun j ↦ f i (v j))).restrictScalars S).comap
        (f i)).restrictScalars R |>.comap N.subtype
    have hP (i) : IsLocalRing.maximalIdeal R • ⊤ ≤ P i := by
      refine Submodule.smul_le.2 fun r hr x _ ↦ ?_
      have hr' : algebraMap R S r ∈ i.asIdeal := by
        rw [Ring.jacobson_eq_sInf_isMaximal] at hmS
        exact hmS.trans (sInf_le i.isMaximal) (Ideal.mem_map_of_mem _ hr)
      have h0 : f i (algebraMap R S r • (x : M)) = 0 := by
        rw [← LinearMap.mem_ker, LinearMap.ker_tensorProductMk]
        exact Submodule.smul_mem_smul hr' trivial
      change f i (r • (x : M)) ∈ Submodule.span _ _
      rw [← algebraMap_smul S r (x : M), h0]
      exact zero_mem _
    obtain ⟨x, hx⟩ : ∃ x : N, ∀ i, x ∉ P i := by
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := exists_eq_top_of_iUnion_eq_univ hP
        (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (h x))
      have := i.isMaximal
      obtain ⟨x, hx, h⟩ := exists_mk_notMem_span_of_lt_finrank hN i.asIdeal hn v
      exact h (hi ▸ Submodule.mem_top : (⟨x, hx⟩ : N) ∈ P i)
    refine ⟨Fin.snoc v x, fun j ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases (by simp) (fun j ↦ by simpa using hvN j) j
    · have := i.isMaximal
      let _ := Ideal.Quotient.field i.asIdeal
      have := (hv i).finSnoc (x := f i x) (hx i)
      convert this using 1
      exact (Fin.comp_snoc (f i) v (x : M))

/-- **Stacks 03C1.** Let `R → S` be a map from a local ring with maximal ideal `m` and infinite
residue field to a semi-local ring such that `m S` lies in the Jacobson radical of `S`, and let `M`
be a finite free `S`-module. An `R`-submodule of `M` that generates `M` over `S` contains an
`S`-basis of `M`. -/
@[stacks 03C1, sga "3 V 4.2"]
theorem contains_sBasis_of_generates
    (hSsemilocal : Finite (MaximalSpectrum S))
    (hmS : Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) ≤ Ring.jacobson S)
    [Module.Free S M] [Module.Finite S M]
    (N : Submodule R M)
    (hN : GeneratesAsSModule S N) :
    ContainsSBasis S N := by
  rcases subsingleton_or_nontrivial S with _ | _
  · have := Module.subsingleton S M
    exact ⟨0, .empty M, fun i ↦ i.elim0⟩
  obtain ⟨v, hvN, hv⟩ := exists_linearIndependent_mk_of_le_finrank hmS hN le_rfl
  have hspan : Submodule.span S (Set.range v) = ⊤ := by
    refine span_eq_top_of_forall_maximal fun 𝔪 h𝔪 ↦ ?_
    let _ := Ideal.Quotient.field 𝔪
    have : FiniteDimensional (S ⧸ 𝔪) (TensorProduct S (S ⧸ 𝔪) M) := inferInstance
    rw [← Set.range_comp]
    exact (hv ⟨𝔪, h𝔪⟩).span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_baseChange]; simp)
  exact ⟨_, basisOfTopLeSpanOfCardEqFinrank v hspan.ge (by simp), by simpa using hvN⟩

end
