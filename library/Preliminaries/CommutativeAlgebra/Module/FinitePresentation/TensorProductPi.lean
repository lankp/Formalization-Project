/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/FinitePresentation/TensorProductPi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.Finiteness.TensorProductPi

/-!
# Finitely presented modules and direct products

## Main results

* `Module.FinitePresentation.tfae_piRightHom_bijective`: `M` is finitely presented if and only if
  `M ⊗ ∏ Q α → ∏ (M ⊗ Q α)` is bijective for all families `Q`, for all constant families, or for all
  powers of `R`.

## References

* [Stacks Project, Tag 059K](https://stacks.math.columbia.edu/tag/059K)
-/

@[expose] public section

universe u v

namespace DCAG.FinitePresentation.PiComparison

open Function LinearMap TensorProduct

/-! ### The four lemma for modules -/

section FourLemma

variable {R : Type*} [Ring R] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃]
  {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} {f' : N₁ →ₗ[R] N₂} {g' : N₂ →ₗ[R] N₃}
  {c₁ : M₁ →ₗ[R] N₁} {c₂ : M₂ →ₗ[R] N₂} {c₃ : M₃ →ₗ[R] N₃}

/-- In a commutative diagram of `R`-modules
```
M₁ --f--> M₂ --g--> M₃ --> 0
|c₁       |c₂       |c₃
N₁ --f'-> N₂ --g'-> N₃ --> 0
```
with right exact rows, if `c₁` is surjective and `c₂` is bijective then `c₃` is bijective. -/
private theorem bijective_of_surjective_of_bijective
    (sq₁ : c₂ ∘ₗ f = f' ∘ₗ c₁) (sq₂ : c₃ ∘ₗ g = g' ∘ₗ c₂)
    (hgf : g ∘ₗ f = 0) (hg : Surjective g) (hg' : Surjective g') (hex' : Exact f' g')
    (h₁ : Surjective c₁) (h₂ : Bijective c₂) : Bijective c₃ := by
  refine ⟨(injective_iff_map_eq_zero c₃).2 fun z hz => ?_, fun z' => ?_⟩
  · obtain ⟨y, rfl⟩ := hg z
    have h0 : g' (c₂ y) = 0 := by rw [← LinearMap.comp_apply, ← sq₂, LinearMap.comp_apply, hz]
    obtain ⟨w', hw'⟩ := (hex' _).mp h0
    obtain ⟨w, rfl⟩ := h₁ w'
    have h1 : c₂ (f w) = c₂ y := by rw [← LinearMap.comp_apply, sq₁, LinearMap.comp_apply, hw']
    rw [← h₂.1 h1]
    simpa using congr($hgf w)
  · obtain ⟨y', rfl⟩ := hg' z'
    obtain ⟨y, rfl⟩ := h₂.2 y'
    exact ⟨g y, congr($sq₂ y)⟩

/-- In a commutative diagram of `R`-modules
```
M₁ --f--> M₂ --g--> M₃
|c₁       |c₂       |c₃
N₁ --f'-> N₂ --g'-> N₃
```
whose top row is exact at `M₂`, whose bottom row is a complex with `f'` injective, if `c₂` is
surjective and `c₃` is injective then `c₁` is surjective. -/
private theorem surjective_of_surjective_of_injective
    (sq₁ : c₂ ∘ₗ f = f' ∘ₗ c₁) (sq₂ : c₃ ∘ₗ g = g' ∘ₗ c₂)
    (hex : Exact f g) (hgf' : g' ∘ₗ f' = 0) (hf' : Injective f')
    (h₂ : Surjective c₂) (h₃ : Injective c₃) : Surjective c₁ := by
  intro y₁
  obtain ⟨x₂, hx₂⟩ := h₂ (f' y₁)
  have hgx : g x₂ = 0 := by
    refine h₃ ?_
    rw [map_zero, ← LinearMap.comp_apply, sq₂, LinearMap.comp_apply, hx₂, ← LinearMap.comp_apply,
      hgf', LinearMap.zero_apply]
  obtain ⟨x₁, rfl⟩ := (hex _).mp hgx
  exact ⟨x₁, hf' (by rw [← LinearMap.comp_apply, ← sq₁]; exact hx₂)⟩

end FourLemma

/-! ### Products of exact sequences -/

section Pi

variable {R : Type*} [Ring R] {ι : Type*} {φ ψ χ : ι → Type*}
  [∀ i, AddCommGroup (φ i)] [∀ i, Module R (φ i)] [∀ i, AddCommGroup (ψ i)] [∀ i, Module R (ψ i)]
  [∀ i, AddCommGroup (χ i)] [∀ i, Module R (χ i)]

/-- A product of exact pairs of linear maps is exact. -/
private theorem exact_piMap {f : ∀ i, φ i →ₗ[R] ψ i} {g : ∀ i, ψ i →ₗ[R] χ i}
    (h : ∀ i, Exact (f i) (g i)) : Exact (piMap f) (piMap g) := by
  intro y
  simp only [LinearMap.coe_piMap, Pi.map_apply, funext_iff, Pi.zero_apply]
  refine ⟨fun hy => ?_, ?_⟩
  · choose x hx using fun i => (h i _).mp (hy i)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩ i
    exact (h i _).mpr ⟨x i, rfl⟩

/-- A product of surjective linear maps is surjective. -/
private theorem surjective_piMap {f : ∀ i, φ i →ₗ[R] ψ i} (h : ∀ i, Surjective (f i)) :
    Surjective (piMap f) := fun y => by
  choose x hx using fun i => h i (y i)
  exact ⟨x, funext hx⟩

end Pi

/-! ### The comparison maps -/

section Comparison

variable {R : Type*} [CommRing R]

/-- The isomorphism `(ι → R) ⊗[R] X ≃ₗ[R] (ι → X)` for a finite index type `ι`, the left-hand
analogue of `TensorProduct.piScalarRight`. -/
private noncomputable def piScalarLeft (ι : Type*) [Fintype ι] [DecidableEq ι]
    (X : Type*) [AddCommGroup X] [Module R X] : (ι → R) ⊗[R] X ≃ₗ[R] (ι → X) :=
  (TensorProduct.comm R (ι → R) X).trans (piScalarRight R R X ι)

private lemma piScalarLeft_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [AddCommGroup X] [Module R X] (a : ι → R) (x : X) (i : ι) :
    piScalarLeft ι X (a ⊗ₜ x) i = a i • x := by
  simp [piScalarLeft]

variable {A : Type*} (Q : A → Type*) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)]

/-- `TensorProduct.piRightHom` is natural in the left tensor factor. -/
private lemma piRightHom_comp_rTensor {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (h : N₁ →ₗ[R] N₂) :
    piRightHom R R N₂ Q ∘ₗ rTensor (∀ α, Q α) h
      = piMap (fun α => rTensor (Q α) h) ∘ₗ piRightHom R R N₁ Q := by
  ext n q α
  simp

/-- `TensorProduct.piScalarRightHom` is natural in the left tensor factor. -/
private lemma piScalarRightHom_comp_rTensor (B : Type*) {N₁ N₂ : Type*} [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] (h : N₁ →ₗ[R] N₂) :
    piScalarRightHom R R N₂ B ∘ₗ rTensor (B → R) h
      = h.compLeft B ∘ₗ piScalarRightHom R R N₁ B := by
  ext n q α
  simp

/-- `TensorProduct.piScalarRightHom` is `TensorProduct.piRightHom` for the constant family `R`. -/
private lemma piScalarRightHom_eq (B : Type*) (N : Type*) [AddCommGroup N] [Module R N] :
    (piScalarRightHom R R N B : _ → _)
      = (fun (h : B → N ⊗[R] R) α => TensorProduct.rid R N (h α))
          ∘ (piRightHom R R N fun _ : B => R : _ → _) := by
  funext x
  funext α
  induction x using TensorProduct.inductionOn with
  | tmul y p => simp
  | add x y hx hy => simp_all

/-- `TensorProduct.piRightHom` is natural in the family of right tensor factors. -/
private lemma piRightHom_comp_lTensor {Q' : A → Type*} [∀ α, AddCommGroup (Q' α)]
    [∀ α, Module R (Q' α)] {N : Type*} [AddCommGroup N] [Module R N] (e : ∀ α, Q α →ₗ[R] Q' α) :
    piRightHom R R N Q' ∘ₗ lTensor N (LinearMap.pi fun α => e α ∘ₗ LinearMap.proj α)
      = piMap (fun α => lTensor N (e α)) ∘ₗ piRightHom R R N Q := by
  ext n q α
  simp

/-- Bijectivity transfers along a commuting square whose horizontal maps are equivalences. -/
private lemma bijective_of_comp_eq {X Y Z W : Type*} {c₁ : X → Y} {c₂ : Z → W} (e : X ≃ Z)
    (e' : Y ≃ W) (key : c₂ ∘ e = e' ∘ c₁) (h : Bijective c₁) : Bijective c₂ := by
  refine (Bijective.of_comp_iff _ e.bijective).1 ?_
  rw [key]
  exact e'.bijective.comp h

/-- Bijectivity of `TensorProduct.piRightHom` transfers along a linear equivalence in the left
tensor factor. -/
private lemma bijective_piRightHom_of_linearEquiv {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : N₁ ≃ₗ[R] N₂)
    (h : Bijective (piRightHom R R N₁ Q)) : Bijective (piRightHom R R N₂ Q) :=
  bijective_of_comp_eq (e.rTensor (∀ α, Q α)).toEquiv
    (Equiv.piCongrRight fun α => (e.rTensor (Q α)).toEquiv)
    congr(⇑$(piRightHom_comp_rTensor Q (e : N₁ →ₗ[R] N₂))) h

/-- Bijectivity of `TensorProduct.piRightHom` transfers along a linear equivalence in the family
of right tensor factors. -/
private lemma bijective_piRightHom_of_linearEquiv_right {Q' : A → Type*}
    [∀ α, AddCommGroup (Q' α)] [∀ α, Module R (Q' α)] {N : Type*} [AddCommGroup N] [Module R N]
    (e : ∀ α, Q α ≃ₗ[R] Q' α) (h : Bijective (piRightHom R R N Q)) :
    Bijective (piRightHom R R N Q') :=
  bijective_of_comp_eq ((LinearEquiv.piCongrRight e).lTensor N).toEquiv
    (Equiv.piCongrRight fun α => ((e α).lTensor N).toEquiv)
    congr(⇑$(piRightHom_comp_lTensor Q fun α => (e α : Q α →ₗ[R] Q' α))) h

/-- The comparison map for a finite free module, computed on the basis `Pi.basisFun`. -/
private lemma piScalarLeft_piRightHom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : (ι → R) ⊗[R] (∀ α, Q α)) (α : A) (i : ι) :
    piScalarLeft ι (Q α) (piRightHom R R (ι → R) Q x α) i = piScalarLeft ι (∀ α, Q α) x i α := by
  induction x using TensorProduct.inductionOn with
  | tmul y p => simp [piScalarLeft_tmul]
  | add x y hx hy => simp_all

/-- The comparison map is bijective for a free module with a finite basis. -/
private lemma bijective_piRightHom_of_basis {N : Type*} [AddCommGroup N] [Module R N]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R N) : Bijective (piRightHom R R N Q) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine bijective_piRightHom_of_linearEquiv Q b.equivFun.symm ?_
  have key : (piRightHom R R (ι → R) Q : _ → _) =
      (Equiv.piCongrRight fun α => (piScalarLeft ι (Q α)).toEquiv.symm)
        ∘ (Equiv.piComm fun (_ : ι) (α : A) => Q α) ∘ (piScalarLeft ι (∀ α, Q α)) := by
    funext x
    funext α
    simp only [comp_apply, Equiv.piCongrRight_apply, LinearEquiv.coe_toEquiv_symm]
    exact (((piScalarLeft ι (Q α)).toEquiv.symm_apply_eq).2
      (funext fun i => (piScalarLeft_piRightHom Q x α i).symm)).symm
  rw [key]
  exact ((Equiv.piCongrRight fun α => (piScalarLeft ι (Q α)).toEquiv.symm).bijective.comp
    (Equiv.piComm _).bijective).comp (piScalarLeft ι (∀ α, Q α)).bijective

/-- The comparison map `N ⊗[R] R^B → N^B` is bijective for a free module `N` with a finite
basis. -/
private lemma bijective_piScalarRightHom_of_basis (B : Type*) {N : Type*} [AddCommGroup N]
    [Module R N] {ι : Type*} [Finite ι] (b : Module.Basis ι R N) :
    Bijective (piScalarRightHom R R N B) := by
  rw [piScalarRightHom_eq]
  exact (Equiv.piCongrRight fun _ : B => (TensorProduct.rid R N).toEquiv).bijective.comp
    (bijective_piRightHom_of_basis _ b)

end Comparison

/-! ### The two implications with content -/

section Main

variable (R : Type u) [CommRing R]

/-- (1) ⇒ (2): the comparison map is bijective for a finitely presented module. -/
private lemma bijective_piRightHom_of_finitePresentation (M : Type*) [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] {A : Type*} (Q : A → Type*) [∀ α, AddCommGroup (Q α)]
    [∀ α, Module R (Q α)] : Bijective (piRightHom R R M Q) := by
  obtain ⟨n, m, f, g, hf, hex⟩ := Module.FinitePresentation.exists_fin' R M
  refine bijective_of_surjective_of_bijective (f := rTensor (∀ α, Q α) g)
    (g := rTensor (∀ α, Q α) f) (f' := piMap fun α => rTensor (Q α) g)
    (g' := piMap fun α => rTensor (Q α) f) (piRightHom_comp_rTensor Q g)
    (piRightHom_comp_rTensor Q f) ?_ (rTensor_surjective _ hf)
    (surjective_piMap fun α => rTensor_surjective (Q α) hf)
    (exact_piMap fun α => rTensor_exact (Q α) hex hf)
    (bijective_piRightHom_of_basis Q (Pi.basisFun R (Fin m))).2
    (bijective_piRightHom_of_basis Q (Pi.basisFun R (Fin n)))
  rw [← rTensor_comp, hex.linearMap_comp_eq_zero, rTensor_zero]

/-- (4) ⇒ (1): a module for which `M ⊗[R] R^A → M^A` is bijective for every `A : Type v` is
finitely presented. -/
private lemma finitePresentation_of_bijective_piScalarRightHom [Small.{v} R] (M : Type v)
    [AddCommGroup M] [Module R M] (h : ∀ A : Type v, Bijective (piScalarRightHom R R M A)) :
    Module.FinitePresentation R M := by
  have hM : Module.Finite R M :=
    ((Module.Finite.tfae_piRightHom_surjective R M).out 4 1).mp fun A => (h A).2
  -- a finite free module of `Type v` surjecting onto `M`; this is where `Small.{v} R` is used
  obtain ⟨L, _, _, k, b, π, hπ⟩ :
      ∃ (L : Type v) (_ : AddCommGroup L) (_ : Module R L) (k : ℕ)
        (_ : Module.Basis (Fin k) R L) (π : L →ₗ[R] M), Surjective π := by
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
    refine ⟨Fin n → Shrink.{v} R, inferInstance, inferInstance, n,
      (Pi.basisFun R (Fin n)).map
        (LinearEquiv.piCongrRight fun _ => Shrink.linearEquiv R R).symm,
      Fintype.linearCombination R s ∘ₗ
        (LinearEquiv.piCongrRight fun _ => Shrink.linearEquiv R R).toLinearMap, fun x => ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (hs ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule R M)))
    refine ⟨(LinearEquiv.piCongrRight fun _ => Shrink.linearEquiv R R).symm c, ?_⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Fintype.linearCombination_apply]
    exact hc
  have : Module.Free R L := Module.Free.of_basis b
  have : Module.Finite R L := Module.Finite.of_basis b
  refine Module.finitePresentation_of_free_of_surjective π hπ ?_
  -- `ker π` is finitely generated, by Stacks 059J applied to it
  rw [← Module.Finite.iff_fg]
  refine ((Module.Finite.tfae_piRightHom_surjective R (LinearMap.ker π)).out 4 1).mp fun A => ?_
  refine surjective_of_surjective_of_injective
    (f := rTensor (A → R) (LinearMap.ker π).subtype) (g := rTensor (A → R) π)
    (f' := (LinearMap.ker π).subtype.compLeft A) (g' := π.compLeft A)
    (piScalarRightHom_comp_rTensor A _) (piScalarRightHom_comp_rTensor A π)
    (rTensor_exact _ (exact_subtype_ker_map π) hπ) ?_ ?_
    (bijective_piScalarRightHom_of_basis A b).2 (h A).1
  · refine LinearMap.ext fun y => funext fun i => ?_
    simp
  · intro y z hyz
    exact funext fun i => Subtype.ext (by simpa using congrFun hyz i)

end Main

/-- **Stacks 059K.** Let `R` be a commutative ring and `M` an `R`-module. The following are
equivalent: (1) `M` is finitely presented; (2) for every family `Q` of `R`-modules the canonical
map `M ⊗[R] (∀ α, Q α) → ∀ α, M ⊗[R] Q α` is bijective; (3) for every `R`-module `Q` and every
set `A` the canonical map `M ⊗[R] Q^A → (M ⊗[R] Q)^A` is bijective; (4) for every set `A` the
canonical map `M ⊗[R] R^A → M^A` is bijective. -/
@[stacks 059K
  "Test data in the universe of `M`, as in 059J; hence `Small.{v} R`."]
public theorem _root_.Module.FinitePresentation.tfae_piRightHom_bijective (R : Type u) [CommRing R]
    [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] :
    List.TFAE
      [Module.FinitePresentation R M,
        ∀ (A : Type v) (Q : A → Type v) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)],
          Function.Bijective (TensorProduct.piRightHom R R M Q),
        ∀ (A : Type v) (Q : Type v) [AddCommGroup Q] [Module R Q],
          Function.Bijective (TensorProduct.piRightHom R R M fun _ : A ↦ Q),
        ∀ A : Type v, Function.Bijective (TensorProduct.piScalarRightHom R R M A)] := by
  tfae_have 1 → 2 := fun _ A Q _ _ =>
    bijective_piRightHom_of_finitePresentation R M Q
  tfae_have 2 → 3 := fun h A Q _ _ => h A fun _ => Q
  tfae_have 3 → 4 := by
    intro h A
    have h1 : Bijective (piRightHom R R M fun _ : A => Shrink.{v} R) := h A (Shrink.{v} R)
    have h2 : Bijective (piRightHom R R M fun _ : A => R) :=
      bijective_piRightHom_of_linearEquiv_right _ (fun _ => Shrink.linearEquiv R R) h1
    rw [piScalarRightHom_eq]
    exact (Equiv.piCongrRight fun _ : A => (TensorProduct.rid R M).toEquiv).bijective.comp h2
  tfae_have 4 → 1 := finitePresentation_of_bijective_piScalarRightHom R M
  tfae_finish

end DCAG.FinitePresentation.PiComparison

@[expose] public section

end
