/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/Injective/EtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Unramified.Finite

/-!
# Base change of an injective module along an étale homomorphism

Let `A` be a Noetherian ring, `A ⟶ C` a flat homomorphism and `I` an injective `A`-module. Then
`C ⊗ I` is an injective `A`-module. If `A ⟶ C` is moreover formally unramified and essentially of
finite type, for example étale, then `C ⊗ I` is an injective `C`-module.

## Main results

* `Module.Injective.tensorProduct_of_flat`: `C ⊗ I` is an injective `A`-module.
* `Module.Injective.tensorProduct_of_formallyUnramified`: `C ⊗ I` is an injective `C`-module.

## Implementation notes

For the second result, an element `t` of `C ⊗ C` with `t ↦ 1` and `(1 ⊗ c - c ⊗ 1) t = 0` makes
every `C`-module `L` a natural direct summand of the `C`-module `C ⊗ L`.

## References

* [Stacks Project, Tag 09TL](https://stacks.math.columbia.edu/tag/09TL)
-/

@[expose] public section

open TensorProduct

universe u

namespace Module.Injective

variable {A : Type u} [CommRing A] (C : Type u) [CommRing C] [Algebra A C]

/-- Let `A` be Noetherian and `C` flat over `A`. If `I` is an injective `A`-module, then so is
`C ⊗ I`. -/
theorem tensorProduct_of_flat [IsNoetherianRing A] [Module.Flat A C]
    (I : Type u) [AddCommGroup I] [Module A I] [Module.Injective A I] :
    Module.Injective A (C ⊗[A] I) := by
  refine Module.Baer.injective fun 𝔞 g ↦ ?_
  have hI : Module.Baer A I := Module.Baer.of_injective inferInstance
  have : Module.FinitePresentation A 𝔞 := Module.finitePresentation_of_finite A 𝔞
  have hbc := Module.FinitePresentation.isBaseChange_map A 𝔞 I C
  let ρ : (C ⊗[A] A →ₗ[C] C ⊗[A] I) →ₗ[C] (C ⊗[A] 𝔞 →ₗ[C] C ⊗[A] I) :=
    LinearMap.lcomp C (C ⊗[A] I) (𝔞.subtype.baseChange C)
  have hG : LinearMap.liftBaseChange C g ∈ LinearMap.range ρ := by
    refine hbc.inductionOn (motive := fun G ↦ G ∈ LinearMap.range ρ) _ ?_
      (fun s n hn ↦ Submodule.smul_mem _ s hn) (fun n₁ n₂ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    intro f
    obtain ⟨f', hf'⟩ := hI 𝔞 f
    refine ⟨f'.baseChange C, ?_⟩
    have hcomp : f' ∘ₗ 𝔞.subtype = f := LinearMap.ext fun x ↦ hf' x x.2
    change (f'.baseChange C) ∘ₗ (𝔞.subtype.baseChange C) = f.baseChange C
    rw [← LinearMap.baseChange_comp, hcomp]
  obtain ⟨H, hH⟩ := hG
  refine ⟨(H.restrictScalars A) ∘ₗ TensorProduct.mk A C A 1, fun x hx ↦ ?_⟩
  have := LinearMap.congr_fun hH ((1 : C) ⊗ₜ[A] (⟨x, hx⟩ : 𝔞))
  simpa [ρ] using this

section Unramified

variable (L : Type u) [AddCommGroup L] [Module C L] [Module A L] [IsScalarTower A C L]

/-- The action of `C ⊗ C` on `L` with values in `C ⊗ L`, given by `(x ⊗ y) l = x ⊗ y l`. -/
def tensorAct : C ⊗[A] C →ₗ[A] L →ₗ[A] C ⊗[A] L :=
  TensorProduct.lift (LinearMap.mk₂ A (fun x y ↦
      (TensorProduct.mk A C L x) ∘ₗ ((LinearMap.lsmul C L y).restrictScalars A))
    (fun x x' y ↦ by ext l; simp)
    (fun a x y ↦ by ext l; simp [TensorProduct.smul_tmul'])
    (fun x y y' ↦ by ext l; simp [TensorProduct.tmul_add])
    (fun a x y ↦ by ext l; simp))

variable {C L}

/-- The action of `x ⊗ y` sends `l` to `x ⊗ y l`. -/
theorem tensorAct_tmul (x y : C) (l : L) : tensorAct C L (x ⊗ₜ[A] y) l = x ⊗ₜ[A] (y • l) := by
  simp [tensorAct]

/-- The action of `w (1 ⊗ c)` on `l` is that of `w` on `c l`. -/
theorem tensorAct_mul_one_tmul (w : C ⊗[A] C) (c : C) (l : L) :
    tensorAct C L (w * ((1 : C) ⊗ₜ[A] c)) l = tensorAct C L w (c • l) := by
  induction w using TensorProduct.inductionOn <;>
    simp_all [tensorAct_tmul, mul_smul, add_mul]

/-- The action of `w (c ⊗ 1)` on `l` is `c` times that of `w`. -/
theorem tensorAct_mul_tmul_one (w : C ⊗[A] C) (c : C) (l : L) :
    tensorAct C L (w * (c ⊗ₜ[A] (1 : C))) l = c • tensorAct C L w l := by
  induction w using TensorProduct.inductionOn <;>
    simp_all [tensorAct_tmul, TensorProduct.smul_tmul', mul_comm, add_mul]

/-- The multiplication `C ⊗ L ⟶ L` sends `w l` to `μ(w) l`, where `μ : C ⊗ C ⟶ C` is the
multiplication. -/
theorem liftBaseChange_tensorAct (w : C ⊗[A] C) (l : L) :
    LinearMap.liftBaseChange C ((LinearMap.id : L →ₗ[C] L).restrictScalars A)
      (tensorAct C L w l) = Algebra.TensorProduct.lmul' A w • l := by
  induction w using TensorProduct.inductionOn <;>
    simp_all [tensorAct_tmul, mul_smul, add_smul]

/-- The action of `C ⊗ C` is natural in the `C`-module `L`. -/
theorem tensorAct_naturality {L' : Type u} [AddCommGroup L'] [Module C L'] [Module A L']
    [IsScalarTower A C L'] (f : L →ₗ[C] L') (w : C ⊗[A] C) (l : L) :
    tensorAct C L' w (f l) = (f.restrictScalars A).lTensor C (tensorAct C L w l) := by
  induction w using TensorProduct.inductionOn <;> simp_all [tensorAct_tmul]

variable (C L) in
/-- The `C`-linear map `L ⟶ C ⊗ L`, `l ↦ t l`, given by an element `t` of `C ⊗ C` with
`(1 ⊗ c - c ⊗ 1) t = 0` for all `c`. -/
def tensorSection (t : C ⊗[A] C) (ht : ∀ c : C, ((1 : C) ⊗ₜ[A] c - c ⊗ₜ[A] (1 : C)) * t = 0) :
    L →ₗ[C] C ⊗[A] L where
  toFun := tensorAct C L t
  map_add' := (tensorAct C L t).map_add
  map_smul' c l := by
    have h : t * ((1 : C) ⊗ₜ[A] c) = t * (c ⊗ₜ[A] (1 : C)) := by
      have := ht c
      rw [sub_mul, sub_eq_zero] at this
      rw [mul_comm, this, mul_comm]
    change tensorAct C L t (c • l) = c • tensorAct C L t l
    rw [← tensorAct_mul_one_tmul, h, tensorAct_mul_tmul_one]

variable [IsNoetherianRing A] [Module.Flat A C] [Algebra.FormallyUnramified A C]
  [Algebra.EssFiniteType A C]

omit [IsNoetherianRing A] [Module.Flat A C] [Algebra.FormallyUnramified A C]
  [Algebra.EssFiniteType A C] in
/-- If `h` extends `g` along `f` over `A`, then the `C`-linear map `C ⊗ Y ⟶ N` given by `h` extends
that given by `g`. -/
private theorem liftBaseChange_lTensor {X Y N : Type*} [AddCommGroup X] [Module C X] [Module A X]
    [IsScalarTower A C X] [AddCommGroup Y] [Module C Y] [Module A Y] [IsScalarTower A C Y]
    [AddCommGroup N] [Module C N] [Module A N] [IsScalarTower A C N] {f : X →ₗ[C] Y}
    {g : X →ₗ[C] N} {h : Y →ₗ[A] N} (hh : ∀ x, h (f x) = g x) (w : C ⊗[A] X) :
    LinearMap.liftBaseChange C h ((f.restrictScalars A).lTensor C w) =
      g (LinearMap.liftBaseChange C ((LinearMap.id : X →ₗ[C] X).restrictScalars A) w) := by
  induction w using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.restrictScalars_apply, LinearMap.id_apply, map_smul, hh]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable (C) in
/-- Let `A` be Noetherian, and let `A ⟶ C` be flat, formally unramified and essentially of finite
type. If `I` is an injective `A`-module, then `C ⊗ I` is an injective `C`-module. -/
theorem tensorProduct_of_formallyUnramified
    (I : Type u) [AddCommGroup I] [Module A I] [Module.Injective A I] :
    Module.Injective C (C ⊗[A] I) where
  out X Y _ _ _ _ f hf g := by
    obtain ⟨t, ht, ht1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct
      (R := A) (S := C)).1 inferInstance
    let : Module A X := Module.compHom X (algebraMap A C)
    let : Module A Y := Module.compHom Y (algebraMap A C)
    have : IsScalarTower A C X := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : IsScalarTower A C Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have hA := tensorProduct_of_flat (A := A) C I
    obtain ⟨h₀, hh₀⟩ := Module.Injective.out (R := A) (Q := C ⊗[A] I) (f.restrictScalars A) hf
      (g.restrictScalars A)
    refine ⟨(LinearMap.liftBaseChange C h₀) ∘ₗ tensorSection C Y t ht, fun x ↦ ?_⟩
    change LinearMap.liftBaseChange C h₀ (tensorAct C Y t (f x)) = g x
    rw [tensorAct_naturality f t x]
    rw [liftBaseChange_lTensor (C := C) (f := f) (g := g) hh₀,
      liftBaseChange_tensorAct, ht1, one_smul]

end Unramified

end Module.Injective
