/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Objects which dualize the morphisms into another object

Let `O` and `A` be objects of a preadditive category.  We say that `O` is dualizing for `A` if every
additive map $\operatorname{Hom}(O, A) \to \operatorname{Hom}(O, O)$ which is linear over the
endomorphisms of `O` is the composition with a unique morphism `A ⟶ O`.  In a `k`-linear category in
which the endomorphisms of `O` are the scalars, $\operatorname{Hom}(A, O)$ is then the dual of
$\operatorname{Hom}(O, A)$.

## Main definitions

* `CategoryTheory.IsHomDualizing`

## Main results

* `CategoryTheory.IsHomDualizing.map`: fully faithful additive functors preserve the property.
* `CategoryTheory.IsHomDualizing.of_corepresentable`: a criterion for a functor to modules.
* `CategoryTheory.IsHomDualizing.bijective_dual`: the duality of the morphisms.
* `CategoryTheory.exists_dual_bijective_of_isHomDualizing`: the duality along a functor.
-/

@[expose] public section

namespace CategoryTheory

universe w v v' u u'

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D]

/-- `O` is **dualizing for** `A`: every additive map
$\psi \colon \operatorname{Hom}(O, A) \to \operatorname{Hom}(O, O)$ which is linear over the
endomorphisms of `O` is the composition with a unique morphism `A ⟶ O`. -/
def IsHomDualizing (O A : C) : Prop :=
  ∀ ψ : (O ⟶ A) →+ (O ⟶ O), (∀ (e : O ⟶ O) (s : O ⟶ A), ψ (e ≫ s) = e ≫ ψ s) →
    ∃! φ : A ⟶ O, ∀ s, ψ s = s ≫ φ

namespace IsHomDualizing

/-- A fully faithful additive functor preserves the property. -/
theorem map (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] {O A : C} (h : IsHomDualizing O A) :
    IsHomDualizing (F.obj O) (F.obj A) := fun ψ hψ ↦ by
  let ψ' : (O ⟶ A) →+ (O ⟶ O) :=
    { toFun s := F.preimage (ψ (F.map s))
      map_zero' := F.map_injective (by simp)
      map_add' s t := F.map_injective (by simp) }
  have hψ' (s : O ⟶ A) : F.map (ψ' s) = ψ (F.map s) := F.map_preimage _
  obtain ⟨φ, hφ, hu⟩ := h ψ' fun e s ↦ F.map_injective (by simp [hψ', hψ])
  refine ⟨F.map φ, fun s ↦ ?_, fun φ' h' ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := F.map_surjective s
    rw [← hψ', hφ, F.map_comp]
  · obtain ⟨φ', rfl⟩ := F.map_surjective φ'
    exact congrArg F.map (hu φ' fun s ↦ F.map_injective (by rw [hψ', h', F.map_comp]))

/-- The property depends only on the isomorphism classes of `O` and `A`. -/
theorem of_iso {O O' A A' : C} (h : IsHomDualizing O A) (i : O ≅ O') (j : A ≅ A') :
    IsHomDualizing O' A' := fun ψ hψ ↦ by
  let ψ' : (O ⟶ A) →+ (O ⟶ O) :=
    { toFun s := i.hom ≫ ψ (i.inv ≫ s ≫ j.hom) ≫ i.inv
      map_zero' := by simp
      map_add' s t := by simp }
  obtain ⟨φ, hφ, hu⟩ := h ψ' fun e s ↦ by
    change i.hom ≫ ψ _ ≫ i.inv = e ≫ i.hom ≫ ψ _ ≫ i.inv
    have : i.inv ≫ (e ≫ s) ≫ j.hom = (i.inv ≫ e ≫ i.hom) ≫ i.inv ≫ s ≫ j.hom := by simp
    rw [this, hψ]
    simp
  refine ⟨j.inv ≫ φ ≫ i.hom, fun s ↦ ?_, fun φ' h' ↦ ?_⟩
  · have := hφ (i.hom ≫ s ≫ j.inv)
    simp only [ψ', AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [← cancel_epi i.hom, ← cancel_mono i.inv]
    simpa using this
  · have := hu (j.hom ≫ φ' ≫ i.inv) fun s ↦ by
      change i.hom ≫ ψ _ ≫ i.inv = _
      simp [h']
    simp [← this]

/-- Let `H` be an additive functor to modules over a commutative ring and `o` an element of `H(O)`
such that `H(O)` and `H(A)` are the sets of morphisms from `O`, by `s ↦ H(s)(o)`, and such that the
morphisms `A ⟶ O` are the linear maps `H(A) → H(O)`.  Then `O` is dualizing for `A`. -/
theorem of_corepresentable {R : Type*} [CommRing R] (H : C ⥤ ModuleCat.{w} R) [H.Additive]
    {O A : C} (o : H.obj O)
    (h₁ : Function.Bijective fun s : O ⟶ O ↦ (H.map s).hom o)
    (h₂ : Function.Bijective fun s : O ⟶ A ↦ (H.map s).hom o)
    (h₃ : Function.Bijective fun φ : A ⟶ O ↦ H.map φ) : IsHomDualizing O A := fun ψ hψ ↦ by
  let e₂ := Equiv.ofBijective _ h₂
  have he₂ (s : O ⟶ A) : e₂.symm ((H.map s).hom o) = s := e₂.symm_apply_apply s
  have he₂' (x : H.obj A) : (H.map (e₂.symm x)).hom o = x := e₂.apply_symm_apply x
  let g : H.obj A →ₗ[R] H.obj O :=
    { toFun x := (H.map (ψ (e₂.symm x))).hom o
      map_add' x y := by
        have : e₂.symm (x + y) = e₂.symm x + e₂.symm y := h₂.1 (by simp [he₂'])
        simp [this]
      map_smul' r x := by
        obtain ⟨t, ht⟩ := h₁.2 (r • o)
        have ht : (H.map t).hom o = r • o := ht
        have : e₂.symm (r • x) = t ≫ e₂.symm x := h₂.1 (by simp [he₂', ht])
        simp [this, hψ, ht] }
  obtain ⟨φ, hφ⟩ := h₃.2 (ModuleCat.ofHom g)
  have hφ : H.map φ = ModuleCat.ofHom g := hφ
  refine ⟨φ, fun s ↦ h₁.1 ?_, fun φ' h' ↦ h₃.1 ?_⟩
  · simp [hφ, g, he₂]
  · refine Eq.trans ?_ hφ.symm
    ext x
    have h := congrArg (fun t ↦ (H.map t).hom o) (h' (e₂.symm x))
    simp only [H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, he₂'] at h
    exact h.symm

end IsHomDualizing

end Preadditive

section Linear

/-- A fully faithful linear functor preserves the objects whose endomorphisms are the scalars. -/
theorem Functor.bijective_toSpanSingleton_id_obj {k C D : Type*} [Semiring k]
    [Category* C] [Category* D] [Preadditive C] [Preadditive D] [CategoryTheory.Linear k C]
    [CategoryTheory.Linear k D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Linear k] {M : C}
    (h : Function.Bijective (LinearMap.toSpanSingleton k (M ⟶ M) (𝟙 M))) :
    Function.Bijective (LinearMap.toSpanSingleton k (F.obj M ⟶ F.obj M) (𝟙 (F.obj M))) := by
  have key : ⇑(LinearMap.toSpanSingleton k (F.obj M ⟶ F.obj M) (𝟙 (F.obj M))) =
      (fun f : M ⟶ M ↦ F.map f) ∘ LinearMap.toSpanSingleton k (M ⟶ M) (𝟙 M) := by
    funext a
    simp [F.map_smul]
  rw [key]
  exact ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective _ _).comp h

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Let `O` be an object of a `k`-linear category with $\operatorname{End}(O) = k$, and dualizing
for `A`.  Then the composition identifies $\operatorname{Hom}(A, O)$ with the dual of
$\operatorname{Hom}(O, A)$. -/
theorem IsHomDualizing.bijective_dual {O A : C} (h : IsHomDualizing O A)
    (hO : Function.Bijective (LinearMap.toSpanSingleton k (O ⟶ O) (𝟙 O))) :
    Function.Bijective fun φ : A ⟶ O ↦
      ((LinearEquiv.ofBijective _ hO).symm.toLinearMap ∘ₗ Linear.rightComp k O φ :
        Module.Dual k (O ⟶ A)) := by
  let e := LinearEquiv.ofBijective _ hO
  have he (a : k) : e a = a • 𝟙 O := rfl
  refine ⟨fun φ φ' hφ ↦ ?_, fun f ↦ ?_⟩
  · have hs (s : O ⟶ A) : s ≫ φ = s ≫ φ' := e.symm.injective (LinearMap.congr_fun hφ s)
    exact (h (Linear.rightComp k O φ').toAddMonoidHom fun t s ↦ Category.assoc _ _ _).unique
      (fun s ↦ (hs s).symm) fun s ↦ rfl
  · obtain ⟨φ, hφ, -⟩ := h (e.toLinearMap ∘ₗ f).toAddMonoidHom fun t s ↦ by
      obtain ⟨a, rfl⟩ := e.surjective t
      simp [he, smul_smul, mul_comm]
    exact ⟨φ, LinearMap.ext fun s ↦ (e.symm_apply_eq).2 (hφ s).symm⟩

/-- **Duality along a functor.**  Let `F : C ⥤ D` be a `k`-linear functor, `O` and `ω` objects of
`C` and `O'` an object of `D` with $\operatorname{End}(O') = k$, and let `u : O' ⟶ F(O)` and
`ε : F(ω) ⟶ O'` be morphisms.  There is a linear form `t` on $\operatorname{Hom}(O, ω)$ such that
$g \mapsto (s \mapsto t(s ≫ g))$ is a bijection from $\operatorname{Hom}(K, ω)$ to the dual of
$\operatorname{Hom}(O, K)$ for each `K` such that `u` induces a bijection
$\operatorname{Hom}(O, K) → \operatorname{Hom}(O', F(K))$, `ε` induces a bijection
$\operatorname{Hom}(K, ω) → \operatorname{Hom}(F(K), O')$ and `O'` is dualizing for `F(K)`. -/
theorem exists_dual_bijective_of_isHomDualizing {D : Type*} [Category* D] [Preadditive D]
    [Linear k D] (F : C ⥤ D) [F.Additive] [F.Linear k] {O ω : C} {O' : D}
    (hO' : Function.Bijective (LinearMap.toSpanSingleton k (O' ⟶ O') (𝟙 O'))) (u : O' ⟶ F.obj O)
    (ε : F.obj ω ⟶ O') :
    ∃ t : Module.Dual k (O ⟶ ω), ∀ K : C,
      Function.Bijective (fun s : O ⟶ K ↦ u ≫ F.map s) →
      Function.Bijective (fun g : K ⟶ ω ↦ F.map g ≫ ε) → IsHomDualizing O' (F.obj K) →
        Function.Bijective fun g : K ⟶ ω ↦
          (t ∘ₗ Linear.rightComp k O g : Module.Dual k (O ⟶ K)) := by
  let e := LinearEquiv.ofBijective _ hO'
  let η (K : C) : (O ⟶ K) →ₗ[k] (O' ⟶ F.obj K) :=
    Linear.leftComp k _ u ∘ₗ F.mapLinearMap k
  refine ⟨e.symm.toLinearMap ∘ₗ Linear.rightComp k _ ε ∘ₗ η ω, fun K hη hε hK ↦ ?_⟩
  let ηK := LinearEquiv.ofBijective (η K) hη
  refine (Function.Bijective.of_comp_iff' (ηK.symm.dualMap.bijective) _).1 ?_
  convert (hK.bijective_dual hO').comp hε using 1
  funext g
  refine LinearMap.ext fun s ↦ ?_
  obtain ⟨s, rfl⟩ := ηK.surjective s
  have h : ηK s = u ≫ F.map s := rfl
  have h' : ηK.symm (u ≫ F.map s) = s := ηK.symm_apply_apply s
  simp [e, η, h, h', LinearEquiv.dualMap_apply]

end Linear

end CategoryTheory
