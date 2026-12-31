/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/DualizingModulesQuasi/FlatAlgebraBaseChange/
Bijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Pure
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.BaseChange
import Mathlib.Tactic.Polynomial.Basic
import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
import SchemeTheory.DiscriminantsAndDifferents.DualizingComposition.Factorizations
import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleChange

/-!
# Arbitrary base change of the dualizing module of a flat quasi-finite algebra

Let `A` be a Noetherian ring, `B` a flat quasi-finite `A`-algebra with a finite-open factorization
`A → C → B`, and `A → A₁` a ring map. Then the base change map `(A₁ ⊗_A B) ⊗_B ω_{B/A} ⟶ ω_{B₁/A₁}`,
where `B₁ = A₁ ⊗_A B`, is an isomorphism.

As `ω_{B/A} = Hom_A(C, A) ⊗_C B`, the question is whether `Hom_A(C, A)` commutes with `A → A₁`
after a
further base change to `B₁`. This is seen locally on `Spec B`: there are an étale `A`-algebra `A'`
and an
idempotent of `A' ⊗_A B` whose localization `D` is finite projective over `A'`. It is also the
localization of `A' ⊗_A C` at an idempotent, and over `D` the linear forms on `C` become
`Hom_{A'}(D, A')`, which commutes with every base change.

## Main definitions

* `DCAG.Discriminant.dualizingModule.baseChangeLinearMap`: the linear map induced by the canonical
  base change map on the tensor product with the base-changed algebra.

## Main results

* `DCAG.Discriminant.dualizingModule.baseChangeLinearMap_bijective`: for a flat quasi-finite algebra
  over a Noetherian ring this map is bijective.

## References

* [Stacks Project, Tag 0BVF](https://stacks.math.columbia.edu/tag/0BVF)
* [Stacks Project, Tag 0BVB](https://stacks.math.columbia.edu/tag/0BVB)
-/

@[expose] public section

open Module
open scoped TensorProduct

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-- A finite projective module has a dual basis. -/
private theorem exists_dual_basis (A C : Type*) [CommRing A] [AddCommGroup C] [Module A C]
    [Module.Finite A C] [Module.Projective A C] :
    ∃ (n : ℕ) (g : Fin n → Dual A C) (m : Fin n → C), ∀ c, c = ∑ j, g j c • m j := by
  obtain ⟨n, p, i, _, _, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective A C
  exact ⟨n, fun j ↦ LinearMap.proj j ∘ₗ i, fun j ↦ p fun k ↦ if j = k then 1 else 0, fun c ↦
    (LinearMap.congr_fun hpi c).symm.trans (p.pi_apply_eq_sum_univ (i c))⟩

section Dual

variable {A S C T : Type*} [CommRing A] [CommRing S] [CommRing C] [CommRing T]
  [Algebra A S] [Algebra A C] [Algebra S T] [Algebra C T] [Algebra A T]
  [IsScalarTower A S T] [IsScalarTower A C T]

private instance (A C : Type*) [CommRing A] [CommRing C] [Algebra A C] :
    IsScalarTower A C (Dual A C) :=
  .of_algebraMap_smul fun a f ↦ LinearMap.ext fun x ↦ by
    rw [algebraDualModule_smul_apply, ← Algebra.smul_def, map_smul, LinearMap.smul_apply]

private theorem isBaseChange_algebraMap [Algebra.IsPushout A S C T] :
    IsBaseChange S (IsScalarTower.toAlgHom A C T).toLinearMap :=
  Algebra.IsPushout.out

private theorem dual_ext (C : Type*) [CommRing C] [Algebra A C] [Algebra C T] [IsScalarTower A C T]
    [Algebra.IsPushout A S C T] {φ ψ : Dual S T}
    (h : ∀ c : C, φ (algebraMap C T c) = ψ (algebraMap C T c)) : φ = ψ :=
  (isBaseChange_algebraMap (A := A) (C := C)).algHom_ext φ ψ h

/-- The extension of an `A`-linear form on `C` to an `S`-linear form on `T = S ⊗_A C`. -/
private noncomputable def extend (S T : Type*) [CommRing S] [CommRing T] [Algebra A S] [Algebra S T]
    [Algebra C T] [Algebra A T] [IsScalarTower A S T] [IsScalarTower A C T]
    [Algebra.IsPushout A S C T] (f : Dual A C) : Dual S T :=
  (isBaseChange_algebraMap (A := A) (S := S) (C := C) (T := T)).toDual f

private theorem extend_algebraMap [Algebra.IsPushout A S C T] (f : Dual A C) (c : C) :
    extend S T f (algebraMap C T c) = algebraMap A S (f c) :=
  isBaseChange_algebraMap.toDual_comp_apply f c

variable [Module C (Dual S T)] [IsScalarTower C T (Dual S T)]

omit [Algebra A S] [Algebra A C] [Algebra A T] [IsScalarTower A S T] [IsScalarTower A C T] in
private theorem smul_dual_apply (c : C) (φ : Dual S T) (t : T) :
    (c • φ) t = φ (algebraMap C T c * t) := by
  rw [← algebraMap_smul T c φ, algebraDualModule_smul_apply]

/-- The extension of linear forms, as a `C`-linear map. -/
private noncomputable def dualMap [Algebra.IsPushout A S C T] : Dual A C →ₗ[C] Dual S T where
  toFun := extend S T
  map_add' := map_add _
  map_smul' c f := dual_ext (A := A) C fun x ↦ by
    rw [extend_algebraMap, algebraDualModule_smul_apply, RingHom.id_apply, smul_dual_apply,
      ← map_mul, extend_algebraMap]

private theorem isBaseChange_dualMap_of_equiv [Algebra.IsPushout A S C T]
    (e : S ⊗[A] Dual A C ≃ₗ[S] Dual S T)
    (h : ∀ f c, e (1 ⊗ₜ f) (algebraMap C T c) = algebraMap A S (f c)) :
    IsBaseChange T (dualMap (A := A) (S := S) (C := C) (T := T)) := by
  have : IsScalarTower S T (Dual S T) := inferInstance
  have : IsScalarTower A C (Dual S T) := .of_algebraMap_smul fun a φ ↦ LinearMap.ext fun t ↦ by
    rw [smul_dual_apply, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
      LinearMap.map_smul_of_tower, LinearMap.smul_apply]
  refine .of_isPushout (R := A) (S := S) (.of_equiv e fun f ↦ dual_ext (A := A) C fun c ↦ ?_)
  rw [h]
  exact (extend_algebraMap f c).symm

private theorem isBaseChange_dualMap_of_flat [Algebra.IsPushout A S C T] [Module.Flat A S]
    [Module.FinitePresentation A C] :
    IsBaseChange T (dualMap (A := A) (S := S) (C := C) (T := T)) := by
  refine isBaseChange_dualMap_of_equiv ((Module.FinitePresentation.isBaseChange_map A C A S).equiv
    ≪≫ₗ
    (LinearEquiv.arrowCongr (Algebra.IsPushout.equiv A S C T).toLinearEquiv
      (TensorProduct.AlgebraTensorModule.rid A S S))) fun f c ↦ ?_
  have h : (Algebra.IsPushout.equiv A S C T).symm (algebraMap C T c) = 1 ⊗ₜ c :=
    Algebra.IsPushout.equiv_symm_algebraMap_right ..
  rw [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul, LinearEquiv.arrowCongr_apply]
  change TensorProduct.AlgebraTensorModule.rid A S S (LinearMap.baseChange S f
    ((Algebra.IsPushout.equiv A S C T).symm (algebraMap C T c))) = _
  rw [h, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
    Algebra.algebraMap_eq_smul_one]

private theorem isBaseChange_dualMap_of_projective [Algebra.IsPushout A S C T] [Module.Finite A C]
    [Module.Projective A C] :
    IsBaseChange T (dualMap (A := A) (S := S) (C := C) (T := T)) := by
  obtain ⟨n, g, m, key⟩ := exists_dual_basis A C
  let hj := isBaseChange_algebraMap (A := A) (S := S) (C := C) (T := T)
  let u : S ⊗[A] Dual A C →ₗ[S] Dual S T :=
    TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.toSpanSingleton S (Dual A C →ₗ[A] Dual S T) hj.toDual).restrictScalars S)
  have hu (s : S) (f : Dual A C) (c : C) :
      u (s ⊗ₜ f) (algebraMap C T c) = s * algebraMap A S (f c) := by
    simp only [u, TensorProduct.AlgebraTensorModule.lift_tmul]
    exact congrArg (s * ·) (hj.toDual_comp_apply f c)
  let v : Dual S T →ₗ[S] S ⊗[A] Dual A C :=
    { toFun := fun φ ↦ ∑ j, φ (algebraMap C T (m j)) ⊗ₜ g j
      map_add' := by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := by simp [TensorProduct.smul_tmul', Finset.smul_sum] }
  have huv : u ∘ₗ v = .id := LinearMap.ext fun φ ↦ dual_ext (A := A) C fun c ↦ by
    simp only [LinearMap.comp_apply, v, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      LinearMap.sum_apply, hu, LinearMap.id_apply]
    conv_rhs => rw [key c, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A C T,
      IsScalarTower.algebraMap_apply A S T, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hvu : v ∘ₗ u = .id := TensorProduct.AlgebraTensorModule.ext fun s f ↦ by
    have hf : f = ∑ j, f (m j) • g j := LinearMap.ext fun c ↦ by
      conv_lhs => rw [key c]
      simp [mul_comm]
    change ∑ j, u (s ⊗ₜ f) (algebraMap C T (m j)) ⊗ₜ g j = s ⊗ₜ f
    conv_rhs => rw [hf, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hu, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
  exact isBaseChange_dualMap_of_equiv (.ofLinearMap u v huv hvu) fun f c ↦ (hu 1 f c).trans
    (one_mul _)

end Dual

section Away

variable {A C D : Type*} [CommRing A] [CommRing C] [CommRing D] [Algebra A C] [Algebra C D]
  [Algebra A D] [IsScalarTower A C D] {ε : C}

omit [Algebra A C] [CommRing A] [Algebra A D] [IsScalarTower A C D] in
private theorem algebraMap_eq_one_of_isIdempotentElem (hε : IsIdempotentElem ε)
    [IsLocalization.Away ε D] : algebraMap C D ε = 1 := by
  have h := congrArg (algebraMap C D) hε
  rw [map_mul] at h
  exact (IsLocalization.Away.algebraMap_isUnit (S := D) ε).mul_eq_left.mp h

omit [Algebra A C] [CommRing A] [Algebra A D] [IsScalarTower A C D] in
private theorem algebraMap_surjective_of_isIdempotentElem (hε : IsIdempotentElem ε)
    [IsLocalization.Away ε D] : Function.Surjective (algebraMap C D) := fun d ↦ by
  obtain ⟨n, c, h⟩ := IsLocalization.Away.surj ε d
  exact ⟨c, by rw [← h, algebraMap_eq_one_of_isIdempotentElem hε, one_pow, mul_one]⟩

/-- The section `d ↦ ε c` of the localization `C → D` at an idempotent `ε`. -/
private theorem exists_section (hε : IsIdempotentElem ε) [IsLocalization.Away ε D] :
    ∃ s : D →ₗ[C] C, ∀ c, s (algebraMap C D c) = ε * c := by
  have hs := algebraMap_surjective_of_isIdempotentElem (D := D) hε
  let π := Algebra.linearMap C D
  refine ⟨(Submodule.liftQ π.ker (LinearMap.mulLeft C ε) fun c hc ↦ ?_) ∘ₗ
    (π.quotKerEquivOfSurjective hs).symm.toLinearMap, fun c ↦ ?_⟩
  · obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := D) ε
      (show algebraMap C D c = algebraMap C D 0 from hc.trans (map_zero _).symm)
    rw [mul_zero] at hn
    cases n with
    | zero => rw [pow_zero, one_mul] at hn; simp [hn]
    | succ n => rwa [hε.pow_succ_eq] at hn
  · have h : (π.quotKerEquivOfSurjective hs).symm (algebraMap C D c) = Submodule.Quotient.mk c :=
      (LinearEquiv.symm_apply_eq _).mpr rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply,
      LinearMap.mulLeft_apply]

variable [Module C (Dual A D)] [IsScalarTower C D (Dual A D)]

/-- A linear form `f` on `C` gives the form `c ↦ f (ε c)` on the localization of `C` at `ε`. -/
private theorem exists_dual_away (hε : IsIdempotentElem ε) [IsLocalization.Away ε D] :
    ∃ σ : Dual A C →ₗ[C] Dual A D, ∀ f c, σ f (algebraMap C D c) = f (ε * c) := by
  obtain ⟨s, hs⟩ := exists_section (D := D) hε
  exact ⟨
    { toFun := fun f ↦ f ∘ₗ s.restrictScalars A
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c f ↦ LinearMap.ext fun d ↦ by
        rw [RingHom.id_apply, smul_dual_apply, ← Algebra.smul_def]
        exact congrArg f (s.map_smul c d).symm }, fun f c ↦ congrArg f (hs c)⟩

/-- Linear forms on the localization of `C` at an idempotent `ε`: they are the localization of the
linear forms on `C`. -/
private theorem exists_isBaseChange_dual_away (hε : IsIdempotentElem ε) [IsLocalization.Away ε D] :
    ∃ σ : Dual A C →ₗ[C] Dual A D, IsBaseChange D σ ∧ ∀ f c, σ f (algebraMap C D c) = f (ε * c) :=
      by
  obtain ⟨σ, hσ⟩ := exists_dual_away (A := A) (D := D) hε
  have hsurj := algebraMap_surjective_of_isIdempotentElem (D := D) hε
  have h1 := algebraMap_eq_one_of_isIdempotentElem (D := D) hε
  let π : C →ₗ[A] D := (IsScalarTower.toAlgHom A C D).toLinearMap
  let u : D ⊗[C] Dual A C →ₗ[D] Dual A D :=
    TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.toSpanSingleton D (Dual A C →ₗ[C] Dual A D) σ).restrictScalars D)
  have hu (d : D) (f : Dual A C) : u (d ⊗ₜ f) = d • σ f := rfl
  have hbij : Function.Bijective u := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ 1 ⊗ₜ (g ∘ₗ π), fun z ↦ ?_, fun g ↦ ?_⟩
    · induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        dsimp only at hx hy ⊢
        rw [map_add, LinearMap.add_comp, TensorProduct.tmul_add, hx, hy]
      | tmul d f =>
        obtain ⟨c, rfl⟩ := hsurj d
        have : (u (algebraMap C D c ⊗ₜ f)) ∘ₗ π = (ε * c) • f := LinearMap.ext fun x ↦ by
          change (algebraMap C D c • σ f) (algebraMap C D x) = _
          rw [algebraDualModule_smul_apply, ← map_mul, hσ, algebraDualModule_smul_apply, mul_assoc]
        dsimp only
        rw [this, ← TensorProduct.smul_tmul, Algebra.smul_def, map_mul, h1, one_mul, mul_one]
    · refine LinearMap.ext fun d ↦ ?_
      obtain ⟨c, rfl⟩ := hsurj d
      rw [hu, one_smul, hσ]
      change g (algebraMap C D (ε * c)) = _
      rw [map_mul, h1, one_mul]
  exact ⟨σ, .of_equiv (.ofBijective u hbij) fun f ↦ (hu 1 f).trans (one_smul _ _), hσ⟩

end Away

section Local

variable {A A' A₁ A₂ C C' C₁ C₂ D D₂ : Type*} [CommRing A] [CommRing A'] [CommRing A₁] [CommRing A₂]
  [CommRing C] [CommRing C'] [CommRing C₁] [CommRing C₂] [CommRing D] [CommRing D₂]
  [Algebra A A'] [Algebra A C] [Algebra A C'] [Algebra A' C'] [Algebra C C'] [Algebra A' D]
  [Algebra C D] [Algebra C' D] [IsScalarTower A A' C'] [IsScalarTower A C C']
  [IsScalarTower A' C' D] [IsScalarTower C C' D] [Algebra.IsPushout A A' C C'] {ε : C'}

/-- After a flat base change `A → A'` and the localization at an idempotent `ε` of `C' = A' ⊗_A C`,
the linear forms on `C` become those on `D = C'[1/ε]`. -/
private theorem exists_isBaseChange_dual_flat_away [Module.Flat A A']
    [Module.FinitePresentation A C]
    [Module C (Dual A' D)] [IsScalarTower C D (Dual A' D)]
    (hε : IsIdempotentElem ε) [IsLocalization.Away ε D] :
    ∃ θ : Dual A C →ₗ[C] Dual A' D, IsBaseChange D θ ∧
      ∀ f x, θ f (algebraMap C' D x) = extend A' C' f (ε * x) := by
  let : Module C (Dual A' C') := Module.compHom _ (algebraMap C C')
  have : IsScalarTower C C' (Dual A' C') := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module C' (Dual A' D) := Module.compHom _ (algebraMap C' D)
  have : IsScalarTower C' D (Dual A' D) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower C C' (Dual A' D) := .of_algebraMap_smul fun c φ ↦ by
    rw [← algebraMap_smul D, ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  obtain ⟨σ, hσ, h⟩ := exists_isBaseChange_dual_away (A := A') (D := D) hε
  exact ⟨σ.restrictScalars C ∘ₗ dualMap (S := A') (T := C'), isBaseChange_dualMap_of_flat.comp hσ,
    fun f x ↦ h _ x⟩

end Local

section Etale

universe u v w

/-- Étale-locally on `A`, a flat quasi-finite algebra `B` over a Noetherian ring has around each of
its primes a component that is finite projective. -/
private theorem exists_etale_projective {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] [Module.Flat A B] [Algebra.FiniteType A B]
    [Algebra.QuasiFinite A B] (q : Ideal B) [q.IsPrime] :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (e : A' ⊗[A] B)
      (Q : Ideal (A' ⊗[A] B)), IsIdempotentElem e ∧ Module.Finite A' (Localization.Away e) ∧
      Module.Projective A' (Localization.Away e) ∧ Q.IsPrime ∧ e ∉ Q ∧
      Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B).toRingHom = q := by
  let p := q.under A
  obtain ⟨A', _, _, _, p', _, _, n, e, he, _, _, _, hres, hfin, _, _, hlast⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_finite_not_quasiFiniteAt (R := A) (S := B) p
  let Q := (Ideal.fiberIsoOfBijectiveResidueField (S := B) hres).symm
    ⟨q, inferInstance, inferInstance⟩
  have hQ := Q.2.1
  have hlast : e (Fin.last n) ∈ Q.1 := by
    by_contra h
    exact hlast Q.1 Q.2.2 h inferInstance
  obtain ⟨i, hi⟩ : ∃ i, e i ∉ Q.1 := by
    by_contra h
    push Not at h
    exact Q.2.1.ne_top ((Ideal.eq_top_iff_one _).mpr (he.complete ▸ Q.1.sum_mem fun i _ ↦ h i))
  obtain ⟨j, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
  swap; · exact absurd hlast hi
  have := hfin j
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing A A'
  have : Module.Flat (A' ⊗[A] B) (Localization.Away (e j.castSucc)) :=
    IsLocalization.flat _ (.powers (e j.castSucc))
  have : Module.Flat A' (Localization.Away (e j.castSucc)) := .trans _ (A' ⊗[A] B) _
  have := Module.finitePresentation_of_finite A' (Localization.Away (e j.castSucc))
  exact ⟨A', _, _, ‹_›, _, Q.1, he.idem _, hfin j, Module.Flat.projective_of_finitePresentation,
    hQ, hi, Ideal.comap_fiberIsoOfBijectiveResidueField_symm hres _⟩

/-- A finite algebra that is flat and an epimorphism over a Noetherian ring is its localization at
an idempotent. -/
private theorem exists_isIdempotentElem_away {C D : Type*} [CommRing C] [CommRing D] [Algebra C D]
    [IsNoetherianRing C] [Module.Finite C D] [Module.Flat C D] [Algebra.IsEpi C D] :
    ∃ ε : C, IsIdempotentElem ε ∧ IsLocalization.Away ε D := by
  have hs := Algebra.isEpi_iff_surjective_algebraMap_of_finite.mp ‹Algebra.IsEpi C D›
  let I := RingHom.ker (algebraMap C D)
  have : I.Pure := .of_linearEquiv
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId C D) hs).toLinearEquiv
  obtain ⟨e, he, h⟩ := (Ideal.isIdempotentElem_iff_of_fg I (IsNoetherian.noetherian I)).mp
    I.isIdempotentElem_of_pure
  exact ⟨1 - e, he.one_sub, .away_of_isIdempotentElem he.one_sub (by rw [sub_sub_cancel]; exact h)
    hs⟩

/-- A module that vanishes after flat base changes covering the spectrum vanishes. -/
private theorem subsingleton_of_cover {B X : Type*} [CommRing B] [AddCommGroup X] [Module B X]
    (h : ∀ (q : Ideal B) [q.IsPrime], ∃ (D : Type w) (_ : CommRing D) (_ : Algebra B D),
      Module.Flat B D ∧ (∃ Q : Ideal D, Q ≠ ⊤ ∧ q ≤ Q.comap (algebraMap B D)) ∧
        Subsingleton (D ⊗[B] X)) : Subsingleton X := by
  by_contra hX
  rw [not_subsingleton_iff_nontrivial] at hX
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let φ := LinearMap.toSpanSingleton B X x
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal φ.ker fun h ↦ hx <| by
    simpa [φ] using (h ▸ trivial : (1 : B) ∈ φ.ker)
  obtain ⟨D, _, _, _, ⟨Q, hQ, hqQ⟩, _⟩ := h q
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := D) (φ.ker.liftQ φ le_rfl)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
  have h1 : Subsingleton (D ⊗[B] (B ⧸ φ.ker)) := hinj.subsingleton
  have h2 := (TensorProduct.tensorQuotEquivQuotSMul D φ.ker).symm.toEquiv.subsingleton
  rw [Submodule.Quotient.subsingleton_iff] at h2
  refine hQ ((Ideal.eq_top_iff_one _).mpr ?_)
  have : (1 : D) ∈ (φ.ker • ⊤ : Submodule B D) := by rw [h2]; trivial
  refine Submodule.smul_induction_on (p := (· ∈ Q)) this (fun r hr d _ ↦ ?_) fun _ _ ↦ Q.add_mem
  rw [Algebra.smul_def]
  exact Q.mul_mem_right _ (hqQ (hle hr))

/-- A linear map that is bijective after flat base changes covering the spectrum is bijective. -/
private theorem bijective_of_cover {B X Y : Type*} [CommRing B] [AddCommGroup X] [Module B X]
    [AddCommGroup Y] [Module B Y] (f : X →ₗ[B] Y)
    (h : ∀ (q : Ideal B) [q.IsPrime], ∃ (D : Type w) (_ : CommRing D) (_ : Algebra B D),
      Module.Flat B D ∧ (∃ Q : Ideal D, Q ≠ ⊤ ∧ q ≤ Q.comap (algebraMap B D)) ∧
        Function.Bijective (f.lTensor D)) : Function.Bijective f := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
    refine subsingleton_of_cover (B := B) fun q _ ↦ ?_
    obtain ⟨D, _, _, hD, hQ, hf⟩ := h q
    refine ⟨D, _, _, hD, hQ, subsingleton_of_forall_eq 0 fun z ↦ ?_⟩
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := D) f.ker.subtype
      f.ker.subtype_injective (hf.1 ?_)
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype]
    simp
  · rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    refine subsingleton_of_cover (B := B) fun q _ ↦ ?_
    obtain ⟨D, _, _, hD, hQ, hf⟩ := h q
    refine ⟨D, _, _, hD, hQ, subsingleton_of_forall_eq 0 fun z ↦ ?_⟩
    obtain ⟨y, rfl⟩ := f.range.mkQ.lTensor_surjective D f.range.mkQ_surjective z
    obtain ⟨x, rfl⟩ := hf.2 y
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp]
    simp

section Pushout

variable {B B₁ D D₁ M N K : Type*} [CommRing B]
    [CommRing B₁] [CommRing D] [CommRing D₁] [Algebra B B₁] [Algebra B D] [Algebra B₁ D₁]
    [Algebra D D₁] [Algebra B D₁] [IsScalarTower B B₁ D₁] [IsScalarTower B D D₁]
    [Algebra.IsPushout B D B₁ D₁]
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] [Module B₁ N] [IsScalarTower B B₁ N]
    [AddCommGroup K] [Module B K] [Module B₁ K] [Module D K] [Module D₁ K] [IsScalarTower B₁ D₁ K]
    [IsScalarTower D D₁ K] [IsScalarTower B D K] [IsScalarTower B B₁ K]

/-- A base change along the pushout `B₁ → D₁` of `B → D` is a base change along `B → D`. -/
private theorem isBaseChange_restrictScalars {κ : N →ₗ[B₁] K} (hκ : IsBaseChange D₁ κ) :
    IsBaseChange D (κ.restrictScalars B) :=
  .of_equiv ((Algebra.IsPushout.cancelBaseChange B D B₁ D₁ N).symm ≪≫ₗ hκ.equiv.restrictScalars D)
    fun x ↦ by simp [IsBaseChange.equiv_tmul]

/-- If the map to a module `K` is a base change along `B₁ → D₁` before and after a `B₁`-linear map
`f`, then `f` becomes bijective after the base change `B → D`. -/
private theorem bijective_lTensor_of_isBaseChange {M : Type*} [AddCommGroup M] [Module B M]
    [Module B₁ M] [IsScalarTower B B₁ M] {f : M →ₗ[B₁] N} {κ : N →ₗ[B₁] K}
    (hκ : IsBaseChange D₁ κ) (h : IsBaseChange D₁ (κ ∘ₗ f)) :
    Function.Bijective ((f.restrictScalars B).lTensor D) := by
  have h₁ := isBaseChange_restrictScalars (B := B) (D := D) hκ
  have h₂ := isBaseChange_restrictScalars (B := B) (D := D) h
  refine (Function.Bijective.of_comp_iff' h₁.equiv.bijective _).mp ?_
  convert h₂.equiv.bijective using 1
  ext z
  induction z with
  | add x y hx hy => rw [map_add, Function.comp_apply, map_add, map_add]; exact congrArg₂ _ hx hy
  | tmul d x => simp [IsBaseChange.equiv_tmul]

end Pushout

end Etale

namespace dualizingModule

universe u v w x

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The linear map induced by the canonical base change map on the tensor product with the
base-changed algebra. -/
noncomputable def baseChangeLinearMap
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    letI : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    (A₁ ⊗[A] B) ⊗[B] dualizingModule F →ₗ[A₁ ⊗[A] B]
      dualizingModule (FiniteOpenFactorization.baseChange F A₁) := by
  letI : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  letI : Module B
      (dualizingModule (FiniteOpenFactorization.baseChange F A₁)) :=
    Module.compHom _ (algebraMap B (A₁ ⊗[A] B))
  letI : IsScalarTower B (A₁ ⊗[A] B)
      (dualizingModule (FiniteOpenFactorization.baseChange F A₁)) :=
    IsScalarTower.of_compHom B (A₁ ⊗[A] B) _
  let f := dualizingModule.baseChange F A₁
  exact TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b₁ ↦
        ((LinearMap.lsmul (A₁ ⊗[A] B)
          (dualizingModule (FiniteOpenFactorization.baseChange F A₁))
          b₁).restrictScalars B).comp f
      map_add' := by
        intro b₁ c₁
        ext m
        simp
      map_smul' := by
        intro b₁ c₁
        ext m
        simp [smul_smul] }

/-- If `A → B` admits a finite open factorization, then `B` is of finite type and quasi-finite over
`A`. -/
lemma finiteType_quasiFinite_of_finiteOpenFactorization (F : FiniteOpenFactorization.{u, v, w} A B)
    :
    Algebra.FiniteType A B ∧ Algebra.QuasiFinite A B :=
  have := finiteType_of_finiteOpenFactorization F
  have := quasiFinite_of_finiteOpenFactorization F
  ⟨.trans (S := F.middle) inferInstance inferInstance, .trans A F.middle B⟩

end dualizingModule

section Tensor

variable {A S X Y Z : Type*} [CommRing A] [CommRing S] [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra A S] [Algebra A X] [Algebra A Y] [Algebra A Z] [Algebra X Y] [Algebra Y Z] [Algebra X Z]
  [IsScalarTower A X Y] [IsScalarTower A Y Z] [IsScalarTower A X Z] [IsScalarTower X Y Z]

/-- The algebra `S ⊗_A Y` over `X`, for an algebra `X → Y`. -/
private local instance (priority := low) algebraRight : Algebra X (S ⊗[A] Y) :=
  (Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap X Y)).toAlgebra

/-- The base change `S ⊗_A X → S ⊗_A Y` of an algebra `X → Y`. -/
private local instance (priority := low) algebraTensor : Algebra (S ⊗[A] X) (S ⊗[A] Y) :=
  (Algebra.TensorProduct.map (AlgHom.id A S) (IsScalarTower.toAlgHom A X Y)).toAlgebra

omit [Algebra A X] [IsScalarTower A X Y] in
private theorem algebraMap_right (x : X) : algebraMap X (S ⊗[A] Y) x = 1 ⊗ₜ algebraMap X Y x := rfl

private theorem algebraMap_tensor (s : S) (x : X) :
    algebraMap (S ⊗[A] X) (S ⊗[A] Y) (s ⊗ₜ x) = s ⊗ₜ algebraMap X Y x := rfl

private local instance : IsScalarTower X Y (S ⊗[A] Z) :=
  .of_algebraMap_eq fun x ↦ by
    rw [algebraMap_right, algebraMap_right, IsScalarTower.algebraMap_apply X Y Z]

private local instance : IsScalarTower X (S ⊗[A] Y) (S ⊗[A] Z) :=
  .of_algebraMap_eq fun x ↦ by
    rw [algebraMap_right, algebraMap_right, algebraMap_tensor, IsScalarTower.algebraMap_apply X Y Z]

private local instance : IsScalarTower (S ⊗[A] X) (S ⊗[A] Y) (S ⊗[A] Z) :=
  .of_algebraMap_eq fun x ↦ by
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s x => simp only [algebraMap_tensor, IsScalarTower.algebraMap_apply X Y Z]

private local instance : IsScalarTower S (S ⊗[A] X) (S ⊗[A] Y) :=
  .of_algebraMap_eq fun s ↦ by
    simp [Algebra.TensorProduct.algebraMap_apply, algebraMap_tensor]

private local instance : IsScalarTower A X (S ⊗[A] Y) :=
  .of_algebraMap_eq fun a ↦ by
    rw [algebraMap_right, ← IsScalarTower.algebraMap_apply,
      ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
    rfl

private local instance : Algebra.IsPushout X Y (S ⊗[A] X) (S ⊗[A] Y) :=
  (Algebra.IsPushout.comp_iff A X S (S ⊗[A] X)).mp inferInstance

private local instance : Algebra.IsPushout X (S ⊗[A] X) Y (S ⊗[A] Y) := .symm inferInstance

/-- The linear forms on `S ⊗_A Y` as a module over an algebra `X` with `X → Y`. -/
private local instance (priority := low) moduleDualRight (T : Type*) [CommRing T]
  [Algebra T (S ⊗[A] Y)] :
    Module X (Dual T (S ⊗[A] Y)) :=
  Module.compHom _ (algebraMap X (S ⊗[A] Y))

/-- The linear forms on `S ⊗_A Y` as a module over `S ⊗_A X`, for an algebra `X → Y`. -/
private local instance (priority := low) moduleDualTensor (T : Type*) [CommRing T]
    [Algebra T (S ⊗[A] Y)] : Module (S ⊗[A] X) (Dual T (S ⊗[A] Y)) :=
  Module.compHom _ (algebraMap (S ⊗[A] X) (S ⊗[A] Y))

private local instance (T : Type*) [CommRing T] [Algebra T (S ⊗[A] Y)] :
    IsScalarTower X (S ⊗[A] Y) (Dual T (S ⊗[A] Y)) :=
  .of_algebraMap_smul fun _ _ ↦ rfl

private local instance (T : Type*) [CommRing T] [Algebra T (S ⊗[A] Y)] :
    IsScalarTower (S ⊗[A] X) (S ⊗[A] Y) (Dual T (S ⊗[A] Y)) :=
  .of_algebraMap_smul fun _ _ ↦ rfl

/-- Scalars that act through a common algebra form a scalar tower. -/
private theorem isScalarTower_of_algebraMap {R U V K : Type*} [CommRing R] [CommRing U] [CommRing V]
    [Algebra R U] [Algebra U V] [Algebra R V] [IsScalarTower R U V] [AddCommGroup K] [Module R K]
    [Module U K] [Module V K] [IsScalarTower R V K] [IsScalarTower U V K] : IsScalarTower R U K :=
  .of_algebraMap_smul fun r x ↦ by
    rw [← algebraMap_smul V, ← IsScalarTower.algebraMap_apply, algebraMap_smul]

private local instance (T : Type*) [CommRing T] [Algebra T (S ⊗[A] Z)] :
    IsScalarTower X Y (Dual T (S ⊗[A] Z)) :=
  isScalarTower_of_algebraMap (V := S ⊗[A] Z)

private local instance (T : Type*) [CommRing T] [Algebra T (S ⊗[A] Z)] :
    IsScalarTower X (S ⊗[A] Y) (Dual T (S ⊗[A] Z)) :=
  isScalarTower_of_algebraMap (V := S ⊗[A] Z)

private local instance (T : Type*) [CommRing T] [Algebra T (S ⊗[A] Z)] :
    IsScalarTower (S ⊗[A] X) (S ⊗[A] Y) (Dual T (S ⊗[A] Z)) :=
  isScalarTower_of_algebraMap (V := S ⊗[A] Z)

variable {A' C C' D : Type*} [CommRing A'] [CommRing C] [CommRing C'] [CommRing D]
  [Algebra A A'] [Algebra A C] [Algebra A C'] [Algebra A D] [Algebra A' C'] [Algebra C C']
  [Algebra A' D] [Algebra C D] [Algebra C' D] [IsScalarTower A A' C'] [IsScalarTower A C C']
  [IsScalarTower A A' D] [IsScalarTower A C D] [IsScalarTower A C' D]
  [IsScalarTower A' C' D] [IsScalarTower C C' D] [Algebra.IsPushout A A' C C'] {ε : C'}

variable (A A' C C' S) in
private theorem isPushout_tensor :
    Algebra.IsPushout A (S ⊗[A] A') C (S ⊗[A] C') ∧
      Algebra.IsPushout S (S ⊗[A] A') (S ⊗[A] C) (S ⊗[A] C') := by
  have h : Algebra.IsPushout A (S ⊗[A] A') C (S ⊗[A] C') :=
    (Algebra.IsPushout.comp_iff A A' C C').mpr inferInstance
  exact ⟨h, (Algebra.IsPushout.comp_iff A S C (S ⊗[A] C)).mp h⟩

/-- Extending a linear form from `A` to `S ⊗_A A'` through `S` or through `A'` is the same. -/
private theorem extend_extend (f : Dual A C) :
    letI := (isPushout_tensor A S A' C C').2
    extend (S ⊗[A] A') (S ⊗[A] C') (extend S (S ⊗[A] C) f) =
      extend (S ⊗[A] A') (S ⊗[A] C') (extend A' C' f) := by
  obtain ⟨h₁, h₂⟩ := isPushout_tensor A S A' C C'
  refine dual_ext (A := A) C fun c ↦ ?_
  rw [IsScalarTower.algebraMap_apply C (S ⊗[A] C), extend_algebraMap, extend_algebraMap,
    ← IsScalarTower.algebraMap_apply C (S ⊗[A] C), IsScalarTower.algebraMap_apply C C',
    extend_algebraMap, extend_algebraMap, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- If `D = (A' ⊗_A C)[1/ε]` is finite projective over a flat `A`-algebra `A'`, then after the base
change to `S ⊗_A D` the linear forms on `C` commute with `A → S`. -/
private theorem exists_isBaseChange_dual [Module.Flat A A'] [Module.FinitePresentation A C]
    [Module.Finite A' D] [Module.Projective A' D] (hε : IsIdempotentElem ε)
    [IsLocalization.Away ε D]
    [Module C (Dual S (S ⊗[A] C))] [IsScalarTower C (S ⊗[A] C) (Dual S (S ⊗[A] C))]
    [Module (S ⊗[A] C) (Dual (S ⊗[A] A') (S ⊗[A] D))]
    [IsScalarTower (S ⊗[A] C) (S ⊗[A] D) (Dual (S ⊗[A] A') (S ⊗[A] D))]
    [Module C (Dual (S ⊗[A] A') (S ⊗[A] D))]
    [IsScalarTower C (S ⊗[A] D) (Dual (S ⊗[A] A') (S ⊗[A] D))]
    [IsScalarTower C (S ⊗[A] C) (Dual (S ⊗[A] A') (S ⊗[A] D))] :
    ∃ κ : Dual S (S ⊗[A] C) →ₗ[S ⊗[A] C] Dual (S ⊗[A] A') (S ⊗[A] D),
      IsBaseChange (S ⊗[A] D) κ ∧
      IsBaseChange (S ⊗[A] D) (κ.restrictScalars C ∘ₗ dualMap (A := A) (S := S) (T := S ⊗[A] C)) :=
        by
  obtain ⟨h₁, h₂⟩ := isPushout_tensor A S A' C C'
  let ε₂ : S ⊗[A] C' := algebraMap C' _ ε
  have : IsLocalization.Away ε₂ (S ⊗[A] D) := by
    rw [IsLocalization.Away, ← Algebra.algebraMapSubmonoid_powers,
      Algebra.isLocalization_iff_isPushout (Submonoid.powers ε) D]
    infer_instance
  have : Module.Flat S (S ⊗[A] A') := inferInstance
  have : Module.FinitePresentation S (S ⊗[A] C) := inferInstance
  let : Module C (Dual A' D) := Module.compHom _ (algebraMap C D)
  have : IsScalarTower C D (Dual A' D) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module D (Dual (S ⊗[A] A') (S ⊗[A] D)) := Module.compHom _ (algebraMap D (S ⊗[A] D))
  have : IsScalarTower D (S ⊗[A] D) (Dual (S ⊗[A] A') (S ⊗[A] D)) := .of_algebraMap_smul fun _ _ ↦
    rfl
  have : IsScalarTower C D (Dual (S ⊗[A] A') (S ⊗[A] D)) := .of_algebraMap_smul fun c φ ↦ by
    rw [← algebraMap_smul (S ⊗[A] D), ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  obtain ⟨θ, hθ, h⟩ := exists_isBaseChange_dual_flat_away (A := A) (C := C) (A' := A') (D := D) hε
  obtain ⟨κ, hκ, h'⟩ := exists_isBaseChange_dual_flat_away (A := S) (C := S ⊗[A] C)
    (A' := S ⊗[A] A') (D := S ⊗[A] D) (hε.map (algebraMap C' (S ⊗[A] C')))
  refine ⟨κ, hκ, ?_⟩
  convert hθ.comp (isBaseChange_dualMap_of_projective (A := A') (S := S ⊗[A] A') (T := S ⊗[A] D))
  ext f : 1
  refine dual_ext (A := A') D fun d ↦ ?_
  obtain ⟨x, rfl⟩ := algebraMap_surjective_of_isIdempotentElem (D := D) hε d
  have key := extend_extend (A' := A') (C' := C') (S := S) f
  change κ (extend S _ f) _ = extend (S ⊗[A] A') (S ⊗[A] D) (θ f) _
  rw [extend_algebraMap, h, ← extend_algebraMap (S := S ⊗[A] A') (T := S ⊗[A] C'), ← key,
    ← IsScalarTower.algebraMap_apply C' D, IsScalarTower.algebraMap_apply C' (S ⊗[A] C'), h',
    ← map_mul]

universe u v w x

private theorem baseChange_eq_extend (f : Dual A X) :
    f.baseChange S = extend S (S ⊗[A] X) f :=
  dual_ext (A := A) X fun c ↦ by
    rw [extend_algebraMap]
    change f.baseChange S (1 ⊗ₜ c) = _
    rw [Module.Dual.baseChange_apply_tmul, Algebra.algebraMap_eq_smul_one]

open dualizingModule in
/-- The dualizing module commutes with the base change `A → A₁` over an étale-local component `D` of
`B` that is finite projective. -/
private theorem bijective_lTensor_baseChangeLinearMap {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] (F : FiniteOpenFactorization.{u, v, w} A B)
    [Module.FinitePresentation A F.middle] (A₁ : Type x) [CommRing A₁] [Algebra A A₁]
    {A' C' D : Type*} [CommRing A'] [CommRing C'] [CommRing D] [Algebra A A'] [Algebra A C']
    [Algebra A D] [Algebra A' C'] [Algebra F.middle C'] [Algebra A' D] [Algebra F.middle D]
    [Algebra C' D] [Algebra B D] [IsScalarTower A A' C'] [IsScalarTower A F.middle C']
    [IsScalarTower A A' D] [IsScalarTower A F.middle D] [IsScalarTower A C' D]
    [IsScalarTower A' C' D] [IsScalarTower F.middle C' D] [IsScalarTower F.middle B D]
    [IsScalarTower A B D] [Algebra.IsPushout A A' F.middle C'] [Module.Flat A A'] {ε : C'}
    [Module.Finite A' D] [Module.Projective A' D] (hε : IsIdempotentElem ε)
    [IsLocalization.Away ε D] :
    letI : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    letI : Module B (dualizingModule (F.baseChange A₁)) := Module.compHom _
      (algebraMap B (A₁ ⊗[A] B))
    letI : IsScalarTower B (A₁ ⊗[A] B) (dualizingModule (F.baseChange A₁)) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    Function.Bijective (((baseChangeLinearMap F A₁).restrictScalars B).lTensor D) := by
  let F₁ := F.baseChange A₁
  let C₁ := A₁ ⊗[A] F.middle
  let B₁ := A₁ ⊗[A] B
  let K := Dual (A₁ ⊗[A] A') (A₁ ⊗[A] D)
  obtain ⟨κ, hκ, h⟩ := exists_isBaseChange_dual (A := A) (S := A₁) (C := F.middle) (D := D)
    (A' := A') hε
  let : Module F.middle (dualizingModule F) := Module.compHom _ (algebraMap F.middle B)
  have : IsScalarTower F.middle B (dualizingModule F) := .of_compHom F.middle B _
  let : Module C₁ (dualizingModule F₁) := Module.compHom _ (algebraMap C₁ B₁)
  have : IsScalarTower C₁ B₁ (dualizingModule F₁) := .of_compHom C₁ B₁ _
  let o₁ : Dual A₁ C₁ →ₗ[C₁] dualizingModule F₁ := ofDual F₁
  have ho₁ : IsBaseChange B₁ o₁ := isBaseChange_ofDual F₁
  let κ' : dualizingModule F₁ →ₗ[B₁] K := ho₁.lift κ
  have hκ' : IsBaseChange (A₁ ⊗[A] D) κ' := .of_comp ho₁ (by rwa [ho₁.lift_comp])
  let : Algebra B B₁ := Algebra.TensorProduct.rightAlgebra
  let : Module B (dualizingModule F₁) := Module.compHom _ (algebraMap B B₁)
  have : IsScalarTower B B₁ (dualizingModule F₁) := .of_algebraMap_smul fun _ _ ↦ rfl
  refine bijective_lTensor_of_isBaseChange (B₁ := B₁) (D₁ := A₁ ⊗[A] D) hκ'
    (.of_comp (TensorProduct.isBaseChange B (dualizingModule F) B₁)
      (.of_comp (isBaseChange_ofDual F) ?_))
  convert h
  ext f : 1
  change κ' ((1 : B₁) • baseChange F A₁ (ofDual F f)) = κ (extend A₁ C₁ f)
  rw [one_smul, ← baseChange_eq_extend]
  exact ho₁.lift_eq κ _

/-- A localization of the target of an open factorization at an idempotent that is finite over the
Noetherian base is a localization of the intermediate algebra at an idempotent. -/
private theorem exists_isIdempotentElem_away_middle {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsNoetherianRing A] (F : FiniteOpenFactorization A B) {e : B}
    (he : IsIdempotentElem e) [Module.Finite A (Localization.Away e)] :
    ∃ ε : F.middle, IsIdempotentElem ε ∧ IsLocalization.Away ε (Localization.Away e) := by
  let D := Localization.Away e
  have : IsNoetherianRing F.middle := .of_finite A F.middle
  have : IsScalarTower A F.middle D := .to₁₂₄ _ _ B _
  have : Module.Finite F.middle D := .of_restrictScalars_finite A F.middle D
  have : Module.Flat B D := IsLocalization.flat D (.powers e)
  have : Module.Flat F.middle B := finiteOpenFactorization_flat F
  have : Module.Flat F.middle D := .trans F.middle B D
  have : Algebra.IsEpi F.middle D := (Algebra.isEpi_iff_forall_one_tmul_eq F.middle D).mpr fun d ↦
    by
    obtain ⟨b, rfl⟩ := algebraMap_surjective_of_isIdempotentElem (D := D) he d
    have h := (Algebra.isEpi_iff_forall_one_tmul_eq F.middle B).mp
      (isEpi_of_finiteOpenFactorization F) b
    simpa using congrArg (TensorProduct.map (IsScalarTower.toAlgHom F.middle B D).toLinearMap
      (IsScalarTower.toAlgHom F.middle B D).toLinearMap) h
  exact exists_isIdempotentElem_away

/-- For a flat quasi-finite algebra over a Noetherian base, arbitrary base change induces an
isomorphism of relative dualizing modules. -/
@[stacks 0BVF]
theorem dualizingModule.baseChangeLinearMap_bijective {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] (F : FiniteOpenFactorization.{u, v, w} A B)
    [IsNoetherianRing A] [Module.Flat A B]
    (A₁ : Type x) [CommRing A₁] [Algebra A A₁] :
    Function.Bijective (baseChangeLinearMap F A₁) := by
  let : Algebra B (A₁ ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  let : Module B (dualizingModule (F.baseChange A₁)) := Module.compHom _ (algebraMap B (A₁ ⊗[A] B))
  have : IsScalarTower B (A₁ ⊗[A] B) (dualizingModule (F.baseChange A₁)) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨_, _⟩ := finiteType_quasiFinite_of_finiteOpenFactorization F
  have := Module.finitePresentation_of_finite A F.middle
  refine bijective_of_cover ((baseChangeLinearMap F A₁).restrictScalars B) fun q _ ↦ ?_
  obtain ⟨A', _, _, _, e, Q, he, _, _, hQ, heQ, hQq⟩ := exists_etale_projective (A := A) q
  let C' := A' ⊗[A] F.middle
  let B' := A' ⊗[A] B
  let D := Localization.Away e
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing A A'
  have : IsScalarTower F.middle C' D := .to₁₂₄ _ _ B' _
  have : IsScalarTower F.middle B D := .to₁₂₄ _ _ B' _
  have : IsScalarTower A C' D := .to₁₂₄ _ _ B' _
  have : IsScalarTower A B D := .to₁₂₄ _ _ B' _
  have : IsScalarTower A' C' D := .to₁₂₄ _ _ B' _
  have : IsScalarTower A A' D := .to₁₂₄ _ _ B' _
  have : IsScalarTower A F.middle D := .to₁₂₄ _ _ B' _
  have : Module.Flat B' D := IsLocalization.flat D (.powers e)
  have : Module.Flat B B' :=
    .isBaseChange A B A' B' (Algebra.IsPushout.out (R := A) (S := B) (R' := A') (S' := B'))
  obtain ⟨(ε : C'), hε, (_ : IsLocalization.Away ε D)⟩ :=
    exists_isIdempotentElem_away_middle (F.baseChange A') he
  refine ⟨D, _, _, .trans B B' D, ⟨Q.map (algebraMap B' D), ?_, fun b hb ↦ ?_⟩,
    bijective_lTensor_baseChangeLinearMap F A₁ (A' := A') (C' := C') hε⟩
  · exact (IsLocalization.map_algebraMap_ne_top_iff_disjoint (.powers e) D Q).mpr
      ((Ideal.disjoint_powers_iff_notMem _ hQ.isRadical).mpr heQ)
  · rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply B B' D]
    exact Ideal.mem_map_of_mem _ (show b ∈ Q.comap _ from hQq ▸ hb)

end Tensor

end DCAG.Discriminant
