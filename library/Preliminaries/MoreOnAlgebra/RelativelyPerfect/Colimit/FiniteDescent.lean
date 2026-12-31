/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/FiniteDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.RingColimit
import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars

/-!
# Descent of modules with idempotents and of flatness

Let `R` be the colimit of a filtered diagram of `R₀`-algebras `R_i`, and `A₀` a flat `R₀`-algebra.
Put `A_i = R_i ⊗ A₀` and `A = R ⊗ A₀`.

A bounded complex of modules is one module with a differential and an idempotent for each degree. So
the descent of a complex from `A` to some `A_i` is that of a module with finitely many endomorphisms
and finitely many relations between them. A finitely presented module over some `A_i` whose base
change to `A` is flat over `R` is flat over `R_j` after base change to some `A_j`.

## References

* [Stacks Project, Tag 05N7](https://stacks.math.columbia.edu/tag/05N7)
* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace PseudoCoherence

universe uI uJ uR uA uM

section FiniteSimultaneousDescent

universe u v w t s k

/-- The projections of a base change of a finite power are the base changes of the projections. -/
private lemma baseChange_proj_piRight {A : Type u} [CommRing A]
    (R : Type v) [CommRing R] [Algebra A R] {ι : Type t} [Fintype ι] [DecidableEq ι]
    (N : Type w) [AddCommGroup N] [Module A N] (a : ι) (x : R ⊗[A] (ι → N)) :
    (LinearMap.proj a : (ι → N) →ₗ[A] N).baseChange R x =
      TensorProduct.piRight A R R (fun _ : ι ↦ N) x a := by
  induction x using TensorProduct.inductionOn with
  | tmul r n => rfl
  | add x y hx hy => simp [hx, hy]

/-- The base change of a linear map is natural in the algebra. -/
private lemma rTensor_baseChange {A : Type u} [CommRing A]
    {R : Type v} [CommRing R] [Algebra A R]
    {S : Type w} [CommRing S] [Algebra A S]
    {M : Type t} [AddCommGroup M] [Module A M]
    {N : Type s} [AddCommGroup N] [Module A N]
    (f : R →ₐ[A] S) (g : M →ₗ[A] N) (x : R ⊗[A] M) :
    g.baseChange S (LinearMap.rTensor M f.toLinearMap x) =
      LinearMap.rTensor N f.toLinearMap (g.baseChange R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m => rfl
  | add x y hx hy => simp [hx, hy]

/-- Finitely many linear maps between base changes to `R` come from one `S_j`, if this holds for
each map to a finite power. -/
private theorem exists_linearMap_family_baseChange
    {A : Type u} [CommRing A] {R : Type v} [CommRing R] [Algebra A R]
    {J : Type k} {S : J → Type w} [∀ j, CommRing (S j)] [∀ j, Algebra A (S j)]
    (f : ∀ j, S j →ₐ[A] R)
    {M : Type t} [AddCommGroup M] [Module A M]
    {N : Type s} [AddCommGroup N] [Module A N]
    {ι : Type*} [Finite ι]
    (h : ∀ φ : R ⊗[A] M →ₗ[R] R ⊗[A] (ι → N),
      ∃ (j : J) (φj : S j ⊗[A] M →ₗ[S j] S j ⊗[A] (ι → N)),
        ∀ x, φ (LinearMap.rTensor M (f j).toLinearMap x) =
          LinearMap.rTensor (ι → N) (f j).toLinearMap (φj x))
    (φ : ι → R ⊗[A] M →ₗ[R] R ⊗[A] N) :
    ∃ (j : J) (φj : ι → S j ⊗[A] M →ₗ[S j] S j ⊗[A] N),
      ∀ a x, φ a (LinearMap.rTensor M (f j).toLinearMap x) =
        LinearMap.rTensor N (f j).toLinearMap (φj a x) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let e := TensorProduct.piRight A R R (fun _ : ι ↦ N)
  obtain ⟨j, ψ, hψ⟩ := h (e.symm.toLinearMap.comp (LinearMap.pi φ))
  refine ⟨j, fun a ↦ ((LinearMap.proj a : (ι → N) →ₗ[A] N).baseChange (S j)).comp ψ, ?_⟩
  intro a x
  have h₁ := congrArg ((LinearMap.proj a : (ι → N) →ₗ[A] N).baseChange R) (hψ x)
  rw [rTensor_baseChange, baseChange_proj_piRight] at h₁
  simpa [e] using h₁

/-- Finitely many equalities between base changes to `R` hold over one `S_j`, if this holds for each
equality between maps to a finite power. -/
private theorem exists_baseChange_family_eq
    {A : Type u} [CommRing A] {R : Type v} [CommRing R] [Algebra A R]
    {J : Type k} {S : J → Type w} [∀ j, CommRing (S j)] [∀ j, Algebra A (S j)]
    {M : Type t} [AddCommGroup M] [Module A M]
    {N : Type s} [AddCommGroup N] [Module A N]
    {ι : Type*} [Finite ι]
    (h : ∀ u u' : M →ₗ[A] (ι → N), u.baseChange R = u'.baseChange R →
      ∃ j, u.baseChange (S j) = u'.baseChange (S j))
    (u u' : ι → M →ₗ[A] N)
    (hu : ∀ a, (u a).baseChange R = (u' a).baseChange R) :
    ∃ j, ∀ a, (u a).baseChange (S j) = (u' a).baseChange (S j) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hpi : (LinearMap.pi u).baseChange R = (LinearMap.pi u').baseChange R := by
    ext m
    apply (TensorProduct.piRight A R R (fun _ : ι ↦ N)).injective
    ext a
    change (1 : R) ⊗ₜ[A] u a m = (1 : R) ⊗ₜ[A] u' a m
    exact LinearMap.congr_fun (hu a) ((1 : R) ⊗ₜ[A] m)
  obtain ⟨j, hj⟩ := h _ _ hpi
  refine ⟨j, fun a ↦ ?_⟩
  have hc := congrArg (fun f ↦
    (LinearMap.proj a : (ι → N) →ₗ[A] N).baseChange (S j) ∘ₗ f) hj
  simpa only [← LinearMap.baseChange_comp, LinearMap.proj_pi] using hc

/-- The isomorphism of an iterated base change on pure tensors. -/
private lemma cancelBaseChange_tmul_eq_smul_rTensor
    {A : Type u} [CommRing A] {S : Type v} [CommRing S] [Algebra A S]
    {R : Type w} [CommRing R] [Algebra A R] [Algebra S R] [IsScalarTower A S R]
    {M : Type t} [AddCommGroup M] [Module A M] (r : R) (x : S ⊗[A] M) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange A S R R M (r ⊗ₜ[S] x) =
      r • LinearMap.rTensor M (IsScalarTower.toAlgHom A S R).toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul s m => simp [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]

/-- If `f` induces `g`, then the base change of `f` is `g`, up to the isomorphisms of an iterated
base change. -/
private lemma baseChange_eq_conjugate_of_rTensor_comm
    {A : Type u} [CommRing A] {S : Type v} [CommRing S] [Algebra A S]
    {R : Type w} [CommRing R] [Algebra A R] [Algebra S R] [IsScalarTower A S R]
    {M : Type t} [AddCommGroup M] [Module A M]
    {N : Type s} [AddCommGroup N] [Module A N]
    (f : S ⊗[A] M →ₗ[S] S ⊗[A] N) (g : R ⊗[A] M →ₗ[R] R ⊗[A] N)
    (h : ∀ x, g (LinearMap.rTensor M (IsScalarTower.toAlgHom A S R).toLinearMap x) =
      LinearMap.rTensor N (IsScalarTower.toAlgHom A S R).toLinearMap (f x)) :
    f.baseChange R =
      (TensorProduct.AlgebraTensorModule.cancelBaseChange A S R R N).symm.toLinearMap ∘ₗ
        g ∘ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange A S R R M).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  apply (TensorProduct.AlgebraTensorModule.cancelBaseChange A S R R N).injective
  simp only [LinearMap.baseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, cancelBaseChange_tmul_eq_smul_rTensor, map_smul]
  exact congrArg (fun y ↦ r • y) (h x).symm

/-- If the base changes to `R` of `e n` and `d` are idempotents and a differential, then so are
those to some `S_j`. -/
theorem exists_baseChange_complex_relations
    {A : Type u} [CommRing A] {R : Type v} [CommRing R] [Algebra A R]
    {J : Type k} {S : J → Type w} [∀ j, CommRing (S j)] [∀ j, Algebra A (S j)]
    {M : Type t} [AddCommGroup M] [Module A M]
    (h : ∀ (N : Type t) [AddCommGroup N] [Module A N] (u u' : M →ₗ[A] N),
      u.baseChange R = u'.baseChange R → ∃ j, u.baseChange (S j) = u'.baseChange (S j))
    (s : Finset ℤ) (e : ℤ → M →ₗ[A] M) (d : M →ₗ[A] M)
    (hs : ∀ n ∉ s, e n = 0)
    (he : ∀ n, IsIdempotentElem ((e n).baseChange R))
    (hd : ∀ n, d.baseChange R ∘ₗ (e n).baseChange R =
      (e (n + 1)).baseChange R ∘ₗ d.baseChange R)
    (hdd : d.baseChange R ∘ₗ d.baseChange R = 0) :
    ∃ j, (∀ n, IsIdempotentElem ((e n).baseChange (S j))) ∧
      (∀ n, d.baseChange (S j) ∘ₗ (e n).baseChange (S j) =
        (e (n + 1)).baseChange (S j) ∘ₗ d.baseChange (S j)) ∧
      d.baseChange (S j) ∘ₗ d.baseChange (S j) = 0 := by
  classical
  let t := s ∪ s.image (fun n ↦ n - 1)
  let T := Option (Bool × ↥t)
  let lhs : T → M →ₗ[A] M
    | none => d ∘ₗ d
    | some (false, n) => e n ∘ₗ e n
    | some (true, n) => d ∘ₗ e n
  let rhs : T → M →ₗ[A] M
    | none => 0
    | some (false, n) => e n
    | some (true, n) => e (n + 1) ∘ₗ d
  have hlim : ∀ a, (lhs a).baseChange R = (rhs a).baseChange R := by
    rintro (_ | ⟨_ | _, n⟩)
    · simpa [lhs, rhs, LinearMap.baseChange_comp] using hdd
    · simpa [lhs, rhs, LinearMap.baseChange_comp, IsIdempotentElem, Module.End.mul_eq_comp]
        using he n
    · simpa [lhs, rhs, LinearMap.baseChange_comp] using hd n
  obtain ⟨j, hj⟩ := exists_baseChange_family_eq (h (T → M)) lhs rhs hlim
  have hz : ∀ n, n ∉ t → e n = 0 ∧ e (n + 1) = 0 := fun n hn ↦
    ⟨hs n fun hns ↦ hn (Finset.mem_union_left _ hns),
      hs _ fun hns ↦ hn (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n + 1, hns, by lia⟩))⟩
  refine ⟨j, fun n ↦ ?_, fun n ↦ ?_, by simpa [lhs, rhs, LinearMap.baseChange_comp] using hj none⟩
  all_goals by_cases hn : n ∈ t
  · simpa [lhs, rhs, LinearMap.baseChange_comp, IsIdempotentElem, Module.End.mul_eq_comp]
      using hj (some (false, ⟨n, hn⟩))
  · simp [(hz n hn).1, IsIdempotentElem]
  · simpa [lhs, rhs, LinearMap.baseChange_comp] using hj (some (true, ⟨n, hn⟩))
  · simp [(hz n hn).1, (hz n hn).2]

/-- Finitely many endomorphisms of a base change to `R` come from one `S_j`. -/
private theorem exists_endomorphism_family_baseChange
    {A : Type u} [CommRing A] {R : Type v} [CommRing R] [Algebra A R]
    {J : Type k} {S : J → Type w} [∀ j, CommRing (S j)] [∀ j, Algebra A (S j)]
    [∀ j, Algebra (S j) R] [∀ j, IsScalarTower A (S j) R]
    {M : Type t} [AddCommGroup M] [Module A M]
    {N : Type s} [AddCommGroup N] [Module R N]
    {ι : Type*} [Finite ι]
    (h : ∀ φ : R ⊗[A] M →ₗ[R] R ⊗[A] (ι → M),
      ∃ (j : J) (φj : S j ⊗[A] M →ₗ[S j] S j ⊗[A] (ι → M)),
        ∀ x, φ (LinearMap.rTensor M (IsScalarTower.toAlgHom A (S j) R).toLinearMap x) =
          LinearMap.rTensor (ι → M) (IsScalarTower.toAlgHom A (S j) R).toLinearMap (φj x))
    (e : R ⊗[A] M ≃ₗ[R] N) (φ : ι → N →ₗ[R] N) :
    ∃ (j : J) (φj : ι → S j ⊗[A] M →ₗ[S j] S j ⊗[A] M),
      ∀ a, (φj a).baseChange R =
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange A (S j) R R M).trans e).symm.conj
          (φ a) := by
  obtain ⟨j, ψ, hψ⟩ := exists_linearMap_family_baseChange
    (fun j ↦ IsScalarTower.toAlgHom A (S j) R) h (fun a ↦ e.symm.conj (φ a))
  refine ⟨j, ψ, fun a ↦ ?_⟩
  rw [baseChange_eq_conjugate_of_rTensor_comm (ψ a) (e.symm.conj (φ a)) (hψ a)]
  ext x
  simp [LinearEquiv.conj_apply_apply]

end FiniteSimultaneousDescent

/-- The range of an idempotent endomorphism of a finitely presented module is finitely presented. -/
private theorem finitePresentation_range_of_isIdempotentElem {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] {e : M →ₗ[R] M}
    (he : IsIdempotentElem e) : Module.FinitePresentation R (LinearMap.range e) := by
  refine Module.finitePresentation_of_surjective e.rangeRestrict e.surjective_rangeRestrict ?_
  rw [LinearMap.ker_rangeRestrict, LinearMap.IsIdempotentElem.ker_eq_range he]
  exact (Module.Finite.iff_fg).1 inferInstance

/-- The range of an idempotent endomorphism of a flat module is flat. -/
private theorem flat_range_of_isIdempotentElem {S R M : Type*} [CommRing R] [CommRing S]
    [Algebra S R] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    [Module.Flat S M] {e : M →ₗ[R] M} (he : IsIdempotentElem e) :
    Module.Flat S (LinearMap.range e) :=
  Module.Flat.of_retract ((LinearMap.range e).subtype.restrictScalars S)
    (e.rangeRestrict.restrictScalars S)
    (by
      ext x
      exact congrArg Subtype.val (Subtype.ext
        ((LinearMap.IsIdempotentElem.mem_range_iff he).1 x.2) : e.rangeRestrict x = x))

/-- The complex whose terms are the ranges of idempotents `e n` of a module, with the differential
of an endomorphism `d` with `d ∘ e n = e (n + 1) ∘ d` and `d ∘ d = 0`. -/
private def complexOfIdempotents.{u, v} {S : Type u} [Ring S] (M : Type v) [AddCommGroup M]
    [Module S M] (e : ℤ → M →ₗ[S] M) (d : M →ₗ[S] M)
    (hd : ∀ n, d ∘ₗ e n = e (n + 1) ∘ₗ d) (hdd : d ∘ₗ d = 0) :
    CochainComplex (ModuleCat.{v} S) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of S (LinearMap.range (e n)))
    (fun n ↦ ModuleCat.ofHom
      ((d ∘ₗ (LinearMap.range (e n)).subtype).codRestrict (LinearMap.range (e (n + 1)))
        (fun x ↦ by
          obtain ⟨_, y, rfl⟩ := x
          exact ⟨d y, by simpa using (LinearMap.congr_fun (hd n) y).symm⟩)))
    (fun n ↦ by
      ext ⟨x, hx⟩
      simpa using LinearMap.congr_fun hdd x)

/-- An isomorphism that intertwines two endomorphisms maps the range of one onto that of the other.
-/
private lemma map_range_eq_of_intertwines {S M N : Type*} [Ring S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M ≃ₗ[S] N) (e : M →ₗ[S] M) (e' : N →ₗ[S] N)
    (h : ∀ x, f (e x) = e' (f x)) :
    (LinearMap.range e).map f.toLinearMap = LinearMap.range e' := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨f x, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e (f.symm x), ⟨f.symm x, rfl⟩, by simpa using h (f.symm x)⟩

/-- `complexOfIdempotents` is functorial for isomorphisms of modules with these endomorphisms. -/
private def complexOfIdempotentsCongr.{u, v} {S : Type u} [Ring S]
    {M N : Type v} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M ≃ₗ[S] N) {e : ℤ → M →ₗ[S] M} {d : M →ₗ[S] M}
    {e' : ℤ → N →ₗ[S] N} {d' : N →ₗ[S] N}
    (hd : ∀ n, d ∘ₗ e n = e (n + 1) ∘ₗ d) (hdd : d ∘ₗ d = 0)
    (hd' : ∀ n, d' ∘ₗ e' n = e' (n + 1) ∘ₗ d') (hdd' : d' ∘ₗ d' = 0)
    (he : ∀ n x, f (e n x) = e' n (f x)) (hf : ∀ x, f (d x) = d' (f x)) :
    complexOfIdempotents M e d hd hdd ≅ complexOfIdempotents N e' d' hd' hdd' :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (f.ofSubmodules _ _ (map_range_eq_of_intertwines f (e n) (e' n) (he n))).toModuleIso)
    (by
      rintro n _ rfl
      simp only [complexOfIdempotents, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change d' ((f.ofSubmodules _ _ (map_range_eq_of_intertwines f (e n) (e' n) (he n))) x : N) =
        ((f.ofSubmodules _ _ (map_range_eq_of_intertwines f (e (n + 1)) (e' (n + 1)) (he (n + 1))))
          ⟨d x.1, _⟩ : N)
      simpa only [LinearEquiv.ofSubmodules_apply] using (hf x.1).symm)

/-- The term of `complexOfIdempotents` is zero in a degree whose idempotent is zero. -/
private lemma isZero_complexOfIdempotents_X.{u, v} {S : Type u} [Ring S]
    {M : Type v} [AddCommGroup M] [Module S M]
    {e : ℤ → M →ₗ[S] M} {d : M →ₗ[S] M}
    (hd : ∀ n, d ∘ₗ e n = e (n + 1) ∘ₗ d) (hdd : d ∘ₗ d = 0)
    (n : ℤ) (hn : e n = 0) :
    Limits.IsZero ((complexOfIdempotents M e d hd hdd).X n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton (LinearMap.range (e n))
  rw [hn, LinearMap.range_zero]
  infer_instance

/-- `complexOfIdempotents` is bounded below if the idempotents are. -/
private lemma isStrictlyGE_complexOfIdempotents.{u, v} {S : Type u} [Ring S]
    {M : Type v} [AddCommGroup M] [Module S M]
    {e : ℤ → M →ₗ[S] M} {d : M →ₗ[S] M}
    (hd : ∀ n, d ∘ₗ e n = e (n + 1) ∘ₗ d) (hdd : d ∘ₗ d = 0)
    (a : ℤ) (ha : ∀ n < a, e n = 0) :
    (complexOfIdempotents M e d hd hdd).IsStrictlyGE a :=
  (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn ↦
    isZero_complexOfIdempotents_X hd hdd n (ha n hn)

/-- `complexOfIdempotents` is bounded above if the idempotents are. -/
private lemma isStrictlyLE_complexOfIdempotents.{u, v} {S : Type u} [Ring S]
    {M : Type v} [AddCommGroup M] [Module S M]
    {e : ℤ → M →ₗ[S] M} {d : M →ₗ[S] M}
    (hd : ∀ n, d ∘ₗ e n = e (n + 1) ∘ₗ d) (hdd : d ∘ₗ d = 0)
    (b : ℤ) (hb : ∀ n, b < n → e n = 0) :
    (complexOfIdempotents M e d hd hdd).IsStrictlyLE b :=
  (CochainComplex.isStrictlyLE_iff _ _).mpr fun n hn ↦
    isZero_complexOfIdempotents_X hd hdd n (hb n hn)

/-- The base change of an idempotent endomorphism is idempotent. -/
private theorem isIdempotentElem_baseChange.{u, v} {S : Type u} [CommRing S]
    (T : Type*) [CommRing T]
    [Algebra S T] {M : Type v} [AddCommGroup M] [Module S M] {e : M →ₗ[S] M}
    (he : IsIdempotentElem e) :
    IsIdempotentElem (e.baseChange T) := by
  unfold IsIdempotentElem at *
  rw [Module.End.mul_eq_comp, ← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp, he]

/-- The map from the base change of the range of `e` to the range of the base change of `e`. -/
private def baseChangeRange.{u, v} {S : Type u} [CommRing S] (T : Type*) [CommRing T]
    [Algebra S T] {M : Type v} [AddCommGroup M] [Module S M] (e : M →ₗ[S] M) :
    T ⊗[S] LinearMap.range e →ₗ[T] LinearMap.range (e.baseChange T) :=
  (((LinearMap.range e).subtype.baseChange T)).codRestrict _ (fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul t y =>
      obtain ⟨_, z, rfl⟩ := y
      exact ⟨t ⊗ₜ z, by simp⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy)

/-- `baseChangeRange` is bijective for an idempotent endomorphism. -/
private theorem bijective_baseChangeRange.{u, v} {S : Type u} [CommRing S]
    (T : Type*) [CommRing T]
    [Algebra S T] {M : Type v} [AddCommGroup M] [Module S M] {e : M →ₗ[S] M}
    (he : IsIdempotentElem e) : Function.Bijective (baseChangeRange T e) := by
  let r : T ⊗[S] M →ₗ[T] T ⊗[S] LinearMap.range e := e.rangeRestrict.baseChange T
  have hleft : ∀ x, r (LinearMap.range e |>.subtype.baseChange T x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul t y =>
      obtain ⟨_, z, rfl⟩ := y
      simp only [r, LinearMap.baseChange_tmul, Submodule.coe_subtype]
      congr 1
      exact Subtype.ext (by simpa using LinearMap.congr_fun he z)
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro x y hxy
    have := congrArg (fun z ↦ r z.1) hxy
    simpa [baseChangeRange, hleft] using this
  · rintro ⟨_, w, rfl⟩
    refine ⟨r w, Subtype.ext ?_⟩
    exact (LinearMap.congr_fun (LinearMap.baseChange_comp e.rangeRestrict
      (LinearMap.range e).subtype (A := T)) w).symm

/-- Composition of linear maps is additive on the left. -/
private lemma linearMap_sum_comp {S : Type*} [Ring S] {M N Q : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup Q] [Module S Q] {ι : Type*} (t : Finset ι)
    (f : ι → N →ₗ[S] Q) (g : M →ₗ[S] N) : (∑ i ∈ t, f i) ∘ₗ g = ∑ i ∈ t, f i ∘ₗ g := by
  ext x
  simp [LinearMap.sum_apply]

/-- Composition of linear maps is additive on the right. -/
private lemma linearMap_comp_sum {S : Type*} [Ring S] {M N Q : Type*} [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup Q] [Module S Q] {ι : Type*} (t : Finset ι)
    (f : N →ₗ[S] Q) (g : ι → M →ₗ[S] N) : f ∘ₗ (∑ i ∈ t, g i) = ∑ i ∈ t, f ∘ₗ g i := by
  ext x
  simp [LinearMap.sum_apply]

/-- A finite product of flat modules is flat. -/
private theorem flat_pi_of_finite {S : Type*} [CommRing S] {ι : Type*} [Finite ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)]
    [∀ i, Module.Flat S (M i)] : Module.Flat S (∀ i, M i) := by
  classical
  have := Fintype.ofFinite ι
  exact Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := S) (M := M)).symm

/-- The base changes of `d` and `e n` satisfy the relation of `d` and `e n`. -/
private lemma baseChange_comp_eq_of_comp_eq {S : Type*} [CommRing S] (T : Type*) [CommRing T]
  [Algebra S T]
    {M : Type*} [AddCommGroup M] [Module S M] {e : ℤ → M →ₗ[S] M} {d : M →ₗ[S] M}
    (hd : ∀ n, d ∘ₗ e n = e (n + 1) ∘ₗ d) (n : ℤ) :
    d.baseChange T ∘ₗ (e n).baseChange T = (e (n + 1)).baseChange T ∘ₗ d.baseChange T := by
  rw [← LinearMap.baseChange_comp, hd, LinearMap.baseChange_comp]

/-- The base change of a differential is a differential. -/
private lemma baseChange_comp_self_eq_zero {S : Type*} [CommRing S] (T : Type*) [CommRing T]
    [Algebra S T]
    {M : Type*} [AddCommGroup M] [Module S M] {d : M →ₗ[S] M} (hdd : d ∘ₗ d = 0) :
    d.baseChange T ∘ₗ d.baseChange T = 0 := by
  rw [← LinearMap.baseChange_comp, hdd, LinearMap.baseChange_zero]

/-- Extension of scalars commutes with `complexOfIdempotents`. -/
private def extendScalarsComplexOfIdempotentsIso.{u, v} {S T : Type u} [CommRing S]
    [CommRing T] (f : S →+* T) {M : Type (max u v)} [AddCommGroup M] [Module S M]
    {e : ℤ → M →ₗ[S] M}
    {d : M →ₗ[S] M} (he : ∀ n, IsIdempotentElem (e n))
    (hd : ∀ n, d ∘ₗ e n = e (n + 1) ∘ₗ d) (hdd : d ∘ₗ d = 0) :
    letI := f.toAlgebra
    ((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (complexOfIdempotents M e d hd hdd) ≅
    complexOfIdempotents (T ⊗[S] M) (fun n ↦ (e n).baseChange T) (d.baseChange T)
      (baseChange_comp_eq_of_comp_eq T hd) (baseChange_comp_self_eq_zero T hdd) :=
  letI := f.toAlgebra
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofBijective (baseChangeRange T (e n))
      (bijective_baseChangeRange T (he n))).toModuleIso) (by
      rintro n _ rfl
      simp only [Functor.mapHomologicalComplex_obj_d, complexOfIdempotents, CochainComplex.of_d]
      apply ModuleCat.ExtendScalars.hom_ext
      intro y
      apply Subtype.ext
      rfl)

section TotalModule

universe u v

variable {S : Type u} [Ring S] (P : CochainComplex (ModuleCat.{v} S) ℤ) (s : Finset ℤ)

/-- The product of the terms of a complex in the degrees of `s`. It is an abbreviation, since it is
a product. -/
private abbrev totalModule := ∀ n : s, P.X n

/-- The inclusion of the term in degree `n` into the product. -/
private def totalInc (n : ℤ) : P.X n →ₗ[S] totalModule P s :=
  if h : n ∈ s then LinearMap.single S (fun m : s ↦ P.X m) (⟨n, h⟩ : s) else 0

/-- The projection of the product onto the term in degree `n`. -/
private def totalPr (n : ℤ) : totalModule P s →ₗ[S] P.X n :=
  if h : n ∈ s then LinearMap.proj (⟨n, h⟩ : s) else 0

variable {P s}

/-- The inclusion of a term followed by its projection is the identity. -/
private lemma totalPr_comp_totalInc (hs : ∀ n ∉ s, Subsingleton (P.X n)) (n : ℤ) :
    totalPr P s n ∘ₗ totalInc P s n = LinearMap.id := by
  by_cases h : n ∈ s
  · ext x
    simp [totalPr, totalInc, h]
  · have := hs n h
    ext x
    exact Subsingleton.elim _ _

/-- The inclusion of a term followed by the projection onto another is zero. -/
private lemma totalPr_comp_totalInc_of_ne {n m : ℤ} (hnm : n ≠ m) :
    totalPr P s m ∘ₗ totalInc P s n = 0 := by
  by_cases hn : n ∈ s
  · by_cases hm : m ∈ s
    · ext x
      simp only [totalPr, totalInc, hn, hm, dite_true, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.coe_proj, LinearMap.zero_apply]
      rw [Function.eval_apply, LinearMap.single_apply, Pi.single_eq_of_ne]
      exact fun h ↦ hnm (congrArg Subtype.val h).symm
    · simp [totalPr, hm]
  · simp [totalInc, hn]

variable (P s)

/-- The differential of a complex as an endomorphism of the product. -/
private def totalDiff : totalModule P s →ₗ[S] totalModule P s :=
  ∑ n ∈ s, totalInc P s (n + 1) ∘ₗ (P.d n (n + 1)).hom ∘ₗ totalPr P s n

/-- The idempotent of the product with range the term in degree `n`. -/
private def totalIdem (n : ℤ) : totalModule P s →ₗ[S] totalModule P s :=
  totalInc P s n ∘ₗ totalPr P s n

variable {P s}

/-- `totalDiff` restricts to the differential of the complex on each term. -/
private lemma totalDiff_comp_totalInc (hs : ∀ n ∉ s, Subsingleton (P.X n)) (n : ℤ) :
    totalDiff P s ∘ₗ totalInc P s n = totalInc P s (n + 1) ∘ₗ (P.d n (n + 1)).hom := by
  rw [totalDiff, linearMap_sum_comp]
  by_cases hn : n ∈ s
  · rw [Finset.sum_eq_single n]
    · rw [LinearMap.comp_assoc, LinearMap.comp_assoc, totalPr_comp_totalInc hs, LinearMap.comp_id]
    · intro m _ hmn
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, totalPr_comp_totalInc_of_ne (Ne.symm hmn)]
      simp
    · exact fun h ↦ (h hn).elim
  · have := hs n hn
    rw [Finset.sum_eq_zero]
    · ext x
      simp [Subsingleton.elim x 0]
    · intro m hm
      have hmn : n ≠ m := fun h ↦ hn (h ▸ hm)
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc, totalPr_comp_totalInc_of_ne hmn]
      simp

/-- `totalDiff` induces the differential of the complex on each projection. -/
private lemma totalPr_comp_totalDiff (hs : ∀ n ∉ s, Subsingleton (P.X n)) (n : ℤ) :
    totalPr P s (n + 1) ∘ₗ totalDiff P s = (P.d n (n + 1)).hom ∘ₗ totalPr P s n := by
  rw [totalDiff, linearMap_comp_sum]
  by_cases hn : n ∈ s
  · rw [Finset.sum_eq_single n]
    · rw [← LinearMap.comp_assoc, totalPr_comp_totalInc hs, LinearMap.id_comp]
    · intro m _ hmn
      rw [← LinearMap.comp_assoc, totalPr_comp_totalInc_of_ne (by lia)]
      simp
    · exact fun h ↦ (h hn).elim
  · rw [Finset.sum_eq_zero]
    · simp [totalPr, hn]
    · intro m hm
      have hmn : m + 1 ≠ n + 1 := fun h ↦ hn (by rw [show n = m by lia]; exact hm)
      rw [← LinearMap.comp_assoc, totalPr_comp_totalInc_of_ne hmn]
      simp

/-- `totalDiff` maps the term in degree `n` into that in degree `n + 1`. -/
private lemma totalDiff_comp_totalIdem (hs : ∀ n ∉ s, Subsingleton (P.X n)) (n : ℤ) :
    totalDiff P s ∘ₗ totalIdem P s n = totalIdem P s (n + 1) ∘ₗ totalDiff P s := by
  rw [totalIdem, totalIdem, ← LinearMap.comp_assoc, totalDiff_comp_totalInc hs,
    LinearMap.comp_assoc, LinearMap.comp_assoc, totalPr_comp_totalDiff hs]

/-- `totalDiff` is a differential. -/
private lemma totalDiff_comp_totalDiff (hs : ∀ n ∉ s, Subsingleton (P.X n)) :
    totalDiff P s ∘ₗ totalDiff P s = 0 := by
  have h : totalDiff P s ∘ₗ totalDiff P s = totalDiff P s ∘ₗ
      ∑ n ∈ s, totalInc P s (n + 1) ∘ₗ (P.d n (n + 1)).hom ∘ₗ totalPr P s n := rfl
  rw [h, linearMap_comp_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [← LinearMap.comp_assoc, totalDiff_comp_totalInc hs, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (f := totalPr P s n), ← ModuleCat.hom_comp, P.d_comp_d]
  simp

/-- `totalIdem` is idempotent. -/
private lemma isIdempotentElem_totalIdem (hs : ∀ n ∉ s, Subsingleton (P.X n)) (n : ℤ) :
    IsIdempotentElem (totalIdem P s n) := by
  rw [IsIdempotentElem, Module.End.mul_eq_comp, totalIdem, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (f := totalPr P s n) (g := totalInc P s n), totalPr_comp_totalInc hs,
    LinearMap.id_comp]

/-- The inclusion of a term outside `s` is zero. -/
private lemma totalInc_eq_zero {n : ℤ} (hn : n ∉ s) : totalInc P s n = 0 := by
  simp [totalInc, hn]

/-- The inclusion of a term followed by its projection is the identity, on elements. -/
private lemma totalPr_totalInc_apply (hs : ∀ n ∉ s, Subsingleton (P.X n)) {n : ℤ} (y : P.X n) :
    totalPr P s n (totalInc P s n y) = y :=
  LinearMap.congr_fun (totalPr_comp_totalInc hs n) y

/-- The projection followed by the inclusion is the identity on the range of `totalIdem`. -/
private lemma totalInc_totalPr_of_mem_range (hs : ∀ n ∉ s, Subsingleton (P.X n)) {n : ℤ}
    {x : totalModule P s} (hx : x ∈ LinearMap.range (totalIdem P s n)) :
    totalInc P s n (totalPr P s n x) = x := by
  obtain ⟨z, rfl⟩ := hx
  simp only [totalIdem, LinearMap.comp_apply]
  rw [totalPr_totalInc_apply hs]

/-- The range of `totalIdem` in degree `n` is the term in degree `n`. -/
private def rangeTotalIdemEquiv (hs : ∀ n ∉ s, Subsingleton (P.X n)) (n : ℤ) :
    LinearMap.range (totalIdem P s n) ≃ₗ[S] P.X n where
  toFun x := totalPr P s n x.1
  map_add' x y := by simp
  map_smul' r x := by simp
  invFun y := ⟨totalInc P s n y, totalInc P s n y, by
    simp only [totalIdem, LinearMap.comp_apply]
    rw [totalPr_totalInc_apply hs]⟩
  left_inv x := Subtype.ext (totalInc_totalPr_of_mem_range hs x.2)
  right_inv y := totalPr_totalInc_apply hs y

/-- A complex that is zero outside the degrees of `s` is the complex of the idempotents of the
product of its terms. -/
private def complexOfIdempotentsTotalIso (hs : ∀ n ∉ s, Subsingleton (P.X n)) :
    complexOfIdempotents (totalModule P s) (totalIdem P s) (totalDiff P s)
      (totalDiff_comp_totalIdem hs) (totalDiff_comp_totalDiff hs) ≅ P :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (rangeTotalIdemEquiv hs n).toModuleIso) (by
      rintro n _ rfl
      ext x
      simp only [complexOfIdempotents, CochainComplex.of_d]
      change P.d n (n + 1) (totalPr P s n x.1) = totalPr P s (n + 1) (totalDiff P s x.1)
      rw [← LinearMap.comp_apply (totalPr P s (n + 1)), totalPr_comp_totalDiff hs]
      rfl)

end TotalModule

section EventualFlatness

universe uK

/-- The map from a directed colimit of algebras to `R` is bijective if and only if every element of
`R` comes from some term and every element of a term that is zero in `R` is zero in a later term. -/
private theorem directLimit_algebra_lift_bijective_iff
    {J : Type*} [Preorder J] [Nonempty J] [IsDirectedOrder J] {A : Type*} [CommRing A]
    {S : J → Type*} [∀ j, CommRing (S j)] [∀ j, Algebra A (S j)]
    (f : ∀ i j, i ≤ j → S i →ₐ[A] S j) [DirectedSystem S fun i j h ↦ ⇑(f i j h)]
    {R : Type*} [CommRing R] [Algebra A R] (g : ∀ j, S j →ₐ[A] R)
    (hf : ∀ i j (h : i ≤ j) (x : S i), g j (f i j h x) = g i x) :
    Function.Bijective (DirectLimit.Algebra.lift S f R g hf) ↔
      (∀ r : R, ∃ (j : J) (s : S j), g j s = r) ∧
      (∀ (j : J) (s : S j), g j s = 0 → ∃ (k : J) (hjk : j ≤ k), f j k hjk s = 0) := by
  constructor
  · intro h
    constructor
    · intro r
      obtain ⟨z, hz⟩ := h.2 r
      obtain ⟨j, s, rfl⟩ := DirectLimit.exists_eq_mk f z
      exact ⟨j, s, hz⟩
    · intro j s hs
      have hz : DirectLimit.Algebra.lift S f R g hf (DirectLimit.Algebra.of S f j s) =
          DirectLimit.Algebra.lift S f R g hf (DirectLimit.Algebra.of S f j 0) := by
        simpa only [DirectLimit.Algebra.lift_of, map_zero] using hs
      obtain ⟨k, hjk, _, heq⟩ := Quotient.exact (h.1 hz)
      exact ⟨k, hjk, by simpa using heq⟩
  · rintro ⟨hsurj, hinj⟩
    exact directLimit_algebra_lift_bijective f g hf hsurj hinj

/-- Every element of `R` comes from some `R_l` with `l` above `k`. -/
private theorem exists_directed_stage_element {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    {K : Type*} [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final]
    (k : K) (x : c.pt) :
    ∃ (l : K) (_ : k ≤ l) (y : F.obj (G.obj l)), (c.ι.app (G.obj l)).hom y = x := by
  obtain ⟨i, y, rfl⟩ := exists_stage_element hc x
  obtain ⟨l, ⟨t⟩⟩ := ((Functor.final_iff_of_isFiltered G).1 inferInstance).1 i
  obtain ⟨m, hkm, hlm⟩ := directed_of (· ≤ ·) k l
  refine ⟨m, hkm, (F.map (t ≫ G.map (homOfLE hlm))).hom y, ?_⟩
  exact congrArg (fun q : F.obj i ⟶ c.pt ↦ q.hom y) (c.w (t ≫ G.map (homOfLE hlm)))

/-- An element of `R_k` that is zero in `R` is zero in some `R_l` with `l` above `k`. -/
private theorem exists_directed_stage_eq_zero {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    {K : Type*} [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final]
    {k : K} (y : F.obj (G.obj k)) (hy : (c.ι.app (G.obj k)).hom y = 0) :
    ∃ (k' : K) (h : k ≤ k'), (F.map (G.map (homOfLE h))).hom y = 0 := by
  obtain ⟨i, f, g, hf⟩ := (stage_elements_eq_iff hc y (0 : F.obj (G.obj k))).mp
    (by simpa using hy)
  obtain ⟨k₁, ⟨t⟩⟩ := ((Functor.final_iff_of_isFiltered G).1 inferInstance).1 i
  obtain ⟨k₂, hk₁, hk₂⟩ := directed_of (· ≤ ·) k k₁
  obtain ⟨k', h', he⟩ := final_exists_coeq_le G (f ≫ t ≫ G.map (homOfLE hk₂))
    (G.map (homOfLE hk₁))
  refine ⟨k', hk₁.trans h', ?_⟩
  have hmap : G.map (homOfLE (hk₁.trans h')) = G.map (homOfLE hk₁) ≫ G.map (homOfLE h') := by
    rw [← G.map_comp]; rfl
  rw [hmap, ← he]
  simp [Functor.map_comp, hf]

/-- The semilinear map `S ⊗ M → T ⊗ M` of a homomorphism of algebras `S → T`. -/
private def tensorProductMapSemilinear {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] (f : S →ₐ[A] T)
    (M : Type*) [AddCommGroup M] [Module A M] : S ⊗[A] M →ₛₗ[f.toRingHom] T ⊗[A] M where
  __ := (LinearMap.rTensor M f.toLinearMap).toAddHom
  map_smul' r x := by
    change LinearMap.rTensor M f.toLinearMap (r • x) =
      f r • LinearMap.rTensor M f.toLinearMap x
    induction x using TensorProduct.inductionOn with
    | tmul s m => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simpa only [smul_add, map_add] using congrArg₂ (· + ·) hx hy

/-- `tensorProductMapSemilinear` is functorial. -/
private lemma tensorProductMapSemilinear_comp {A S T U : Type*} [CommRing A] [CommRing S]
    [CommRing T] [CommRing U] [Algebra A S] [Algebra A T] [Algebra A U] (f : S →ₐ[A] T)
    (g : T →ₐ[A] U) (h : S →ₐ[A] U) (hh : ∀ x, g (f x) = h x) (M : Type*) [AddCommGroup M]
    [Module A M] (x : S ⊗[A] M) :
    tensorProductMapSemilinear g M (tensorProductMapSemilinear f M x) =
      tensorProductMapSemilinear h M x := by
  change LinearMap.rTensor M g.toLinearMap (LinearMap.rTensor M f.toLinearMap x) =
    LinearMap.rTensor M h.toLinearMap x
  rw [← LinearMap.rTensor_comp_apply,
    (LinearMap.ext hh : g.toLinearMap ∘ₗ f.toLinearMap = h.toLinearMap)]

/-- A semilinear map `N → N'` along `S → T` with an isomorphism `T ⊗ N ≅ N'` is a base change. -/
private lemma isBaseChange_of_semilinearMap {S T N N' : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module T N'] (n : N →ₛₗ[f] N')
    (e : letI := f.toAlgebra; T ⊗[S] N ≃ₗ[T] N')
    (he : letI := f.toAlgebra; ∀ x : N, e (1 ⊗ₜ[S] x) = n x) :
    letI := f.toAlgebra
    letI := Module.compHom N' f
    letI : IsScalarTower S T N' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsBaseChange T (⟨n.toAddHom, n.map_smul'⟩ : N →ₗ[S] N') :=
  letI := f.toAlgebra
  letI := Module.compHom N' f
  letI : IsScalarTower S T N' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  IsBaseChange.of_equiv e he

/-- Restriction of `R ⊗ A₀`-modules to `R`. -/
private lemma tmul_one_smul {R₀ R A₀ N : Type*} [CommRing R₀] [CommRing R] [CommRing A₀]
    [Algebra R₀ R] [Algebra R₀ A₀] [AddCommGroup N] [Module (R ⊗[R₀] A₀) N] [Module R N]
    [IsScalarTower R (R ⊗[R₀] A₀) N] (r : R) (x : N) : (r ⊗ₜ[R₀] (1 : A₀)) • x = r • x :=
  IsScalarTower.algebraMap_smul (R ⊗[R₀] A₀) r x

/-- An isomorphism `T ⊗ (S ⊗ M) ≅ T ⊗ M` extends `tensorProductMapSemilinear`. -/
private lemma exists_linearEquiv_one_tmul_eq {A S T : Type*} [CommRing A] [CommRing S]
    [CommRing T] [Algebra A S] [Algebra A T] (f : S →ₐ[A] T) (M : Type*) [AddCommGroup M]
    [Module A M] :
    letI := f.toRingHom.toAlgebra
    ∃ e : T ⊗[S] (S ⊗[A] M) ≃ₗ[T] T ⊗[A] M, ∀ x, e (1 ⊗ₜ x) = tensorProductMapSemilinear f M x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower A S T := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  exact ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange A S T T M,
    fun x ↦ (cancelBaseChange_tmul_eq_smul_rTensor 1 x).trans (one_smul _ _)⟩

/-- `tensorProductMapSemilinear` of the identity is the identity. -/
private lemma tensorProductMapSemilinear_id {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    (f : S →ₐ[A] S) (hf : ∀ x, f x = x) (M : Type*) [AddCommGroup M] [Module A M]
    (x : S ⊗[A] M) : tensorProductMapSemilinear f M x = x := by
  obtain rfl : f = AlgHom.id A S := AlgHom.ext hf
  exact LinearMap.rTensor_id_apply M S x

/-- For a directed colimit `R` of algebras `S_j`, the module `R ⊗ M` is that of the `S_j ⊗ M`. -/
private lemma tensorProductMapSemilinear_directedSystem {A : Type*} [CommRing A] {J : Type*}
    [Preorder J] [Nonempty J] [IsDirectedOrder J] {S : J → Type*} [∀ j, CommRing (S j)]
    [∀ j, Algebra A (S j)] (f : ∀ i j, i ≤ j → S i →ₐ[A] S j)
    [DirectedSystem S fun i j h ↦ ⇑(f i j h)] {R : Type*} [CommRing R] [Algebra A R]
    (g : ∀ j, S j →ₐ[A] R) (hfg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x)
    (hg₁ : ∀ x, ∃ i y, g i y = x)
    (hg₂ : ∀ i y, g i y = 0 → ∃ (j : J) (h : i ≤ j), f i j h y = 0)
    (M : Type*) [AddCommGroup M] [Module A M] :
    (∀ x, ∃ i y, tensorProductMapSemilinear (g i) M y = x) ∧
      ∀ i y, tensorProductMapSemilinear (g i) M y = 0 →
        ∃ (j : J) (h : i ≤ j), tensorProductMapSemilinear (f i j h) M y = 0 := by
  let (j : J) : Algebra (S j) R := (g j).toRingHom.toAlgebra
  have (j : J) : IsScalarTower A (S j) R := .of_algebraMap_eq fun x ↦ ((g j).commutes x).symm
  have hM := DCAG.ColimitPresentation.FPModules.isModuleColimit f hfg hg₁ hg₂ M
  exact ⟨hM.jointly_surjective, fun i y hy ↦
    (hM.exists_eq_of_canonMod_eq i y 0 (hy.trans (map_zero _).symm)).imp
      fun j ⟨h, hj⟩ ↦ ⟨h, hj.trans (map_zero (tensorProductMapSemilinear (f i j h) M))⟩⟩

/-- The algebra `A → A ⊗ A₀` of Mathlib is that of the homomorphism `includeLeftRingHom`. -/
private lemma includeLeftRingHom_toAlgebra {R₀ A₀ A : Type*} [CommRing R₀] [CommRing A₀]
    [CommRing A] [Algebra R₀ A₀] [Algebra R₀ A] :
    (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R₀] A₀).toAlgebra =
      Algebra.TensorProduct.leftAlgebra :=
  Algebra.algebra_ext _ _ fun _ ↦ rfl

/-- Flatness over `A` of an `A ⊗ A₀`-module, for the restriction along `includeLeftRingHom`. -/
private lemma flat_of_compHom_includeLeftRingHom {R₀ A₀ A N : Type*} [CommRing R₀] [CommRing A₀]
    [CommRing A] [Algebra R₀ A₀] [Algebra R₀ A] [AddCommGroup N] [Module (A ⊗[R₀] A₀) N]
    [hN : Module A N] [IsScalarTower A (A ⊗[R₀] A₀) N]
    (h : letI := Module.compHom N (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R₀] A₀)
      Module.Flat A N) : Module.Flat A N := by
  have hm : Module.compHom N (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R₀] A₀) = hN :=
    Module.ext' _ _ tmul_one_smul
  exact hm ▸ h

/-- The square of `A → A'` and `A ⊗ A₀ → A' ⊗ A₀` is a pushout. -/
private lemma isPushout_includeLeft {R₀ A₀ A A' : Type*} [CommRing R₀] [CommRing A₀] [CommRing A]
    [CommRing A'] [Algebra R₀ A₀] [Algebra R₀ A] [Algebra R₀ A'] (a : A →ₐ[R₀] A')
    (b : A ⊗[R₀] A₀ →+* A' ⊗[R₀] A₀)
    (hb : ∀ x, b x = Algebra.TensorProduct.map a (AlgHom.id R₀ A₀) x) :
    letI := a.toRingHom.toAlgebra
    letI := b.toAlgebra
    ∃ _ : IsScalarTower A (A ⊗[R₀] A₀) (A' ⊗[R₀] A₀),
      Algebra.IsPushout A A' (A ⊗[R₀] A₀) (A' ⊗[R₀] A₀) := by
  let := a.toRingHom.toAlgebra
  let := b.toAlgebra
  have : IsScalarTower R₀ A A' := .of_algebraMap_eq fun r ↦ (a.commutes r).symm
  have ht : IsScalarTower A (A ⊗[R₀] A₀) (A' ⊗[R₀] A₀) := .of_algebraMap_eq fun x ↦ by
    change (a x) ⊗ₜ[R₀] 1 = b (x ⊗ₜ[R₀] 1)
    rw [hb, Algebra.TensorProduct.map_tmul, map_one]
  refine ⟨ht, Algebra.IsPushout.tensorProduct_tensorProduct R₀ A₀ A A' ?_⟩
  ext x
  change b (1 ⊗ₜ[R₀] x) = 1 ⊗ₜ[R₀] x
  rw [hb, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

section DirectedSystem

variable {R₀ : Type uR} [CommRing R₀] {A₀ : Type uA} [CommRing A₀] [Algebra R₀ A₀]
  [Algebra.FinitePresentation R₀ A₀] {J : Type uK} [Preorder J] [Nonempty J] [IsDirectedOrder J]
  {A : J → Type uR} [∀ j, CommRing (A j)] [∀ j, Algebra R₀ (A j)]
  (a : ∀ i j, i ≤ j → A i →ₐ[R₀] A j) [ha : DirectedSystem A fun i j h ↦ ⇑(a i j h)]
  {R : Type uR} [CommRing R] [Algebra R₀ R] (ρ : ∀ j, A j →ₐ[R₀] R)
  {B₀ : Type (max uR uA)} [CommRing B₀] [∀ j, Algebra B₀ (A j ⊗[R₀] A₀)] [Algebra B₀ (R ⊗[R₀] A₀)]
  (f : ∀ i j, i ≤ j → A i ⊗[R₀] A₀ →ₐ[B₀] A j ⊗[R₀] A₀)
  [hs : DirectedSystem (fun j ↦ A j ⊗[R₀] A₀) fun i j h ↦ ⇑(f i j h)]
  (g : ∀ j, A j ⊗[R₀] A₀ →ₐ[B₀] R ⊗[R₀] A₀)

/-- Let `R` be the directed colimit of the `R₀`-algebras `A_j` and `R ⊗ A₀` that of the `A_j ⊗ A₀`,
as algebras over `B₀`. A finitely presented `B₀`-module whose base change to `R ⊗ A₀` is flat over
`R` is flat over some `A_j` after base change to `A_j ⊗ A₀`. -/
private theorem exists_flat_tensorProduct_of_directedSystem
    (hρ : ∀ i j (h : i ≤ j) x, ρ j (a i j h x) = ρ i x) (hρ₁ : ∀ x : R, ∃ i y, ρ i y = x)
    (hρ₂ : ∀ i y, ρ i y = 0 → ∃ (j : J) (h : i ≤ j), a i j h y = 0)
    (hf : ∀ i j h x, f i j h x = Algebra.TensorProduct.map (a i j h) (AlgHom.id R₀ A₀) x)
    (hg : ∀ i x, g i x = Algebra.TensorProduct.map (ρ i) (AlgHom.id R₀ A₀) x)
    (hfg : ∀ i j (h : i ≤ j) x, g j (f i j h x) = g i x) (hg₁ : ∀ x, ∃ i y, g i y = x)
    (hg₂ : ∀ i y, g i y = 0 → ∃ (j : J) (h : i ≤ j), f i j h y = 0)
    (M : Type uM) [AddCommGroup M] [Module B₀ M] [Module.FinitePresentation B₀ M]
    [Module.Flat R ((R ⊗[R₀] A₀) ⊗[B₀] M)] :
    ∃ i, Module.Flat (A i) ((A i ⊗[R₀] A₀) ⊗[B₀] M) := by
  obtain ⟨hM₁, hM₂⟩ := tensorProductMapSemilinear_directedSystem f g hfg hg₁ hg₂ M
  let γ (i : J) : A i →+* A i ⊗[R₀] A₀ := Algebra.TensorProduct.includeLeftRingHom
  have hγ (i : J) (x : A i) : g i (γ i x) = ρ i x ⊗ₜ 1 := by simp [γ, hg]
  obtain ⟨i, hi⟩ := (Module.Flat.exists_flat_models_and_eventually_flat.{uR, max uR uA,
      max uR uA uM, uK, uR, max uR uA, max uR uA uM, uR, max uR uA, max uR uA uM}
      (R := R) (S := R ⊗[R₀] A₀) (M := (R ⊗[R₀] A₀) ⊗[B₀] M)).2.2 J inferInstance inferInstance
    inferInstance A (fun j ↦ A j ⊗[R₀] A₀) (fun j ↦ (A j ⊗[R₀] A₀) ⊗[B₀] M) (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (fun i j h ↦ (a i j h).toRingHom) (fun i j h ↦ (f i j h).toRingHom) ha hs γ
    (fun i j h ↦ tensorProductMapSemilinear (f i j h) M) (fun i ↦ (ρ i).toRingHom)
    (fun i ↦ (g i).toRingHom) (fun i ↦ (tensorProductMapSemilinear (g i) M).toAddMonoidHom)
    (fun i j h ↦ RingHom.ext fun x ↦ by simp [γ, hf])
    (fun i ↦ tensorProductMapSemilinear_id _
      (DirectedSystem.map_self (f := fun i j h ↦ ⇑(f i j h)) (i := i)) M)
    (fun i j l h h' ↦ tensorProductMapSemilinear_comp _ _ _
      (DirectedSystem.map_map (f := fun i j h ↦ ⇑(f i j h)) h h') M)
    (fun i j h ↦ funext (hρ i j h)) (fun i j h ↦ funext (hfg i j h))
    (fun i j h ↦ tensorProductMapSemilinear_comp _ _ _ (hfg i j h) M)
    (fun i ↦ RingHom.ext fun x ↦ (hγ i x).symm)
    (fun i x m ↦ ((tensorProductMapSemilinear (g i) M).map_smulₛₗ _ _).trans
      ((congrArg (· • _) (hγ i x)).trans (tmul_one_smul _ _)))
    (fun i ↦ (tensorProductMapSemilinear (g i) M).map_smulₛₗ) hρ₁ hρ₂ hg₁ hg₂
    hM₁ hM₂ (fun i ↦ by rw [includeLeftRingHom_toAlgebra]; infer_instance)
    (fun _ ↦ inferInstance) (fun i j h ↦ by
      obtain ⟨_, hp⟩ := isPushout_includeLeft (a i j h) (f i j h).toRingHom (hf i j h)
      convert! hp using 1 <;> exact Algebra.algebra_ext _ _ fun _ ↦ rfl)
    (fun i j h ↦ by
      obtain ⟨e, he⟩ := exists_linearEquiv_one_tmul_eq (f i j h) M
      exact isBaseChange_of_semilinearMap _ (tensorProductMapSemilinear (f i j h) M) e he)
  exact ⟨i, flat_of_compHom_includeLeftRingHom (hi i le_rfl)⟩

end DirectedSystem

/-- A finitely presented module over `A_k` whose base change to `A` is flat over `R` is flat over
`R_l` after base change to some `A_l`. -/
private theorem exists_stage_flat_baseChange {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    [Algebra.FinitePresentation R₀ A₀]
    {K : Type uK} [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final]
    (k : K) (M : Type uM) [AddCommGroup M] [Module (stageAlgebra F A₀ (G.obj k)) M]
    [Module.FinitePresentation (stageAlgebra F A₀ (G.obj k)) M] :
    letI := (stageToLimitMap c A₀ (G.obj k)).toAlgebra
    Module.Flat c.pt ((c.pt ⊗[R₀] A₀) ⊗[stageAlgebra F A₀ (G.obj k)] M) →
    ∃ (l : K) (h : k ≤ l),
      letI := (stageDirectedMap F A₀ G k l h).toRingHom.toAlgebra
      Module.Flat (F.obj (G.obj l)) (stageAlgebra F A₀ (G.obj l) ⊗[stageAlgebra F A₀ (G.obj k)] M)
        := by
  classical
  let := (stageToLimitMap c A₀ (G.obj k)).toAlgebra
  intro hflat
  have := isDirectedOrder_upperSet k
  have : Nonempty {l : K // k ≤ l} := ⟨⟨k, le_rfl⟩⟩
  let (l : {l : K // k ≤ l}) := (stageDirectedMap F A₀ G k l.1 l.2).toRingHom.toAlgebra
  obtain ⟨f, hf, hsys, g, hg, hfg, hbij⟩ := stage_above_directLimit_lift_bijective hc A₀ G k
  obtain ⟨hg₁, hg₂⟩ := (directLimit_algebra_lift_bijective_iff f g hfg).mp hbij
  let a (i j : {l : K // k ≤ l}) (h : i ≤ j) := (F.map (G.map (homOfLE h))).hom
  have : DirectedSystem (fun l : {l : K // k ≤ l} ↦ F.obj (G.obj l.1)) fun i j h ↦ ⇑(a i j h) := by
    have := directedSystem_commAlgCat (G ⋙ F)
    let q := fun (i j : K) (h : i ≤ j) ↦ ⇑((G ⋙ F).map (homOfLE h)).hom
    exact ⟨fun i x ↦ DirectedSystem.map_self (f := q) (i := i.1) x,
      fun _ _ i hij hjl x ↦ DirectedSystem.map_map (f := q) (i := i.1) hij hjl x⟩
  obtain ⟨i, hi⟩ := exists_flat_tensorProduct_of_directedSystem a
    (fun i ↦ (c.ι.app (G.obj i.1)).hom) f g
    (fun i j h x ↦ congrArg (fun q ↦ q.hom x) (c.w (G.map (homOfLE h))))
    (fun x ↦ (exists_directed_stage_element hc G k x).elim fun l ⟨hl, y, hy⟩ ↦ ⟨⟨l, hl⟩, y, hy⟩)
    (fun i y hy ↦ (exists_directed_stage_eq_zero hc G y hy).elim
      fun j ⟨hij, hj⟩ ↦ ⟨⟨j, i.2.trans hij⟩, hij, hj⟩)
    hf hg hfg hg₁ hg₂ M
  exact ⟨i.1, i.2, hi⟩

end EventualFlatness

end PseudoCoherence
