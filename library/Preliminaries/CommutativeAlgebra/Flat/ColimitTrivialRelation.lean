/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ColimitTrivialRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Order.Filter.Subsingleton
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG

/-!
# Relations over a filtered colimit of rings

Let `R` be the colimit of a directed system of rings `A i` and let `M` be the colimit of a
compatible system of `A i`-modules `N i`.

## Main results

* `Module.exists_hom_isTrivialRelation_of_isColimit`: if `M` is flat over `R`, then a relation
  `∑ aₖ • vₖ = 0` at a stage becomes trivial at a later stage, in the sense of
  `Module.IsTrivialRelation`.
* `Module.Flat.of_isColimit_of_forall_exists_ge_flat`: if `N j` is flat over `A j` for arbitrarily
  large `j`, then `M` is flat over `R`.
* `Ideal.exists_tmul_vanishing_certificate`, `Ideal.sum_tmul_eq_zero_of_vanishing_certificate`: an
  element `∑ₖ pₖ ⊗ yₖ` of `I ⊗_R N` vanishes if and only if finitely many equations hold.
* `Ideal.exists_hom_tmul_eq_zero_of_isColimit`: an element that comes from a stage and vanishes in
  `I ⊗_R M` vanishes at a later stage `j` in `I_j ⊗_{A j} N j`, where `I_j` is the preimage of `I`.
* `Module.sum_tmul_eq_zero_of_mem_ker_rTensor`, `Module.sum_tmul_eq_zero_of_mem_ker_rTensor'`: the
  map `Ker(I ⊗_R M → M) → I' ⊗_{R'} M'` vanishes if the generating syzygies become trivial, or
  vanish, over `M'`.
-/

@[expose] public section

universe u

open CategoryTheory Filter Limits
open scoped TensorProduct

namespace Module

/-- Transition maps of a diagram in a concrete category compose, whatever the chosen composite. -/
private theorem map_map_apply {C : Type*} [Category C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {Λ : Type*} [Preorder Λ]
    (F : Λ ⥤ C) {p q r : Λ} (f : p ⟶ q) (g : q ⟶ r) (f' : p ⟶ r) (x : ToType (F.obj p)) :
    F.map g (F.map f x) = F.map f' x := by
  rw [← CategoryTheory.comp_apply, ← F.map_comp, Subsingleton.elim (f ≫ g) f']

/-- A cocone leg of a diagram in a concrete category is compatible with transition maps. -/
private theorem app_map_const {C : Type*} [Category C] {FC : C → C → Type*} {CC : C → Type*}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {Λ : Type*} [Preorder Λ]
    {F : Λ ⥤ C} {X : C} (τ : F ⟶ (Functor.const Λ).obj X) {p q : Λ} (f : p ⟶ q)
    (x : ToType (F.obj p)) : τ.app q (F.map f x) = τ.app p x := by
  simp

/-- Every element of a directed colimit comes from all sufficiently large stages. -/
private theorem eventually_exists_app_eq {C : Type*} [Category C] {FC : C → C → Type*}
    {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {Λ : Type u} [Preorder Λ] {F : Λ ⥤ C}
    [PreservesColimit F (forget C)] {X : C} {τ : F ⟶ (Functor.const Λ).obj X}
    (hX : IsColimit (Cocone.mk X τ)) (x : ToType X) :
    ∀ᶠ j in atTop, ∃ y : ToType (F.obj j), τ.app j y = x := by
  obtain ⟨j, y, hy⟩ := Concrete.isColimit_exists_rep F hX x
  filter_upwards [eventually_ge_atTop j] with k hk
  exact ⟨F.map (homOfLE hk) y, (app_map_const τ (homOfLE hk) y).trans hy⟩

/-- Two elements of a stage that agree in the colimit agree at all sufficiently large stages. -/
private theorem eventually_map_eq {C : Type*} [Category C] {FC : C → C → Type*}
    {CC : C → Type u} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)] {F : Λ ⥤ C}
    [PreservesColimit F (forget C)] {X : C} {τ : F ⟶ (Functor.const Λ).obj X}
    (hX : IsColimit (Cocone.mk X τ)) {i : Λ} {x y : ToType (F.obj i)}
    (h : τ.app i x = τ.app i y) : ∀ᶠ j in atTop, ∀ g : i ⟶ j, F.map g x = F.map g y := by
  obtain ⟨j, f, f', hf⟩ := Concrete.isColimit_exists_of_rep_eq F hX x y h
  filter_upwards [eventually_ge_atTop j] with k hk g
  rw [← map_map_apply F f (homOfLE hk) g, hf, map_map_apply F f' (homOfLE hk) g]

section System

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {Λ : Type u} [Preorder Λ]
  {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}} (mod : ∀ i, Module (A.obj i) (N.obj i))

/-- The transition map `N i → N j` as a semilinear map over `A i → A j`. -/
private def transition
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m) {i j : Λ} (h : i ⟶ j) :
    N.obj i →ₛₗ[(A.map h).hom] N.obj j :=
  ⟨(N.map h).hom.toAddHom, hsmul h⟩

private theorem map_sum_smul
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m) {i j : Λ} (h : i ⟶ j) {ι : Type*} [Fintype ι]
    (c : ι → A.obj i) (y : ι → N.obj i) :
    N.map h (∑ l, c l • y l) = ∑ l, A.map h (c l) • N.map h (y l) :=
  (map_sum (transition mod hsmul h) _ _).trans (Finset.sum_congr rfl fun l _ ↦ hsmul h (c l) (y l))

private theorem app_sum_smul {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hν : ∀ (i : Λ) (a : A.obj i) (m : N.obj i),
      (ν.app i (a • m) : M) = HSMul.hSMul (α := R) (β := M) (ρ.app i a) (ν.app i m)) (j : Λ)
    {ι : Type*} [Fintype ι] (c : ι → A.obj j) (y : ι → N.obj j) :
    (ν.app j (∑ l, c l • y l) : M) =
      ∑ l, HSMul.hSMul (α := R) (β := M) (ρ.app j (c l)) (ν.app j (y l)) :=
  (map_sum (ν.app j).hom _ _).trans (Finset.sum_congr rfl fun l _ ↦ hν j (c l) (y l))

end System

/-- A relation over a filtered colimit of rings becomes trivial at a finite stage. -/
theorem exists_hom_isTrivialRelation_of_isColimit
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Flat R M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m)
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hν : ∀ (i : Λ) (a : A.obj i) (m : N.obj i),
      (ν.app i (a • m) : M) = HSMul.hSMul (α := R) (β := M) (ρ.app i a) (ν.app i m))
    {i : Λ} {n : ℕ} (a : Fin n → A.obj i) (v : Fin n → N.obj i)
    (hav : ∑ k, a k • v k = 0) :
    ∃ (j : Λ) (h : i ⟶ j),
      Module.IsTrivialRelation (fun k ↦ A.map h (a k)) (fun k ↦ N.map h (v k)) := by
  -- flatness makes the relation trivial over `R`
  obtain ⟨m, c, y, hc, hy⟩ : IsTrivialRelation (R := R) (M := M) (fun k ↦ ρ.app i (a k))
      (fun k ↦ ν.app i (v k)) := Flat.isTrivialRelation_of_sum_smul_eq_zero (by
    rw [← app_sum_smul mod hν, hav]
    exact map_zero (ν.app i).hom)
  -- the coefficients lift to a stage `j₁`
  obtain ⟨j₁, hi, hC, hY⟩ := ((eventually_ge_atTop i).and
    ((eventually_all.2 fun k ↦ eventually_all.2 fun l ↦ eventually_exists_app_eq hR (c k l)).and
      (eventually_all.2 fun l ↦ eventually_exists_app_eq hM (y l)))).exists
  choose C hC using hC
  choose Y hY using hY
  -- and the equations hold at a later stage `j`
  have h₁ (k) : ν.app j₁ (N.map (homOfLE hi) (v k)) = ν.app j₁ (∑ l, C k l • Y l) := by
    refine (app_map_const ν (homOfLE hi) _).trans
      ((hc k).trans ((app_sum_smul mod hν j₁ (C k) Y).trans ?_).symm)
    simp only [hC, hY]
  have h₂ (l) : ρ.app j₁ (∑ k, A.map (homOfLE hi) (a k) * C k l) = ρ.app j₁ 0 := by
    refine (map_sum (ρ.app j₁).hom _ _).trans (Eq.trans ?_ ((hy l).trans (map_zero _).symm))
    exact Finset.sum_congr rfl fun k _ ↦ (map_mul (ρ.app j₁).hom _ _).trans
      (congrArg₂ (· * ·) (app_map_const ρ _ _) (hC k l))
  obtain ⟨j, hj, h₁, h₂⟩ := ((eventually_ge_atTop j₁).and
    ((eventually_all.2 fun k ↦ eventually_map_eq hM (h₁ k)).and
      (eventually_all.2 fun l ↦ eventually_map_eq hR (h₂ l)))).exists
  let g := homOfLE hj
  refine ⟨j, homOfLE (hi.trans hj), m, fun k l ↦ A.map g (C k l), fun l ↦ N.map g (Y l),
    fun k ↦ ?_, fun l ↦ ?_⟩
  · exact (map_map_apply N _ g _ _).symm.trans ((h₁ k g).trans (map_sum_smul mod hsmul ..))
  · refine Eq.trans ?_ ((h₂ l g).trans (map_zero (A.map g).hom))
    refine ((map_sum (A.map g).hom _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)).symm
    exact (map_mul (A.map g).hom _ _).trans (congrArg (· * _) (map_map_apply A _ g _ _))

/-- A semilinear map preserves trivial relations. -/
private theorem IsTrivialRelation.map {R S M N : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] {σ : R →+* S} (g : M →ₛₗ[σ] N) {n : ℕ}
    {f : Fin n → R} {x : Fin n → M} (H : IsTrivialRelation f x) :
    IsTrivialRelation (fun k ↦ σ (f k)) (fun k ↦ g (x k)) := by
  obtain ⟨p, c, y, hx, hf⟩ := H
  exact ⟨p, fun k l ↦ σ (c k l), fun l ↦ g (y l), fun k ↦ by simp [hx k],
    fun l ↦ by simp only [← map_mul, ← map_sum, hf l, map_zero]⟩

/-- Pushing a trivial relation forward along the system keeps it trivial. -/
theorem IsTrivialRelation.mapOfSystem
    {Λ : Type u} [Preorder Λ]
    {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m)
    {i j : Λ} (h : i ⟶ j) {n : ℕ} {f : Fin n → A.obj i} {x : Fin n → N.obj i}
    (H : Module.IsTrivialRelation f x) :
    Module.IsTrivialRelation (fun k ↦ A.map h (f k)) (fun k ↦ N.map h (x k)) :=
  H.map (transition mod hsmul h)

/-- `IsTrivialRelation.mapOfSystem` with the composite rewritten: a relation trivialized at
`j` is trivialized at any `j'` above it, and the conclusion is stated with the transition map
`i ⟶ j'` itself. -/
theorem IsTrivialRelation.mapOfSystem' {Λ : Type u} [Preorder Λ]
    {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m)
    {i j j' : Λ} (h : i ⟶ j) (g : j ⟶ j') (h' : i ⟶ j') {n : ℕ}
    {f : Fin n → A.obj i} {x : Fin n → N.obj i}
    (H : Module.IsTrivialRelation (fun k ↦ A.map h (f k)) (fun k ↦ N.map h (x k))) :
    Module.IsTrivialRelation (fun k ↦ A.map h' (f k)) (fun k ↦ N.map h' (x k)) := by
  have H2 := IsTrivialRelation.mapOfSystem mod hsmul g H
  simpa only [map_map_apply A h g h', map_map_apply N h g h'] using H2

/-- A trivial relation with coefficients in an ideal `I` dies in `I ⊗ M`. -/
theorem IsTrivialRelation.sum_tmul_eq_zero {R : Type*} [CommRing R] {I : Ideal R}
    {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (α : Fin n → I) {u : Fin n → M}
    (h : Module.IsTrivialRelation (fun k ↦ (α k : R)) u) :
    ∑ k, (α k) ⊗ₜ[R] (u k) = (0 : ↥I ⊗[R] M) := by
  obtain ⟨p, c, y, hu, hc⟩ := h
  exact TensorProduct.sum_tmul_eq_zero_of_vanishesTrivially R
    ⟨p, c, y, hu, fun l ↦ Subtype.ext (by simpa [mul_comm] using hc l)⟩

/-- Every element of `I ⊗[R] M` is a combination of a generating family of `I`. -/
theorem _root_.TensorProduct.exists_sum_tmul_of_span_eq {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {I : Ideal R} {n : ℕ} (a : Fin n → I)
    (hspan : Ideal.span (Set.range fun k ↦ (a k : R)) = I) (t : ↥I ⊗[R] M) :
    ∃ v : Fin n → M, t = ∑ k, (a k) ⊗ₜ[R] (v k) := by
  induction t using TensorProduct.inductionOn with
  | tmul x m =>
      have hx : (x : R) ∈ Submodule.span R (Set.range fun k ↦ (a k : R)) := by
        rw [show Submodule.span R (Set.range fun k ↦ (a k : R))
          = (I : Submodule R R) from hspan]
        exact x.2
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
      refine ⟨fun k ↦ r k • m, ?_⟩
      have hxe : x = ∑ k, r k • a k := Subtype.ext (by simpa using hr.symm)
      rw [hxe, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun k _ ↦ TensorProduct.smul_tmul _ _ _
  | add x y hx hy =>
      obtain ⟨vx, hvx⟩ := hx
      obtain ⟨vy, hvy⟩ := hy
      exact ⟨vx + vy, by simp [hvx, hvy, TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

/-- The map `Ker(I ⊗_R M → R ⊗_R M) → I' ⊗_{R'} M'` vanishes if the finitely many generating
syzygies of the generators of `I` vanish in `I' ⊗_{R'} M'`. -/
theorem sum_tmul_eq_zero_of_mem_ker_rTensor'
    {R R' S S' M M' : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R' S'] [Algebra S S']
    [AddCommGroup M] [Module R M] [Module S M]
    [AddCommGroup M'] [Module R' M'] [Module S M'] [Module S' M']
    [IsScalarTower R' S' M'] [IsScalarTower S S' M']
    {I : Ideal R} {I' : Ideal R'} {n : ℕ} (a : Fin n → I)
    (hspan : Ideal.span (Set.range fun k ↦ (a k : R)) = I)
    (f : M →ₗ[S] M') (α : Fin n → I')
    (Φ : ↥I ⊗[R] M →+ ↥I' ⊗[R'] M')
    (hΦ : ∀ (k : Fin n) (m : M), Φ ((a k) ⊗ₜ[R] m) = (α k) ⊗ₜ[R'] (f m))
    {p : ℕ} (w : Fin p → Fin n → M)
    (hwspan : ∀ v : Fin n → M, (∑ k, (a k : R) • v k = 0) →
      ∃ b : Fin p → S, ∀ k, v k = ∑ q, b q • w q k)
    (hvanish : ∀ q, ∑ k, (α k) ⊗ₜ[R'] (f (w q k)) = (0 : ↥I' ⊗[R'] M'))
    (t : ↥I ⊗[R] M) (ht : t ∈ LinearMap.ker (I.subtype.rTensor M)) :
    Φ t = 0 := by
  obtain ⟨v, rfl⟩ := TensorProduct.exists_sum_tmul_of_span_eq a hspan t
  -- the relation satisfied by `v`
  have hv0 : ∑ k, (a k : R) • v k = 0 := by
    simpa using congrArg (TensorProduct.lid R M) (LinearMap.mem_ker.mp ht)
  obtain ⟨b, hb⟩ := hwspan v hv0
  have hstep : ∀ q : Fin p, ∑ k, (α k) ⊗ₜ[R'] (f (b q • w q k)) = (0 : ↥I' ⊗[R'] M') := by
    intro q
    have hsm : ∀ k, f (b q • w q k) = (algebraMap S S' (b q)) • f (w q k) := by
      intro k
      rw [map_smul, IsScalarTower.algebraMap_smul]
    have e : ∑ k, (α k) ⊗ₜ[R'] (f (b q • w q k))
        = LinearMap.lTensor ↥I'
            ((LinearMap.lsmul S' M' (algebraMap S S' (b q))).restrictScalars R')
            (∑ k, (α k) ⊗ₜ[R'] (f (w q k))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg (α k ⊗ₜ[R'] ·) (hsm k)
    rw [e, hvanish q, map_zero]
  rw [map_sum Φ]
  calc ∑ k, Φ ((a k) ⊗ₜ[R] (v k))
      = ∑ k, ∑ q, (α k) ⊗ₜ[R'] (f (b q • w q k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hΦ k, hb k, map_sum, TensorProduct.tmul_sum]
    _ = ∑ q, ∑ k, (α k) ⊗ₜ[R'] (f (b q • w q k)) := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun q _ ↦ hstep q

/-- The `Tor₁` comparison map kills the kernel once the syzygies trivialize. -/
theorem sum_tmul_eq_zero_of_mem_ker_rTensor
    {R R' S S' M M' : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra R S] [Algebra R' S'] [Algebra S S']
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup M'] [Module R' M'] [Module S M'] [Module S' M']
    [IsScalarTower R' S' M'] [IsScalarTower S S' M']
    {I : Ideal R} {I' : Ideal R'} {n : ℕ} (a : Fin n → I)
    (hspan : Ideal.span (Set.range fun k ↦ (a k : R)) = I)
    (f : M →ₗ[S] M') (α : Fin n → I')
    (Φ : ↥I ⊗[R] M →+ ↥I' ⊗[R'] M')
    (hΦ : ∀ (k : Fin n) (m : M), Φ ((a k) ⊗ₜ[R] m) = (α k) ⊗ₜ[R'] (f m))
    {p : ℕ} (w : Fin p → Fin n → M)
    (hwspan : ∀ v : Fin n → M, (∑ k, (a k : R) • v k = 0) →
      ∃ b : Fin p → S, ∀ k, v k = ∑ q, b q • w q k)
    (htriv : ∀ q, IsTrivialRelation (fun k ↦ (α k : R')) (fun k ↦ f (w q k)))
    (t : ↥I ⊗[R] M) (ht : t ∈ LinearMap.ker (I.subtype.rTensor M)) :
    Φ t = 0 := by
  exact sum_tmul_eq_zero_of_mem_ker_rTensor' (S' := S') a hspan f α Φ hΦ w hwspan
    (fun q ↦ IsTrivialRelation.sum_tmul_eq_zero α (htriv q)) t ht

/-- If `N j` is flat over `A j` for arbitrarily large `j`, then the colimit `M` is flat over the
colimit `R`. -/
theorem Flat.of_isColimit_of_forall_exists_ge_flat
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m)
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hν : ∀ (i : Λ) (a : A.obj i) (m : N.obj i),
      (ν.app i (a • m) : M) = HSMul.hSMul (α := R) (β := M) (ρ.app i a) (ν.app i m))
    (hflat : ∀ i : Λ, ∃ j, i ≤ j ∧ Module.Flat ↑(A.obj j) ↑(N.obj j)) :
    Module.Flat R M := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  -- lift the coefficients and the vectors to a stage `j₁`
  obtain ⟨j₁, ha, hv⟩ := ((eventually_all.2 fun k ↦ eventually_exists_app_eq hR (f k)).and
    (eventually_all.2 fun k ↦ eventually_exists_app_eq hM (x k))).exists
  choose a ha using ha
  choose v hv using hv
  -- the relation holds at all large stages, hence at one where `N j` is flat over `A j`
  have h : ν.app j₁ (∑ k, a k • v k) = ν.app j₁ 0 := by
    refine (app_sum_smul mod hν ..).trans (Eq.trans ?_ (map_zero (ν.app j₁).hom).symm)
    simpa only [ha, hv] using hfx
  obtain ⟨j₂, hj₂⟩ := (eventually_map_eq hM h).exists_forall_of_atTop
  obtain ⟨j₃, h₁₃, h₂₃⟩ := exists_ge_ge j₁ j₂
  obtain ⟨j, h₃, hflatj⟩ := hflat j₃
  let g := homOfLE (h₁₃.trans h₃)
  have hzero : ∑ k, A.map g (a k) • N.map g (v k) = 0 :=
    (map_sum_smul mod hsmul ..).symm.trans
      ((hj₂ j (h₂₃.trans h₃) g).trans (map_zero (N.map g).hom))
  -- there the relation is trivial, and so is its image in `M`
  let σ : A.obj j →+* R := (ρ.app j).hom
  let φ : N.obj j →ₛₗ[σ] M := ⟨(ν.app j).hom.toAddHom, hν j⟩
  convert (Flat.isTrivialRelation_of_sum_smul_eq_zero hzero).map φ using 2 with k k
  · exact ((app_map_const ρ g _).trans (ha k)).symm
  · exact ((app_map_const ν g _).trans (hv k)).symm

/-- Let `uₖ = ∑ₗ cₖₗ Yₗ`, let `β_b ∈ J` and let `∑ₗ d_bₗ Yₗ = 0` for all `b`. If
`∑ₖ cₖₗ αₖ + ∑_b d_bₗ β_b = 0` for all `l`, then `∑ₖ αₖ ⊗ uₖ = 0` in `J ⊗ X`. -/
theorem _root_.Ideal.sum_tmul_eq_zero_of_vanishing_certificate
    {A : Type*} [CommRing A] {X : Type*} [AddCommGroup X] [Module A X] (J : Ideal A)
    {n n' m : ℕ} (α : Fin n → ↥J) (u : Fin n → X) (β : Fin n' → ↥J) (Y : Fin m → X)
    (c : Fin n → Fin m → A) (d : Fin n' → Fin m → A)
    (h1 : ∀ k, u k = ∑ l, c k l • Y l)
    (h2 : ∀ b, ∑ l, d b l • Y l = 0)
    (h3 : ∀ l, ∑ k, c k l • (α k : A) + ∑ b, d b l • (β b : A) = 0) :
    ∑ k, (α k) ⊗ₜ[A] (u k) = (0 : ↥J ⊗[A] X) := by
  have h : TensorProduct.VanishesTrivially A (Sum.elim α β) (Sum.elim u 0) := by
    refine ⟨m, Sum.elim c d, Y, Sum.rec h1 fun b ↦ (h2 b).symm, fun l ↦ Subtype.ext ?_⟩
    simpa [Fintype.sum_sum_type] using h3 l
  simpa [Fintype.sum_sum_type] using TensorProduct.sum_tmul_eq_zero_of_vanishesTrivially A h

/-- If `∑ₖ pₖ ⊗ yₖ = 0` in `E ⊗ N`, then the relation becomes trivial after adding finitely many
terms `g_b ⊗ 0`. -/
private theorem exists_vanishesTrivially_sumElim {R E N : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] [AddCommGroup N] [Module R N] {n : ℕ} (p : Fin n → E) (y : Fin n → N)
    (h : ∑ k, p k ⊗ₜ[R] y k = 0) :
    ∃ (n' : ℕ) (g : Fin n' → E),
      TensorProduct.VanishesTrivially R (Sum.elim p g) (Sum.elim y 0) := by
  let P := Submodule.span R (Set.range p)
  have hp (k) : p k ∈ P := Submodule.subset_span ⟨k, rfl⟩
  -- the relation holds in `Q ⊗ N` for some finitely generated `Q`
  obtain ⟨Q, hPQ, hQ, hQ₀⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero
    (t := ∑ k, (⟨p k, hp k⟩ : P) ⊗ₜ[R] y k) (Submodule.fg_span (Set.finite_range p))
    (by simpa using h)
  rw [map_sum] at hQ₀
  obtain ⟨n', g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hQ
  have hgQ (b) : g b ∈ Q := hg ▸ Submodule.subset_span ⟨b, rfl⟩
  let m : Fin n ⊕ Fin n' → Q := Sum.elim (fun k ↦ ⟨p k, hPQ (hp k)⟩) fun b ↦ ⟨g b, hgQ b⟩
  have hm : Submodule.span R (Set.range m) = ⊤ := by
    apply Submodule.map_injective_of_injective Q.injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp,
      show Q.subtype ∘ m = Sum.elim p g from funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl),
      Set.Sum.elim_range, Submodule.span_union, hg, sup_eq_right]
    exact hPQ
  obtain ⟨k, a, Y, h₁, h₂⟩ := TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero R
    (n := Sum.elim y 0) hm (by simpa [m, Fintype.sum_sum_type] using! hQ₀)
  exact ⟨n', g, k, a, Y, h₁, fun j ↦ by
    simpa [m, Fintype.sum_sum_type] using congrArg Q.subtype (h₂ j)⟩

/-- If `∑ₖ pₖ ⊗ yₖ = 0` in `I ⊗_R N`, then there are finitely many `g_b ∈ I` and `Yₗ ∈ N` and
coefficients `c`, `d` that satisfy the equations of
`Ideal.sum_tmul_eq_zero_of_vanishing_certificate`. -/
theorem _root_.Ideal.exists_tmul_vanishing_certificate
    {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N] (I : Ideal R)
    {n : ℕ} (p : Fin n → R) (hp : ∀ k, p k ∈ I) (y : Fin n → N)
    (h : ∑ k, (⟨p k, hp k⟩ : ↥I) ⊗ₜ[R] y k = (0 : ↥I ⊗[R] N)) :
    ∃ (n' m : ℕ) (g : Fin n' → R) (_ : ∀ b, g b ∈ I) (Y : Fin m → N)
      (c : Fin n → Fin m → R) (d : Fin n' → Fin m → R),
      (∀ k, y k = ∑ l, c k l • Y l) ∧
      (∀ b, ∑ l, d b l • Y l = 0) ∧
      (∀ l, ∑ k, c k l • p k + ∑ b, d b l • g b = 0) := by
  obtain ⟨n', g, m, a, Y, h₁, h₂⟩ := exists_vanishesTrivially_sumElim _ y h
  exact ⟨n', m, fun b ↦ g b, fun b ↦ (g b).2, Y, fun k ↦ a (.inl k), fun b ↦ a (.inr b),
    fun k ↦ h₁ (.inl k), fun b ↦ (h₁ (.inr b)).symm, fun l ↦ by
      simpa [Fintype.sum_sum_type] using congrArg Subtype.val (h₂ l)⟩

/-- If the equations of `Ideal.sum_tmul_eq_zero_of_vanishing_certificate` for `∑ₖ aₖ ⊗ wₖ` hold in
the colimit, then `∑ₖ aₖ ⊗ wₖ` vanishes at a later stage. -/
private theorem exists_hom_tmul_eq_zero_of_app_eq
    {R M : Type u} [CommRing R] [AddCommGroup M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m)
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν)) (I : Ideal R) {i j₁ : Λ} (h₀ : i ⟶ j₁)
    {n n' m : ℕ} (a : Fin n → A.obj i) (w : Fin n → N.obj i) (G : Fin n' → A.obj j₁)
    (Y : Fin m → N.obj j₁) (C : Fin n → Fin m → A.obj j₁) (D : Fin n' → Fin m → A.obj j₁)
    (ha : ∀ k, (ρ.app i (a k) : R) ∈ I) (hG : ∀ b, (ρ.app j₁ (G b) : R) ∈ I)
    (e₁ : ∀ k, ν.app j₁ (N.map h₀ (w k)) = ν.app j₁ (∑ l, C k l • Y l))
    (e₂ : ∀ b, ν.app j₁ (∑ l, D b l • Y l) = ν.app j₁ 0)
    (e₃ : ∀ l, ρ.app j₁ (∑ k, C k l * A.map h₀ (a k) + ∑ b, D b l * G b) = ρ.app j₁ 0) :
    ∃ (j : Λ) (h : i ⟶ j) (hmem : ∀ k, A.map h (a k) ∈ I.comap (ρ.app j).hom),
      ∑ k, (⟨A.map h (a k), hmem k⟩ : ↥(I.comap (ρ.app j).hom)) ⊗ₜ[↑(A.obj j)] (N.map h (w k))
        = (0 : ↥(I.comap (ρ.app j).hom) ⊗[↑(A.obj j)] ↑(N.obj j)) := by
  obtain ⟨j, hj, e₁, e₂, e₃⟩ := ((eventually_ge_atTop j₁).and
    ((eventually_all.2 fun k ↦ eventually_map_eq hM (e₁ k)).and
    ((eventually_all.2 fun b ↦ eventually_map_eq hM (e₂ b)).and
      (eventually_all.2 fun l ↦ eventually_map_eq hR (e₃ l))))).exists
  let f := homOfLE hj
  have hmem {i : Λ} (g : i ⟶ j) {x : A.obj i} (hx : ρ.app i x ∈ I) :
      A.map g x ∈ I.comap (ρ.app j).hom :=
    Ideal.mem_comap.mpr ((app_map_const ρ g x).symm ▸ hx)
  refine ⟨j, h₀ ≫ f, fun k ↦ hmem _ (ha k),
    Ideal.sum_tmul_eq_zero_of_vanishing_certificate _ _ _ (fun b ↦ ⟨A.map f (G b), hmem f (hG b)⟩)
      (fun l ↦ N.map f (Y l)) (fun k l ↦ A.map f (C k l)) (fun b l ↦ A.map f (D b l))
      (fun k ↦ ?_) (fun b ↦ ?_) fun l ↦ ?_⟩
  · exact (map_map_apply N h₀ f _ _).symm.trans ((e₁ k f).trans (map_sum_smul mod hsmul ..))
  · exact (map_sum_smul mod hsmul ..).symm.trans ((e₂ b f).trans (map_zero (N.map f).hom))
  · refine Eq.trans ?_ ((e₃ l f).trans (map_zero (A.map f).hom))
    refine ((map_add (A.map f).hom _ _).trans (congrArg₂ (· + ·)
      ((map_sum (A.map f).hom _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_))
      ((map_sum (A.map f).hom _ _).trans (Finset.sum_congr rfl fun b _ ↦ ?_)))).symm
    · exact (map_mul (A.map f).hom _ _).trans (congrArg (_ * ·) (map_map_apply A h₀ f _ _))
    · exact map_mul (A.map f).hom _ _

/-- Let `I` be an ideal of the colimit `R` with preimages `I_j` in `A j`. If the image of
`∑ₖ aₖ ⊗ wₖ`, with `aₖ ∈ A i` and `wₖ ∈ N i`, vanishes in `I ⊗_R M`, then `∑ₖ aₖ ⊗ wₖ = 0` in
`I_j ⊗_{A j} N j` for some `j ≥ i`. -/
theorem _root_.Ideal.exists_hom_tmul_eq_zero_of_isColimit
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m)
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hν : ∀ (i : Λ) (a : A.obj i) (m : N.obj i),
      (ν.app i (a • m) : M) = HSMul.hSMul (α := R) (β := M) (ρ.app i a) (ν.app i m))
    (I : Ideal R) {i : Λ} {n : ℕ} (a : Fin n → A.obj i) (w : Fin n → N.obj i)
    (p : Fin n → ↥I) (hp : ∀ k, ((p k : R)) = ρ.app i (a k))
    (u : Fin n → M) (hu : ∀ k, u k = ν.app i (w k))
    (hzero : ∑ k, (p k) ⊗ₜ[R] (u k) = (0 : ↥I ⊗[R] M)) :
    ∃ (j : Λ) (h : i ⟶ j) (hmem : ∀ k, A.map h (a k) ∈ I.comap (ρ.app j).hom),
      ∑ k, (⟨A.map h (a k), hmem k⟩ : ↥(I.comap (ρ.app j).hom)) ⊗ₜ[↑(A.obj j)] (N.map h (w k))
        = (0 : ↥(I.comap (ρ.app j).hom) ⊗[↑(A.obj j)] ↑(N.obj j)) := by
  -- the equations that express the vanishing over `R` lift to a stage `j₁`
  obtain ⟨n', m, g, hgI, Y, c, d, h₁, h₂, h₃⟩ :=
    I.exists_tmul_vanishing_certificate (fun k ↦ (p k : R)) (fun k ↦ (p k).2) u hzero
  obtain ⟨j₁, hi, hG, hY, hC, hD⟩ := ((eventually_ge_atTop i).and
    ((eventually_all.2 fun b ↦ eventually_exists_app_eq hR (g b)).and
    ((eventually_all.2 fun l ↦ eventually_exists_app_eq hM (Y l)).and
    ((eventually_all.2 fun k ↦ eventually_all.2 fun l ↦ eventually_exists_app_eq hR (c k l)).and
    (eventually_all.2 fun b ↦ eventually_all.2 fun l ↦
      eventually_exists_app_eq hR (d b l)))))).exists
  choose G hG using hG
  choose Y' hY using hY
  choose C hC using hC
  choose D hD using hD
  let h₀ := homOfLE hi
  have e₁ (k) : ν.app j₁ (N.map h₀ (w k)) = ν.app j₁ (∑ l, C k l • Y' l) := by
    refine (app_map_const ν h₀ _).trans ((hu k).symm.trans ((h₁ k).trans
      (Eq.symm (by simpa only [hC, hY] using app_sum_smul mod hν j₁ (C k) Y'))))
  have e₂ (b) : ν.app j₁ (∑ l, D b l • Y' l) = ν.app j₁ 0 :=
    (app_sum_smul mod hν ..).trans (Eq.trans (by simpa only [hD, hY] using h₂ b)
      (map_zero (ν.app j₁).hom).symm)
  have e₃ (l) : ρ.app j₁ (∑ k, C k l * A.map h₀ (a k) + ∑ b, D b l * G b) = ρ.app j₁ 0 := by
    refine Eq.trans ?_ ((h₃ l).trans (map_zero (ρ.app j₁).hom).symm)
    refine (map_add (ρ.app j₁).hom _ _).trans (congrArg₂ (· + ·)
      ((map_sum (ρ.app j₁).hom _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_))
      ((map_sum (ρ.app j₁).hom _ _).trans (Finset.sum_congr rfl fun b _ ↦
        (map_mul (ρ.app j₁).hom _ _).trans (congrArg₂ (· * ·) (hD b l) (hG b)))))
    exact (map_mul (ρ.app j₁).hom _ _).trans
      (congrArg₂ (· * ·) (hC k l) ((app_map_const ρ h₀ _).trans (hp k).symm))
  exact exists_hom_tmul_eq_zero_of_app_eq mod hsmul hR hM I h₀ a w G Y' C D
    (fun k ↦ hp k ▸ (p k).2) (fun b ↦ (hG b).symm ▸ hgI b) e₁ e₂ e₃

/-- This is the analogue for `Ideal.exists_hom_tmul_eq_zero_of_isColimit` of
`Module.IsTrivialRelation.mapOfSystem'`: it is what lets the finitely many stages produced for
finitely many syzygies be replaced by a single stage dominating them all. -/
theorem _root_.Ideal.tmul_eq_zero_of_mapOfSystem
    {R : Type u} [CommRing R] {Λ : Type u} [Preorder Λ]
    {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (a : A.obj i) (m : N.obj i),
      N.map h (a • m) = A.map h a • N.map h m)
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    (I : Ideal R) {i j j' : Λ} (h : i ⟶ j) (g : j ⟶ j') (h' : i ⟶ j') {n : ℕ}
    (a : Fin n → A.obj i) (w : Fin n → N.obj i)
    (hmem : ∀ k, A.map h (a k) ∈ I.comap (ρ.app j).hom)
    (hmem' : ∀ k, A.map h' (a k) ∈ I.comap (ρ.app j').hom)
    (hz : ∑ k, (⟨A.map h (a k), hmem k⟩ : ↥(I.comap (ρ.app j).hom)) ⊗ₜ[↑(A.obj j)]
      (N.map h (w k)) = (0 : ↥(I.comap (ρ.app j).hom) ⊗[↑(A.obj j)] ↑(N.obj j))) :
    ∑ k, (⟨A.map h' (a k), hmem' k⟩ : ↥(I.comap (ρ.app j').hom)) ⊗ₜ[↑(A.obj j')]
      (N.map h' (w k)) = (0 : ↥(I.comap (ρ.app j').hom) ⊗[↑(A.obj j')] ↑(N.obj j')) := by
  have hg : ∀ x ∈ I.comap (ρ.app j).hom, (A.map g).hom.toSemilinearMap x ∈ I.comap (ρ.app j').hom :=
    fun x hx ↦ Ideal.mem_comap.mpr ((app_map_const ρ g x).symm ▸ hx)
  have h₀ := congrArg (TensorProduct.map ((A.map g).hom.toSemilinearMap.restrict hg)
    (transition mod hsmul g)) hz
  rw [map_sum, map_zero] at h₀
  rw [← h₀]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· ⊗ₜ[A.obj j'] ·)
    (Subtype.ext (map_map_apply A h g h' (a k)).symm) (map_map_apply N h g h' (w k)).symm

end Module
