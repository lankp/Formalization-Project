/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.LocalizationDimensionInduction
public import TriangulatedCategories.Generation.TensorNilpotence

/-!
# Nilpotence of a morphism to the unit

Let `T` be a triangulated category with a triangulated tensor product and a t-structure, let `Q` be
an exact functor from the modules over a Noetherian ring `R` to the heart of `T` with `Q(R) ≅ 𝟙`,
and let `h : M ⟶ 𝟙` be a morphism.  For an ideal `J` and a natural number `n`, the elements of `R`
that kill the morphism `M^{⊗ n} ⟶ 𝟙 ≅ Q(R) ⟶ Q(R ⧸ J)` form an ideal, the annihilator of `h^{⊗ n}`
modulo `J`.  If `h` vanishes at the residue field of every prime `p ⊇ I`, then some tensor power of
`h` vanishes modulo `I`.  For `T` the derived category of `R` this is the nilpotence theorem of
Hopkins and Neeman, for a morphism `M ⟶ R`; if `M` is perfect, such a morphism is the same as a
morphism from `R` to the dual of `M`.

## Main definitions

* `CategoryTheory.MonoidalCategory.unitPowMap`: the tensor power `M^{⊗ n} ⟶ 𝟙` of `h : M ⟶ 𝟙`.
* `CategoryTheory.powAnnihilator`: the annihilator of `h^{⊗ n}` modulo an ideal.

## Main results

* `CategoryTheory.powAnnihilator_mul_le`: the annihilators of `h^{⊗ a}` modulo `I` and of `h^{⊗ b}`
  modulo `J` multiply into the annihilator of `h^{⊗ (a + b)}` modulo `I J`.
* `CategoryTheory.powAnnihilator_sup_span_le`: the passage from `R ⧸ (J + (r))` to `R ⧸ J`, for an
  element `r` that is regular in `R ⧸ J` and kills a tensor power of `h`.
* `CategoryTheory.exists_unitPowMap_comp_map_mkQ_eq_zero`: the nilpotence theorem.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Theorem 1.1.
-/

@[expose] public section

universe u

namespace CategoryTheory

open Limits Pretriangulated MonoidalCategory Triangulated

namespace MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : C} (h : M ⟶ 𝟙_ C)

/-- The tensor power `h^{⊗ n} : M^{⊗ n} ⟶ 𝟙` of a morphism to the unit. -/
def unitPowMap (n : ℕ) : tensorPow M n ⟶ 𝟙_ C :=
  tensorPowMap h n ≫ (tensorPowUnitIso n).hom

/-- The morphism `unitPowMap h n` is $h^{\otimes n}$ followed by $\mathbf{1}^{\otimes n} \cong
\mathbf{1}$. -/
theorem unitPowMap_eq (n : ℕ) : unitPowMap h n = tensorPowMap h n ≫ (tensorPowUnitIso n).hom :=
  rfl

/-- The tensor power $h^{\otimes 0}$ of a morphism `h : M ⟶ 𝟙` is the identity of the unit. -/
@[simp]
theorem unitPowMap_zero : unitPowMap h 0 = 𝟙 _ := by
  rw [unitPowMap, tensorPowMap_zero, tensorPowUnitIso_zero]
  exact Category.comp_id _

/-- The tensor power $h^{\otimes (n+1)}$ of a morphism `h : M ⟶ 𝟙` is $M^{\otimes n} \otimes h$
followed by $h^{\otimes n}$. -/
theorem unitPowMap_succ (n : ℕ) :
    unitPowMap h (n + 1) = tensorPow M n ◁ h ≫ (ρ_ _).hom ≫ unitPowMap h n := by
  have : unitPowMap h (n + 1) = (tensorPowMap h n ⊗ₘ h) ≫ (ρ_ _).hom ≫ (tensorPowUnitIso n).hom :=
    rfl
  rw [this, tensorHom_def', Category.assoc, rightUnitor_naturality_assoc, unitPowMap]

omit h in
private theorem whiskerLeft_comp_unit_tensorHom {P A B : C} (h : M ⟶ 𝟙_ C) (ψ : P ⟶ A ⊗ B)
    (f : A ⟶ 𝟙_ C) (g : B ⟶ 𝟙_ C) :
    P ◁ h ≫ (ρ_ _).hom ≫ ψ ≫ (f ⊗ₘ g) ≫ (λ_ _).hom =
      (ψ ▷ M ≫ (α_ _ _ _).hom) ≫ (f ⊗ₘ (B ◁ h ≫ (ρ_ _).hom ≫ g)) ≫ (λ_ _).hom := by
  rw [← rightUnitor_naturality_assoc, whisker_exchange_assoc]
  simp [tensorHom_def']

/-- The first tensor power of `h` is `h`, up to the unit isomorphism. -/
theorem exists_unitPowMap_one : ∃ φ : tensorPow M 1 ⟶ M, unitPowMap h 1 = φ ≫ h := by
  have h₀ : 𝟙_ C ◁ h ≫ (ρ_ (𝟙_ C)).hom ≫ 𝟙 _ = (λ_ M).hom ≫ h := by
    rw [Category.comp_id, ← unitors_equal, leftUnitor_naturality]
  exact ⟨(λ_ M).hom, (unitPowMap_succ h 0).trans ((congrArg (fun f ↦ 𝟙_ C ◁ h ≫ (ρ_ _).hom ≫ f)
    (unitPowMap_zero h)).trans h₀)⟩

/-- The tensor power `h^{⊗ (n + 1)}` factors through `h^{⊗ n}`. -/
theorem exists_unitPowMap_succ (n : ℕ) :
    ∃ φ : tensorPow M (n + 1) ⟶ tensorPow M n, unitPowMap h (n + 1) = φ ≫ unitPowMap h n :=
  ⟨tensorPow M n ◁ h ≫ (ρ_ _).hom, (unitPowMap_succ h n).trans (Category.assoc _ _ _).symm⟩

/-- The morphism `h^{⊗ (a + b)}` is `h^{⊗ a} ⊗ h^{⊗ b}` up to the associativity isomorphism. -/
theorem exists_unitPowMap_add (a b : ℕ) :
    ∃ ψ : tensorPow M (a + b) ⟶ tensorPow M a ⊗ tensorPow M b,
      unitPowMap h (a + b) = ψ ≫ (unitPowMap h a ⊗ₘ unitPowMap h b) ≫ (λ_ _).hom := by
  induction b with
  | zero =>
    refine ⟨(ρ_ _).inv, ?_⟩
    simp [tensorHom_def, unitors_equal]
  | succ b ih =>
    obtain ⟨ψ, hψ⟩ := ih
    refine ⟨ψ ▷ M ≫ (α_ _ _ _).hom, ?_⟩
    rw [unitPowMap_succ h b]
    refine (unitPowMap_succ h (a + b)).trans ?_
    rw [hψ]
    exact whiskerLeft_comp_unit_tensorHom h ψ _ _

end MonoidalCategory

section Modules

variable {R : Type u} [CommRing R]

/-- The exact sequence `0 → J → R → R ⧸ J → 0`. -/
theorem shortExact_ideal (J : Ideal R) :
    (ModuleCat.shortComplexOfCompEqZero J.subtype J.mkQ
      (LinearMap.exact_subtype_mkQ J).linearMap_comp_eq_zero).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ J) Subtype.val_injective
    J.mkQ_surjective

/-- Multiplication by an element that is regular in `R ⧸ J` is injective on `R ⧸ J`. -/
theorem injective_smul_of_mem_nonZeroDivisors {J : Ideal R} {r : R}
    (hr : Ideal.Quotient.mk J r ∈ nonZeroDivisors (R ⧸ J)) :
    Function.Injective (r • (LinearMap.id : (R ⧸ J) →ₗ[R] R ⧸ J)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun x hx ↦ (mem_nonZeroDivisors_iff.1 hr).1 x hx

/-- The sequence `R ⧸ J → R ⧸ J → R ⧸ (J + (r))`, whose first map is multiplication by `r`, is
exact. -/
theorem exact_smul_factor_sup_span (J : Ideal R) (r : R) :
    Function.Exact (r • (LinearMap.id : (R ⧸ J) →ₗ[R] R ⧸ J))
      (Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {r})) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    change (Submodule.Quotient.mk (r • c) : R ⧸ J) = _
    rw [eq_comm, Submodule.Quotient.eq]
    simpa [mul_comm] using hy
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← hy]
    change (Submodule.Quotient.mk (r • y) : R ⧸ (J ⊔ Ideal.span {r})) = 0
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self r))

end Modules

section Heart

variable {R : Type u} [CommRing R] {T : Type*} [Category* T] [MonoidalCategory T]
  {Q : ModuleCat.{u} R ⥤ T}

section Action

variable (e : Q.obj (ModuleCat.of R R) ≅ 𝟙_ T)

/-- The action `Q(R) ⊗ Q(N) ⟶ Q(N)` given by an isomorphism of `Q(R)` with the unit. -/
def unitAction (N : ModuleCat.{u} R) : Q.obj (ModuleCat.of R R) ⊗ Q.obj N ⟶ Q.obj N :=
  e.hom ▷ _ ≫ (λ_ _).hom

/-- The action $Q(R) \otimes Q(N) \to Q(N)$ is natural in the module `N`. -/
@[reassoc]
theorem unitAction_naturality {N N' : ModuleCat.{u} R} (f : N ⟶ N') :
    _ ◁ Q.map f ≫ unitAction e N' = unitAction e N ≫ Q.map f := by
  simp [unitAction, whisker_exchange_assoc]

/-- The action on `Q(R)` is linear in the first variable. -/
@[reassoc]
theorem map_whiskerRight_unitAction {N : ModuleCat.{u} R} (f : N ⟶ ModuleCat.of R R) :
    Q.map f ▷ _ ≫ unitAction e (ModuleCat.of R R) = _ ◁ e.hom ≫ (ρ_ _).hom ≫ Q.map f := by
  rw [← cancel_mono e.hom]
  simp only [unitAction, Category.assoc, ← leftUnitor_naturality]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality,
    rightUnitor_naturality_assoc]

/-- The action of `Q(R)` on itself is linear in the first variable. -/
@[reassoc]
theorem map_whiskerRight_unitAction_self (f : ModuleCat.of R R ⟶ ModuleCat.of R R) :
    Q.map f ▷ _ ≫ unitAction e (ModuleCat.of R R) = unitAction e _ ≫ Q.map f := by
  have h := map_whiskerRight_unitAction e (𝟙 (ModuleCat.of R R))
  rw [Q.map_id, id_whiskerRight, Category.id_comp, Category.comp_id] at h
  rw [map_whiskerRight_unitAction, h, Category.assoc]

end Action

section Annihilators

variable [Preadditive T] (e : Q.obj (ModuleCat.of R R) ≅ 𝟙_ T) {M : T} (h : M ⟶ 𝟙_ T)

/-- The annihilator of the tensor power `h^{⊗ n}` modulo the ideal `J`: the elements `r` of `R`
that kill the morphism `M^{⊗ n} ⟶ 𝟙 ≅ Q(R) ⟶ Q(R ⧸ J)`. -/
def powAnnihilator [Q.Additive] (n : ℕ) (J : Ideal R) : Ideal R where
  carrier := {r | (unitPowMap h n ≫ e.inv) ≫ Q.map (r • ModuleCat.ofHom J.mkQ) = 0}
  add_mem' {r s} hr hs := by
    simp only [Set.mem_ofPred_eq] at hr hs ⊢
    rw [add_smul, Q.map_add, Preadditive.comp_add, hr, hs, add_zero]
  zero_mem' := by simp
  smul_mem' s r hr := by
    simp only [Set.mem_ofPred_eq] at hr ⊢
    have : (s • r) • ModuleCat.ofHom J.mkQ =
        (r • ModuleCat.ofHom J.mkQ) ≫ (s • 𝟙 (ModuleCat.of R (R ⧸ J))) := by
      rw [Linear.comp_smul, Category.comp_id, smul_assoc]
    rw [this, Q.map_comp, ← Category.assoc, hr, zero_comp]

variable [Q.Additive]

/-- An element `r` lies in the annihilator if and only if `r` times the morphism vanishes. -/
theorem mem_powAnnihilator {n : ℕ} {J : Ideal R} {r : R} : r ∈ powAnnihilator e h n J ↔
    (unitPowMap h n ≫ e.inv) ≫ Q.map (r • ModuleCat.ofHom J.mkQ) = 0 :=
  Iff.rfl

/-- An element `r` of `R` lies in the annihilator of $h^{\otimes n}$ modulo `J` if and only if the
composite $M^{\otimes n} \to 𝟙 \cong Q(R) \to Q(R) \to Q(R/J)$ is zero, where the map
$Q(R) \to Q(R)$ is induced by the multiplication by `r`. -/
theorem mem_powAnnihilator_iff {n : ℕ} {J : Ideal R} {r : R} : r ∈ powAnnihilator e h n J ↔
    (unitPowMap h n ≫ e.inv) ≫ Q.map (r • 𝟙 _) ≫ Q.map (ModuleCat.ofHom J.mkQ) = 0 := by
  rw [← Q.map_comp, Linear.smul_comp, Category.id_comp, mem_powAnnihilator]

/-- The ideal `J` is contained in the annihilator of $h^{\otimes n}$ modulo `J`. -/
theorem le_powAnnihilator (n : ℕ) (J : Ideal R) : J ≤ powAnnihilator e h n J := fun r hr ↦ by
  have : r • ModuleCat.ofHom J.mkQ = 0 := by
    ext
    have : r • (Submodule.Quotient.mk 1 : R ⧸ J) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      simpa using hr
    exact this
  rw [mem_powAnnihilator, this, Q.map_zero, comp_zero]

/-- The annihilator of $h^{\otimes n}$ modulo `J` is contained in that of $h^{\otimes (n+1)}$. -/
theorem powAnnihilator_le_succ (n : ℕ) (J : Ideal R) :
    powAnnihilator e h n J ≤ powAnnihilator e h (n + 1) J := fun r hr ↦ by
  rw [mem_powAnnihilator] at hr ⊢
  obtain ⟨φ, hφ⟩ := exists_unitPowMap_succ h n
  rw [hφ, Category.assoc, Category.assoc, ← Category.assoc _ e.inv, hr, comp_zero]

/-- If `s I ⊆ J`, then `s` multiplies the annihilator modulo `I` into the annihilator modulo `J`. -/
theorem mul_mem_powAnnihilator (n : ℕ) (I J : Ideal R) (s : R) (hs : ∀ y ∈ I, s * y ∈ J) (r : R)
    (hr : r ∈ powAnnihilator e h n I) : s * r ∈ powAnnihilator e h n J := by
  rw [mem_powAnnihilator] at hr ⊢
  have : (s * r) • ModuleCat.ofHom J.mkQ = (r • ModuleCat.ofHom I.mkQ) ≫
      ModuleCat.ofHom (Submodule.mapQ I J (s • LinearMap.id) fun y hy ↦ by
        simpa using hs y hy) := by
    rw [Linear.smul_comp, ← ModuleCat.ofHom_comp, Submodule.mapQ_mkQ, LinearMap.comp_smul,
      LinearMap.comp_id, show ModuleCat.ofHom (s • J.mkQ) = s • ModuleCat.ofHom J.mkQ from rfl,
      smul_smul, mul_comm]
  rw [this, Q.map_comp, ← Category.assoc, hr, zero_comp]

omit [Preadditive T] [Q.Additive] in
/-- The factorization of the tensor power `h^{⊗ (a + b)}`, with values in `Q(R)`, through the action
of `Q(R)` on itself. -/
theorem exists_unitPowMap_add_comp_inv (a b : ℕ) :
    ∃ ψ : tensorPow M (a + b) ⟶ tensorPow M a ⊗ tensorPow M b,
      unitPowMap h (a + b) ≫ e.inv =
        ψ ≫ ((unitPowMap h a ≫ e.inv) ⊗ₘ (unitPowMap h b ≫ e.inv)) ≫ unitAction e _ := by
  obtain ⟨ψ, hψ⟩ := exists_unitPowMap_add h a b
  refine ⟨ψ, ?_⟩
  rw [hψ]
  rw [unitAction, ← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp [tensorHom_def]

end Annihilators

section Triangulated

variable [Preadditive T] [MonoidalPreadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  [∀ Z : T, (tensorLeft Z).CommShift ℤ] [∀ Z : T, (tensorLeft Z).IsTriangulated]
  [∀ Z : T, (tensorRight Z).CommShift ℤ] [∀ Z : T, (tensorRight Z).IsTriangulated]
  (t : TStructure T) [Q.Additive] (e : Q.obj (ModuleCat.of R R) ≅ 𝟙_ T)

variable (htens : ∀ X Y : T, t.le 0 X → t.le 0 Y → t.le 0 (X ⊗ Y))
  (hQle : ∀ N, t.le 0 (Q.obj N)) (hQge : ∀ N, t.ge 0 (Q.obj N))
  (hQ : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
    ∃ δ, Triangle.mk (Q.map S.f) (Q.map S.g) δ ∈ distTriang T)

section

include htens hQle hQ

omit [MonoidalPreadditive T] [∀ Z : T, (tensorLeft Z).CommShift ℤ]
  [∀ Z : T, (tensorLeft Z).IsTriangulated] [Q.Additive] in
/-- A surjection of modules stays an epimorphism, for morphisms to `T^{≥ 0}`, after the tensor
product with an object of `T^{≤ 0}`. -/
theorem eq_zero_of_map_whiskerRight_comp {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {Z W : T} (hZ : t.le 0 Z) (hW : t.ge 0 W) (g : Q.obj S.X₃ ⊗ Z ⟶ W)
    (hg : Q.map S.g ▷ Z ≫ g = 0) : g = 0 := by
  obtain ⟨δ, hδ⟩ := hQ S hS
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ ((tensorRight Z).map_distinguished _ hδ) g hg
  have : t.le (-1) ((Q.obj S.X₁ ⊗ Z)⟦(1 : ℤ)⟧) :=
    t.le_shift 0 1 (-1) (by lia) _ (htens _ _ (hQle _) hZ)
  have hk0 : k = 0 := t.zero_of_isLE_of_isGE k (-1) 0 (by lia) ⟨this⟩ ⟨hW⟩
  rw [hk, hk0, comp_zero]

omit [MonoidalPreadditive T] [∀ Z : T, (tensorRight Z).CommShift ℤ]
  [∀ Z : T, (tensorRight Z).IsTriangulated] [Q.Additive] in
/-- The same as `eq_zero_of_map_whiskerRight_comp`, with the tensor factors exchanged. -/
theorem eq_zero_of_map_whiskerLeft_comp {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {Z W : T} (hZ : t.le 0 Z) (hW : t.ge 0 W) (g : Z ⊗ Q.obj S.X₃ ⟶ W)
    (hg : Z ◁ Q.map S.g ≫ g = 0) : g = 0 := by
  obtain ⟨δ, hδ⟩ := hQ S hS
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ ((tensorLeft Z).map_distinguished _ hδ) g hg
  have : t.le (-1) ((Z ⊗ Q.obj S.X₁)⟦(1 : ℤ)⟧) :=
    t.le_shift 0 1 (-1) (by lia) _ (htens _ _ hZ (hQle _))
  have hk0 : k = 0 := t.zero_of_isLE_of_isGE k (-1) 0 (by lia) ⟨this⟩ ⟨hW⟩
  rw [hk, hk0, comp_zero]

omit [∀ Z : T, (tensorLeft Z).CommShift ℤ] [∀ Z : T, (tensorLeft Z).IsTriangulated] in
/-- Let `I` be a finitely generated ideal.  A morphism from `Q(I) ⊗ Z`, with `Z` in `T^{≤ 0}`, to an
object of `T^{≥ 0}` vanishes if it vanishes on every generator `R ⟶ I`. -/
theorem eq_zero_of_forall_whiskerRight_comp {I : Ideal R} (hI : I.FG) {Z W : T} (hZ : t.le 0 Z)
    (hW : t.ge 0 W) (g : Q.obj (ModuleCat.of R I) ⊗ Z ⟶ W)
    (hg : ∀ f : ModuleCat.of R R ⟶ ModuleCat.of R I, Q.map f ▷ Z ≫ g = 0) : g = 0 := by
  have : Module.Finite R I := Module.Finite.iff_fg.2 hI
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R I
  let q : ModuleCat.of R (Fin n → R) ⟶ ModuleCat.of R I := ModuleCat.ofHom p
  suffices Q.map q ▷ Z ≫ g = 0 from
    eq_zero_of_map_whiskerRight_comp t htens hQle hQ (LinearMap.shortExact_shortComplexKer hp)
      hZ hW g this
  have hid : q = ∑ i, ModuleCat.ofHom (LinearMap.proj i) ≫
      ModuleCat.ofHom (LinearMap.single R (fun _ : Fin n ↦ R) i) ≫ q := by
    ext x
    simp [q, ← map_sum, Finset.univ_sum_single]
  rw [hid, Q.map_sum, sum_whiskerRight, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Q.map_comp, comp_whiskerRight, Category.assoc, hg, comp_zero]

omit [MonoidalPreadditive T] [Q.Additive] [∀ Z : T, (tensorLeft Z).IsTriangulated]
  [∀ Z : T, (tensorRight Z).IsTriangulated] [∀ Z : T, (tensorLeft Z).CommShift ℤ]
  [∀ Z : T, (tensorRight Z).CommShift ℤ] [MonoidalCategory T] in
omit htens hQle in
/-- A morphism to `Q(R)` that vanishes in `Q(R ⧸ J)` lifts to `Q(J)`. -/
theorem exists_eq_comp_map_subtype {J : Ideal R} {Y : T} (g : Y ⟶ Q.obj (ModuleCat.of R R))
    (hg : g ≫ Q.map (ModuleCat.ofHom J.mkQ) = 0) :
    ∃ u : Y ⟶ Q.obj (ModuleCat.of R J), g = u ≫ Q.map (ModuleCat.ofHom J.subtype) := by
  obtain ⟨δ, hδ⟩ := hQ _ (shortExact_ideal J)
  exact Triangle.coyoneda_exact₂ _ hδ g hg

omit [∀ Z : T, (tensorLeft Z).CommShift ℤ] [∀ Z : T, (tensorLeft Z).IsTriangulated] in
include hQge in
/-- The product `Q(I) ⊗ Q(J) ⟶ Q(R)` vanishes in `Q(R ⧸ I J)`: the image of `I ⊗ J ⟶ R` is
`I J`. -/
theorem map_subtype_tensorHom_unitAction_comp {I : Ideal R} (hI : I.FG) (J : Ideal R) :
    (Q.map (ModuleCat.ofHom I.subtype) ⊗ₘ Q.map (ModuleCat.ofHom J.subtype)) ≫ unitAction e _ ≫
      Q.map (ModuleCat.ofHom (I * J).mkQ) = 0 := by
  refine eq_zero_of_forall_whiskerRight_comp t htens hQle hQ hI (hQle _) (hQge _) _ fun f ↦ ?_
  have h₀ : ModuleCat.ofHom J.subtype ≫ (f ≫ ModuleCat.ofHom I.subtype) ≫
      ModuleCat.ofHom (I * J).mkQ = 0 := by
    ext y
    have hf : ((f ≫ ModuleCat.ofHom I.subtype).hom (y : R)) = y * (f.hom 1 : R) := by
      rw [← smul_eq_mul, ← Submodule.coe_smul, ← map_smul]
      exact congrArg (fun r ↦ ((f.hom r : I) : R)) (mul_one (y : R)).symm
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change (f ≫ ModuleCat.ofHom I.subtype).hom (y : R) ∈ I * J
    rw [hf, mul_comm (y : R)]
    exact Ideal.mul_mem_mul (f.hom 1).2 y.2
  rw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, ← Q.map_comp,
    ← whisker_exchange_assoc, map_whiskerRight_unitAction_self_assoc, unitAction_naturality_assoc,
    ← Q.map_comp, ← Q.map_comp, h₀, Q.map_zero, comp_zero]

include hQge in
omit [MonoidalPreadditive T] [∀ Z : T, (tensorRight Z).CommShift ℤ]
  [∀ Z : T, (tensorRight Z).IsTriangulated] in
/-- The ideal `J` acts as zero on `R ⧸ J`. -/
theorem map_subtype_whiskerRight_unitAction (J : Ideal R) :
    Q.map (ModuleCat.ofHom J.subtype) ▷ _ ≫ unitAction e (ModuleCat.of R (R ⧸ J)) = 0 := by
  refine eq_zero_of_map_whiskerLeft_comp t htens hQle hQ (shortExact_ideal J) (hQle _)
    (hQge _) _ ?_
  have h₀ : ModuleCat.ofHom J.subtype ≫ ModuleCat.ofHom J.mkQ = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).2 x.2
  change _ ◁ Q.map (ModuleCat.ofHom J.mkQ) ≫ _ = 0
  rw [whisker_exchange_assoc, unitAction_naturality, map_whiskerRight_unitAction_assoc,
    ← Q.map_comp, h₀, Q.map_zero, comp_zero, comp_zero]

include hQge in
omit [MonoidalPreadditive T] [Q.Additive] [∀ Z : T, (tensorRight Z).CommShift ℤ]
  [∀ Z : T, (tensorRight Z).IsTriangulated] in
/-- The action on `R ⧸ J` is linear in the first variable. -/
theorem map_smul_whiskerRight_unitAction (J : Ideal R) (r : R) :
    Q.map (r • 𝟙 _) ▷ _ ≫ unitAction e (ModuleCat.of R (R ⧸ J)) =
      unitAction e _ ≫ Q.map (r • 𝟙 _) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_map_whiskerLeft_comp t htens hQle hQ (shortExact_ideal J) (hQle _)
    (hQge _) _ ?_
  change _ ◁ Q.map (ModuleCat.ofHom J.mkQ) ≫ _ = 0
  rw [Preadditive.comp_sub, sub_eq_zero, whisker_exchange_assoc, unitAction_naturality,
    unitAction_naturality_assoc, map_whiskerRight_unitAction_self_assoc, ← Q.map_comp,
    ← Q.map_comp, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

section Rules

variable {M : T} (h : M ⟶ 𝟙_ T)

omit [∀ Z : T, (tensorLeft Z).CommShift ℤ] [∀ Z : T, (tensorLeft Z).IsTriangulated] in
include hQge in
/-- **The product rule**: the annihilators of `h^{⊗ a}` modulo `I` and of `h^{⊗ b}` modulo `J`
multiply into the annihilator of `h^{⊗ (a + b)}` modulo `I J`. -/
theorem powAnnihilator_mul_le (a b : ℕ) {I : Ideal R} (hI : I.FG) (J : Ideal R) :
    powAnnihilator e h a I * powAnnihilator e h b J ≤ powAnnihilator e h (a + b) (I * J) := by
  refine Ideal.mul_le.2 fun r hr s hs ↦ ?_
  rw [mem_powAnnihilator_iff, ← Category.assoc] at hr hs
  obtain ⟨u, hu⟩ := exists_eq_comp_map_subtype hQ _ hr
  obtain ⟨v, hv⟩ := exists_eq_comp_map_subtype hQ _ hs
  obtain ⟨ψ, hψ⟩ := exists_unitPowMap_add_comp_inv e h a b
  have hrs : (r * s) • 𝟙 (ModuleCat.of R R) = (r • 𝟙 _) ≫ (s • 𝟙 _) := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul]
  rw [mem_powAnnihilator_iff, hψ, hrs, Q.map_comp]
  simp only [Category.assoc]
  rw [← map_whiskerRight_unitAction_self_assoc, ← unitAction_naturality_assoc,
    ← tensorHom_def_assoc, tensorHom_comp_tensorHom_assoc, hu, hv, ← tensorHom_comp_tensorHom_assoc,
    map_subtype_tensorHom_unitAction_comp t e htens hQle hQge hQ hI J, comp_zero, comp_zero]

include hQge in
omit [MonoidalPreadditive T] [∀ Z : T, (tensorRight Z).CommShift ℤ]
  [∀ Z : T, (tensorRight Z).IsTriangulated] in
/-- If `r` kills `h^{⊗ a}` modulo `J`, then `r` kills `h^{⊗ a} ⊗ Q(R ⧸ J)`. -/
theorem whiskerRight_unitAction_comp_smul_eq_zero {a : ℕ} {J : Ideal R} {r : R}
    (hr : r ∈ powAnnihilator e h a J) :
    (unitPowMap h a ≫ e.inv) ▷ _ ≫ unitAction e (ModuleCat.of R (R ⧸ J)) ≫ Q.map (r • 𝟙 _) = 0 := by
  rw [mem_powAnnihilator_iff, ← Category.assoc] at hr
  obtain ⟨u, hu⟩ := exists_eq_comp_map_subtype hQ _ hr
  rw [← map_smul_whiskerRight_unitAction t e htens hQle hQge hQ, ← comp_whiskerRight_assoc, hu,
    comp_whiskerRight_assoc, map_subtype_whiskerRight_unitAction t e htens hQle hQge hQ, comp_zero]

include hQge in
omit [∀ Z : T, (tensorRight Z).CommShift ℤ] [∀ Z : T, (tensorRight Z).IsTriangulated] in
/-- **The rule for a regular element**: if `r` kills `h^{⊗ a}` modulo `J` and is regular in `R ⧸ J`,
then the annihilator of `h^{⊗ b}` modulo `J + (r)` kills `h^{⊗ (a + b)}` modulo `J`.  Indeed
`h^{⊗ a} ⊗ Q(R ⧸ J)` factors through `M^{⊗ a} ⊗ Q(R ⧸ (J + (r)))`. -/
theorem powAnnihilator_sup_span_le (a b : ℕ) (J : Ideal R) (r : R)
    (hr : r ∈ powAnnihilator e h a J)
    (hreg : Ideal.Quotient.mk J r ∈ nonZeroDivisors (R ⧸ J)) :
    powAnnihilator e h b (J ⊔ Ideal.span {r}) ≤ powAnnihilator e h (a + b) J := fun s hs ↦ by
  let p : (R ⧸ J) →ₗ[R] R ⧸ (J ⊔ Ideal.span {r}) := Submodule.factor le_sup_left
  have hS := ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero
    (r • LinearMap.id) p (exact_smul_factor_sup_span J r).linearMap_comp_eq_zero)
    (exact_smul_factor_sup_span J r) (injective_smul_of_mem_nonZeroDivisors hreg)
    (Submodule.factor_surjective le_sup_left)
  obtain ⟨δ, hδ⟩ := hQ _ hS
  have h₀ : tensorPow M a ◁ Q.map (r • 𝟙 (ModuleCat.of R (R ⧸ J))) ≫
      (unitPowMap h a ≫ e.inv) ▷ _ ≫ unitAction e (ModuleCat.of R (R ⧸ J)) = 0 := by
    rw [whisker_exchange_assoc, unitAction_naturality,
      whiskerRight_unitAction_comp_smul_eq_zero t e htens hQle hQge hQ h hr]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ ((tensorLeft (tensorPow M a)).map_distinguished _ hδ)
    ((unitPowMap h a ≫ e.inv) ▷ _ ≫ unitAction e (ModuleCat.of R (R ⧸ J))) h₀
  have hg' : (unitPowMap h a ≫ e.inv) ▷ _ ≫ unitAction e (ModuleCat.of R (R ⧸ J)) =
    tensorPow M a ◁ Q.map (ModuleCat.ofHom p) ≫ g := hg
  have hs' : (unitPowMap h b ≫ e.inv) ≫
      Q.map (s • ModuleCat.ofHom (J ⊔ Ideal.span {r}).mkQ) = 0 :=
    (mem_powAnnihilator e h).1 hs
  have hp : s • ModuleCat.ofHom (J ⊔ Ideal.span {r}).mkQ =
      (s • ModuleCat.ofHom J.mkQ) ≫ ModuleCat.ofHom p := by
    rw [Linear.smul_comp]; rfl
  obtain ⟨ψ, hψ⟩ := exists_unitPowMap_add_comp_inv e h a b
  rw [mem_powAnnihilator, hψ, Category.assoc, Category.assoc, ← unitAction_naturality,
    tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hg',
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← Q.map_comp, ← hp, hs',
    MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

include hQge in
/-- **Nilpotence of a morphism to the unit**: the case `Y = 𝒪`, over the closed subset `V(I)`, of
[Nee92, Theorem 1.1].  Let `R` be a Noetherian ring and `T` a
triangulated category with a triangulated tensor product and a t-structure whose aisle `T^{≤ 0}` is
closed under tensor products.  Let `Q` be an exact functor from the `R`-modules to the heart, with
`Q(R)` isomorphic to the unit, and let `h : M ⟶ 𝟙` be a morphism.  Suppose that for every prime
`p ⊇ I` some `s ∉ p` kills the morphism `M ⟶ Q(R ⧸ p)`, that is, that the morphism vanishes at the
residue field of `p`.  Then some tensor power `M^{⊗ n} ⟶ 𝟙 ≅ Q(R) ⟶ Q(R ⧸ I)` vanishes. -/
theorem exists_unitPowMap_comp_map_mkQ_eq_zero [IsNoetherianRing R] (I : Ideal R)
    (hI : ∀ p : Ideal R, p.IsPrime → I ≤ p →
      ∃ s ∉ p, h ≫ e.inv ≫ Q.map (s • ModuleCat.ofHom p.mkQ) = 0) :
    ∃ n, unitPowMap h n ≫ e.inv ≫ Q.map (ModuleCat.ofHom I.mkQ) = 0 := by
  obtain ⟨n, hn⟩ := Ideal.exists_eq_top_of_forall_prime (𝔞 := powAnnihilator e h)
    (fun a b I J ↦ powAnnihilator_mul_le t e htens hQle hQge hQ h a b
      (IsNoetherian.noetherian I) J)
    (le_powAnnihilator e h) (mul_mem_powAnnihilator e h)
    (fun a b J r hr hreg ↦ powAnnihilator_sup_span_le t e htens hQle hQge hQ h a b J r hr hreg)
    (powAnnihilator_le_succ e h) I fun p hp hIp hle ↦ by
      obtain ⟨s, hs, h0⟩ := hI p hp hIp
      refine hs (hle ((mem_powAnnihilator e h).2 ?_))
      obtain ⟨φ, hφ⟩ := exists_unitPowMap_one h
      rw [hφ, Category.assoc, Category.assoc, h0, comp_zero]
  have h1 : (1 : R) ∈ powAnnihilator e h n I := hn ▸ Submodule.mem_top
  exact ⟨n, by rwa [mem_powAnnihilator, one_smul, Category.assoc] at h1⟩

end Rules

end

end Triangulated

end Heart

end CategoryTheory
