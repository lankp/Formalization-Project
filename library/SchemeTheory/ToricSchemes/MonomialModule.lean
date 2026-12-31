/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Modules spanned by monomials

Let `S` be a submonoid of a commutative group `V` and `X` a subset of `V` that contains `u + v` when
it contains `v` and `u' + (u + v)`, for `u, u' ∈ S`.  The free `k`-module on the monomials $χ^v$, `v
∈ X`, is a module over $k[S]$: $χ^u χ^v$ is $χ^{u + v}$ if `u + v ∈ X`, and `0` otherwise.

## Main definitions

* `DCAG.Toric.ConvexSet`: the subsets `X`.
* `DCAG.Toric.MonomialModule`: the module $k[X]$ over $k[S]$.
* `DCAG.Toric.MonomialModule.shift`: the homomorphism $k[X] → k[Y]$, $χ^v ↦ χ^{v + e}$.

## References

* [Dan78] V. I. Danilov, *The geometry of toric varieties*, Russian Math. Surveys 33 (1978), 97–154.

## Tags

toric variety, monoid ring, monomial
-/

@[expose] public section

open AddMonoidAlgebra

namespace DCAG.Toric

variable {V : Type*} [AddCommGroup V]

/-- A subset of `V` that contains `v + u` when it contains `v` and `v + u + u'`, for `u, u' ∈ S`. -/
structure ConvexSet (S : AddSubmonoid V) where
  /-- The underlying set. -/
  carrier : Set V
  /-- The condition on the set. -/
  mem_of_add_add ⦃v : V⦄ (hv : v ∈ carrier) ⦃u : V⦄ (hu : u ∈ S) ⦃u' : V⦄ (hu' : u' ∈ S)
    (h : v + u + u' ∈ carrier) : v + u ∈ carrier

variable {S : AddSubmonoid V} (k : Type*) [CommRing k]

/-- The free `k`-module on the monomials with exponents in `X`. -/
def MonomialModule (X : ConvexSet S) : Type _ := X.carrier →₀ k

noncomputable instance (X : ConvexSet S) : AddCommGroup (MonomialModule k X) :=
  inferInstanceAs (AddCommGroup (X.carrier →₀ k))

noncomputable instance (X : ConvexSet S) : Module k (MonomialModule k X) :=
  inferInstanceAs (Module k (X.carrier →₀ k))

namespace MonomialModule

variable {k} {X Y Z : ConvexSet S}

/-- The monomial $c χ^v$. -/
noncomputable def monomial (v : X.carrier) (c : k) : MonomialModule k X := Finsupp.single v c

/-- The coefficient of $χ^v$. -/
def coeff (f : MonomialModule k X) (v : X.carrier) : k := Finsupp.toFun f v

@[ext]
theorem ext {f g : MonomialModule k X} (h : ∀ v, f.coeff v = g.coeff v) : f = g := Finsupp.ext h

/-- Two `k`-linear maps are equal if they agree on the monomials. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module k N] {f g : MonomialModule k X →ₗ[k] N}
    (h : ∀ v, f (monomial v 1) = g (monomial v 1)) : f = g :=
  Finsupp.lhom_ext' fun v ↦ LinearMap.ext_ring (h v)

open scoped Classical in
variable (k X Y) in
/-- The `k`-linear map $χ^v ↦ χ^{v + e}$, where $χ^{v + e}$ is `0` if `v + e ∉ Y`. -/
noncomputable def shiftₗ (e : V) : MonomialModule k X →ₗ[k] MonomialModule k Y :=
  Finsupp.linearCombination k fun v : X.carrier ↦
    if h : (v : V) + e ∈ Y.carrier then monomial ⟨v + e, h⟩ (1 : k) else 0

theorem shiftₗ_monomial_of_mem {e : V} (v : X.carrier) (h : (v : V) + e ∈ Y.carrier) :
    shiftₗ k X Y e (monomial v 1) = monomial ⟨v + e, h⟩ 1 :=
  (Finsupp.linearCombination_single ..).trans (by simp [h])

theorem shiftₗ_monomial_of_notMem {e : V} (v : X.carrier) (h : (v : V) + e ∉ Y.carrier) :
    shiftₗ k X Y e (monomial v 1) = 0 :=
  (Finsupp.linearCombination_single ..).trans (by simp [h])

/-- Induction on elements: sums and multiples of monomials. -/
theorem induction_linear {p : MonomialModule k X → Prop} (f : MonomialModule k X) (zero : p 0)
    (add : ∀ f g, p f → p g → p (f + g)) (smul : ∀ (c : k) v, p (c • monomial v 1)) : p f :=
  Finsupp.induction_linear (motive := p) f zero add fun v c ↦ by
    simpa [monomial] using (Finsupp.smul_single_one v c ▸ smul c v : p (Finsupp.single v c))

@[simp] theorem coeff_zero (v : X.carrier) : (0 : MonomialModule k X).coeff v = 0 := rfl

@[simp] theorem coeff_add (f g : MonomialModule k X) (v : X.carrier) :
    (f + g).coeff v = f.coeff v + g.coeff v := rfl

@[simp] theorem coeff_smul (c : k) (f : MonomialModule k X) (v : X.carrier) :
    (c • f).coeff v = c * f.coeff v := rfl

/-- The coefficients are zero outside a finite set. -/
theorem exists_finset_coeff (f : MonomialModule k X) :
    ∃ s : Finset V, ∀ v : X.carrier, f.coeff v ≠ 0 → (v : V) ∈ s := by
  classical
  exact ⟨f.support.image Subtype.val, fun v hv ↦
    Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hv)⟩

open scoped Classical in
variable (X) in
/-- The element with the coefficients `b` on the finite set `s`. -/
noncomputable def ofCoeff (s : Finset V) (b : V → k) : MonomialModule k X :=
  Finsupp.onFinset (s.subtype (· ∈ X.carrier)) (fun v ↦ if (v : V) ∈ s then b v else 0)
    fun v hv ↦ by
      rw [Finset.mem_subtype]
      by_contra h
      simp [h] at hv

open scoped Classical in
@[simp]
theorem coeff_ofCoeff (s : Finset V) (b : V → k) (v : X.carrier) :
    (ofCoeff X s b).coeff v = if (v : V) ∈ s then b v else 0 := rfl

open scoped Classical in
theorem coeff_monomial (v v' : X.carrier) (c : k) :
    (monomial v c).coeff v' = if v = v' then c else 0 := Finsupp.single_apply

/-- The coefficient of $χ^{v + e}$ in the shift is that of $χ^v$. -/
theorem coeff_shiftₗ_of_mem {e : V} (f : MonomialModule k X) (y : Y.carrier)
    (h : (y : V) - e ∈ X.carrier) : (shiftₗ k X Y e f).coeff y = f.coeff ⟨y - e, h⟩ := by
  classical
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul c v =>
    by_cases h' : (v : V) + e ∈ Y.carrier
    · simp [shiftₗ_monomial_of_mem v h', coeff_monomial, Subtype.ext_iff, eq_sub_iff_add_eq]
    · have : v ≠ ⟨y - e, h⟩ := by rintro rfl; exact h' (by simp)
      simp [shiftₗ_monomial_of_notMem v h', coeff_monomial, this]

/-- The coefficient of $χ^y$ in the shift by `e` is `0` if `y - e ∉ X`. -/
theorem coeff_shiftₗ_of_notMem {e : V} (f : MonomialModule k X) (y : Y.carrier)
    (h : (y : V) - e ∉ X.carrier) : (shiftₗ k X Y e f).coeff y = 0 := by
  classical
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul c v =>
    by_cases h' : (v : V) + e ∈ Y.carrier
    · have : (⟨v + e, h'⟩ : Y.carrier) ≠ y := by rintro rfl; exact h (by simp)
      simp [shiftₗ_monomial_of_mem v h', coeff_monomial, this]
    · simp [shiftₗ_monomial_of_notMem v h']

/-- Shifts compose, if every way from `X` to `Z` passes through `Y`. -/
theorem shiftₗ_comp {d e : V}
    (h : ∀ v ∈ X.carrier, v + d + e ∈ Z.carrier → v + d ∈ Y.carrier) :
    shiftₗ k Y Z e ∘ₗ shiftₗ k X Y d = shiftₗ k X Z (d + e) := by
  refine linearMap_ext fun v ↦ ?_
  by_cases h₁ : (v : V) + d ∈ Y.carrier
  · by_cases h₂ : (v : V) + d + e ∈ Z.carrier
    · simp [shiftₗ_monomial_of_mem, h₁, h₂, ← add_assoc]
    · simp [shiftₗ_monomial_of_mem, shiftₗ_monomial_of_notMem, h₁, h₂, ← add_assoc]
  · have h₂ : (v : V) + d + e ∉ Z.carrier := fun h₂ ↦ h₁ (h v v.2 h₂)
    simp [shiftₗ_monomial_of_notMem, h₁, h₂, ← add_assoc]

variable (k X) in
theorem shiftₗ_zero : shiftₗ k X X 0 = LinearMap.id :=
  linearMap_ext fun v ↦ by simp [shiftₗ_monomial_of_mem]

variable (k X) in
/-- The multiplication by the monomials of $k[S]$. -/
noncomputable def action : Multiplicative S →* Module.End k (MonomialModule k X) where
  toFun u := shiftₗ k X X (u.toAdd : V)
  map_one' := shiftₗ_zero k X
  map_mul' u u' := by
    rw [mul_comm, Module.End.mul_eq_comp, shiftₗ_comp]
    · simp
    · exact fun v hv h ↦ X.mem_of_add_add hv u'.toAdd.2 u.toAdd.2 h

noncomputable instance : Module k[S] (MonomialModule k X) :=
  Module.compHom _ (AddMonoidAlgebra.lift k (Module.End k (MonomialModule k X)) S
    (action k X)).toRingHom

theorem single_smul (u : S) (c : k) (f : MonomialModule k X) :
    (single u c : k[S]) • f = c • shiftₗ k X X u f := by
  change AddMonoidAlgebra.lift k _ S (action k X) (single u c) f = _
  simp [AddMonoidAlgebra.lift_single, action]

instance : IsScalarTower k k[S] (MonomialModule k X) where
  smul_assoc c a f := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [smul_add, add_smul, ha, hb]
    | single u b => simp [single_smul, AddMonoidAlgebra.smul_single, mul_smul]

variable (k X Y) in
/-- The homomorphism $k[X] → k[Y]$, $χ^v ↦ χ^{v + e}$, where $χ^{v + e}$ is `0` if `v + e ∉ Y`. -/
noncomputable def shift (e : V) (h : ∀ v ∈ X.carrier, ∀ u ∈ S, v + u + e ∈ Y.carrier →
    (v + u ∈ X.carrier ↔ v + e ∈ Y.carrier)) : MonomialModule k X →ₗ[k[S]] MonomialModule k Y where
  __ := shiftₗ k X Y e
  map_smul' a f := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp_all [add_smul]
    | single u c =>
      suffices shiftₗ k X Y e ∘ₗ shiftₗ k X X u = shiftₗ k Y Y u ∘ₗ shiftₗ k X Y e by
        simpa [single_smul] using congr(c • $this f)
      refine linearMap_ext fun v ↦ ?_
      have h' := h v v.2 u u.2
      by_cases h₀ : (v : V) + u + e ∈ Y.carrier <;> by_cases h₁ : (v : V) + u ∈ X.carrier <;>
        by_cases h₂ : (v : V) + e ∈ Y.carrier <;>
        simp_all [shiftₗ_monomial_of_mem, shiftₗ_monomial_of_notMem, add_right_comm _ e]

@[simp]
theorem coe_shift (e : V) (h) : (shift k X Y e h).restrictScalars k = shiftₗ k X Y e := rfl

theorem shift_apply (e : V) (h) (f : MonomialModule k X) :
    shift k X Y e h f = shiftₗ k X Y e f := rfl

/-- If `X` is the set `S`, then the module of `X` is the ring $k[S]$. -/
theorem nonempty_linearEquiv (hX : X.carrier = S) :
    Nonempty (k[S] ≃ₗ[k[S]] MonomialModule k X) := by
  classical
  have hS (u : S) : (u : V) ∈ X.carrier := hX ▸ u.2
  have h0 : (0 : V) ∈ X.carrier := hS 0
  let f : k[S] →ₗ[k[S]] MonomialModule k X :=
    LinearMap.toSpanSingleton _ _ (monomial ⟨0, h0⟩ 1)
  have hf (u : S) (c : k) : f (single u c) = c • monomial (X := X) ⟨u, hS u⟩ 1 := by
    have h2 : (0 : V) + u ∈ X.carrier := by simpa using hS u
    rw [LinearMap.toSpanSingleton_apply, single_smul, shiftₗ_monomial_of_mem ⟨0, h0⟩ h2]
    exact congrArg (fun v ↦ c • monomial v (1 : k)) (Subtype.ext (zero_add (u : V)))
  have hf' (a : k[S]) (u : S) : (f a).coeff ⟨u, hS u⟩ = a.coeff u := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single u' c =>
      rw [hf, coeff_smul, coeff_monomial, coeff_single, Finsupp.single_apply]
      by_cases h : u' = u
      · simp [h]
      · have h1 : (⟨u', hS u'⟩ : X.carrier) ≠ ⟨u, hS u⟩ := fun h' ↦ h (Subtype.ext congr(($h' : V)))
        exact (congrArg _ (ite_eq_right h1)).trans ((mul_zero c).trans (ite_eq_right h).symm)
  refine ⟨.ofBijective f ⟨fun a b hab ↦ ?_, fun g ↦ ?_⟩⟩
  · ext u
    rw [← hf', ← hf', hab]
  · induction g using induction_linear with
    | zero => exact ⟨0, map_zero f⟩
    | add g g' hg hg' =>
      obtain ⟨a, rfl⟩ := hg
      obtain ⟨b, rfl⟩ := hg'
      exact ⟨a + b, map_add f a b⟩
    | smul c v => exact ⟨single ⟨v, hX.subset v.2⟩ c, hf _ c⟩

end MonomialModule

end DCAG.Toric
