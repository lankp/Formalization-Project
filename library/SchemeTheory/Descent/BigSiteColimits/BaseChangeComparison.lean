/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/BaseChangeComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.TensorProduct.Free
public import SchemeTheory.Descent.BigSiteColimits.AffineCoproductSections

/-!
# Sections of a module with a presentation as a base change

## Main definitions

* `Module.BaseChange.baseChangeEquivOfBasis`: the base change of a module with a basis.
* `Module.BaseChange.baseChangeEquivOfPresentation`: the base change of a module with a
  presentation.
* `SheafOfModules.tautBasis`: the basis of the sections of a coproduct of copies of the structure
  sheaf over an object with finite subcoverings.

## Main results

* `Module.BaseChange.bijective_liftBaseChange_of_basis`: a map that sends a basis to a basis is a
  base change.
* `Module.BaseChange.bijective_liftBaseChange_of_presentation`: if the two terms of a presentation
  are base changes, then so is the module presented.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w u v r t

namespace Module.BaseChange

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

section Basis

variable {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module B M']
  {I : Type*} (bM : Module.Basis I A M) (bM' : Module.Basis I B M')

/-- If `M` has an `A`-basis and `M'` a `B`-basis with the same index set, then `B ⊗[A] M ≃ M'`. -/
noncomputable def baseChangeEquivOfBasis : B ⊗[A] M ≃ₗ[B] M' :=
  (Algebra.TensorProduct.basis B bM).equiv bM' (Equiv.refl I)

/-- The isomorphism `baseChangeEquivOfBasis` sends basis vectors to basis vectors. -/
@[simp]
lemma baseChangeEquivOfBasis_one_tmul (i : I) :
    baseChangeEquivOfBasis bM bM' ((1 : B) ⊗ₜ[A] bM i) = bM' i := by
  rw [← Algebra.TensorProduct.basis_apply bM i]
  exact Module.Basis.equiv_apply (Algebra.TensorProduct.basis B bM) i bM' (Equiv.refl I)

variable [Module A M'] [IsScalarTower A B M']

/-- If an `A`-linear map sends a basis to a basis, then its extension to `B ⊗[A] M` is
`baseChangeEquivOfBasis`. See also [SGA, 3 V 4.2]. -/
lemma liftBaseChange_eq_of_basis (f : M →ₗ[A] M') (hf : ∀ i, f (bM i) = bM' i) :
    f.liftBaseChange B = (baseChangeEquivOfBasis bM bM').toLinearMap :=
  (Algebra.TensorProduct.basis B bM).ext fun i ↦ by
    rw [Algebra.TensorProduct.basis_apply, LinearMap.liftBaseChange_tmul, one_smul, hf i]
    exact (baseChangeEquivOfBasis_one_tmul bM bM' i).symm

/-- If an `A`-linear map from `M` to `M'` sends an `A`-basis to a `B`-basis, then `B ⊗[A] M → M'` is
bijective. -/
lemma bijective_liftBaseChange_of_basis (f : M →ₗ[A] M') (hf : ∀ i, f (bM i) = bM' i) :
    Function.Bijective (f.liftBaseChange B) := by
  rw [liftBaseChange_eq_of_basis bM bM' f hf]
  exact (baseChangeEquivOfBasis bM bM').bijective

end Basis

section Presentation

variable {QT PT NT QW PW NW : Type*}
  [AddCommGroup QT] [Module A QT] [AddCommGroup PT] [Module A PT]
  [AddCommGroup NT] [Module A NT]
  [AddCommGroup QW] [Module A QW] [Module B QW] [IsScalarTower A B QW]
  [AddCommGroup PW] [Module A PW] [Module B PW] [IsScalarTower A B PW]
  [AddCommGroup NW] [Module A NW] [Module B NW] [IsScalarTower A B NW]
  (aT : QT →ₗ[A] PT) (bT : PT →ₗ[A] NT) (aW : QW →ₗ[B] PW) (bW : PW →ₗ[B] NW)
  (rQ : QT →ₗ[A] QW) (rP : PT →ₗ[A] PW) (rN : NT →ₗ[A] NW)

/-- A commutative square of linear maps stays commutative after a base change. -/
lemma liftBaseChange_comp_lTensor {M M' MW M'W : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] [AddCommGroup MW] [Module A MW] [Module B MW]
    [IsScalarTower A B MW] [AddCommGroup M'W] [Module A M'W] [Module B M'W]
    [IsScalarTower A B M'W] (f : M →ₗ[A] M') (fW : MW →ₗ[B] M'W) (rM : M →ₗ[A] MW)
    (rM' : M' →ₗ[A] M'W) (hsq : ∀ m, rM' (f m) = fW (rM m)) (x : B ⊗[A] M) :
    rM'.liftBaseChange B (LinearMap.lTensor B f x) = fW (rM.liftBaseChange B x) := by
  induction x with
  | tmul b m =>
    rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
      map_smul, hsq m]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Let `QT → PT → NT → 0` and `QW → PW → NW → 0` be presentations over `A` and `B` with compatible
maps between them. If `QW` and `PW` are the base changes of `QT` and `PT`, then `NW` is that of
`NT`. -/
theorem bijective_liftBaseChange_of_presentation
    (hsqa : ∀ q, rP (aT q) = aW (rQ q)) (hsqb : ∀ p, rN (bT p) = bW (rP p))
    (hQ : Function.Bijective (rQ.liftBaseChange B))
    (hP : Function.Bijective (rP.liftBaseChange B))
    (hbT : Function.Surjective bT) (hbW : Function.Surjective bW)
    (hzero : ∀ q, bT (aT q) = 0)
    (hexW : ∀ p, bW p = 0 → p ∈ LinearMap.range aW) :
    Function.Bijective (rN.liftBaseChange B) := by
  have hcb := liftBaseChange_comp_lTensor (A := A) (B := B) bT bW rP rN hsqb
  have hca := liftBaseChange_comp_lTensor (A := A) (B := B) aT aW rQ rP hsqa
  refine ⟨?_, fun n ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective B hbT y
    obtain ⟨q, hq⟩ := hexW _ (by rw [← hcb x, hy])
    obtain ⟨z, hz⟩ := hQ.2 q
    have hx : LinearMap.lTensor B aT z = x := by
      refine hP.1 ?_
      rw [hca z, hz, hq]
    have hzero' : LinearMap.lTensor B bT (LinearMap.lTensor B aT z) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        show bT ∘ₗ aT = 0 from LinearMap.ext hzero, LinearMap.lTensor_zero]
      rfl
    rw [← hx, hzero']
  · obtain ⟨p, hp⟩ := hbW n
    obtain ⟨x, hx⟩ := hP.2 p
    exact ⟨LinearMap.lTensor B bT x, by rw [hcb x, hx, hp]⟩

/-- The isomorphism `B ⊗[A] NT ≃ NW` of `bijective_liftBaseChange_of_presentation`. -/
noncomputable def baseChangeEquivOfPresentation
    (hsqa : ∀ q, rP (aT q) = aW (rQ q)) (hsqb : ∀ p, rN (bT p) = bW (rP p))
    (hQ : Function.Bijective (rQ.liftBaseChange B))
    (hP : Function.Bijective (rP.liftBaseChange B))
    (hbT : Function.Surjective bT) (hbW : Function.Surjective bW)
    (hzero : ∀ q, bT (aT q) = 0)
    (hexW : ∀ p, bW p = 0 → p ∈ LinearMap.range aW) :
    B ⊗[A] NT ≃ₗ[B] NW :=
  LinearEquiv.ofBijective _ (bijective_liftBaseChange_of_presentation aT bT aW bW rQ rP rN
    hsqa hsqb hQ hP hbT hbW hzero hexW)

/-- The isomorphism `baseChangeEquivOfPresentation` sends `1 ⊗ n` to `rN n`. -/
lemma baseChangeEquivOfPresentation_one_tmul
    (hsqa : ∀ q, rP (aT q) = aW (rQ q)) (hsqb : ∀ p, rN (bT p) = bW (rP p))
    (hQ : Function.Bijective (rQ.liftBaseChange B))
    (hP : Function.Bijective (rP.liftBaseChange B))
    (hbT : Function.Surjective bT) (hbW : Function.Surjective bW)
    (hzero : ∀ q, bT (aT q) = 0)
    (hexW : ∀ p, bW p = 0 → p ∈ LinearMap.range aW) (n : NT) :
    baseChangeEquivOfPresentation aT bT aW bW rQ rP rN hsqa hsqb hQ hP hbT hbW hzero hexW
        ((1 : B) ⊗ₜ[A] n) = rN n := by
  change rN.liftBaseChange B ((1 : B) ⊗ₜ[A] n) = rN n
  rw [LinearMap.liftBaseChange_tmul, one_smul]

end Presentation

end Module.BaseChange

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  {I : Type w} {N : SheafOfModules.{max t r} R}
  (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ N)

/-- Over an object with finite subcoverings, the `tautGen` are a basis of the sections of a
coproduct of copies of the structure sheaf. -/
noncomputable def tautBasis (hN : IsColimit (Cofan.mk N ι)) {V : C}
    (hV : J.HasFiniteSubcovering V) :
    Module.Basis I (R.obj.obj (op V)) (N.val.obj (op V)) :=
  Module.Basis.ofRepr (sectionsEquivFinsupp ι hN hV).symm

/-- The vectors of `tautBasis` are the `tautGen`. -/
@[simp]
lemma tautBasis_apply (hN : IsColimit (Cofan.mk N ι)) {V : C}
    (hV : J.HasFiniteSubcovering V) (i : I) :
    tautBasis ι hN hV i = tautGen ι i (op V) := by
  have h : (sectionsEquivFinsupp ι hN hV) (Finsupp.single i 1) = tautGen ι i (op V) := by
    rw [sectionsEquivFinsupp_apply, Finsupp.linearCombination_single, one_smul]
  exact h

end SheafOfModules
