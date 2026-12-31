/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/PresheafCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.SheafBaseChange

/-!
# Sections of the presheaf cokernel of a presentation

## Main definitions

* `PresheafOfModules.IsPresheafCokernel`: a morphism that is a cokernel of a given one on the
  sections over every object.

## Main results

* `PresheafOfModules.isPresheafCokernel_cokernelπ`: the cokernel in presheaves of modules has this
  property.
* `SheafOfModules.exists_baseChangeEquiv_of_isPresheafCokernel`: the sections over `W` of the
  presheaf cokernel of a morphism of coproducts of copies of the structure sheaf are the base change
  of those over `T`.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe w u v r m t

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{r}}

/-- The morphism `π` is surjective on the sections over every object, and its kernel there is the
image of `f`. -/
structure IsPresheafCokernel {M N Q : PresheafOfModules.{m} R} (f : M ⟶ N) (π : N ⟶ Q) :
    Prop where
  /-- The morphism `π` is surjective on sections. -/
  surjective (X : Cᵒᵖ) : Function.Surjective (π.app X)
  /-- The kernel of `π` on sections is the image of `f`. -/
  exact (X : Cᵒᵖ) : Function.Exact (f.app X).hom (π.app X).hom

namespace IsPresheafCokernel

variable {M N Q : PresheafOfModules.{m} R} {f : M ⟶ N} {π : N ⟶ Q}

/-- The composite of `f` with a presheaf cokernel is zero on sections. -/
lemma app_app_eq_zero (hπ : IsPresheafCokernel f π) (X : Cᵒᵖ) (x : M.obj X) :
    π.app X (f.app X x) = 0 :=
  (hπ.exact X).apply_apply_eq_zero x

/-- A section that a presheaf cokernel of `f` sends to zero is a value of `f`. -/
lemma mem_range_of_app_eq_zero (hπ : IsPresheafCokernel f π) (X : Cᵒᵖ) {y : N.obj X}
    (hy : π.app X y = 0) : y ∈ LinearMap.range (f.app X).hom :=
  (hπ.exact X y).1 hy

end IsPresheafCokernel

/-- The cokernel of a morphism of presheaves of modules is a presheaf cokernel. -/
theorem isPresheafCokernel_cokernelπ {M N : PresheafOfModules.{m} R} (f : M ⟶ N) :
    IsPresheafCokernel f (cokernel.π f) := by
  refine ⟨fun X ↦ surjective_of_epi _ X, fun X ↦ ?_⟩
  have hc := CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) (evaluation.{m} R X)
  have hz : (evaluation.{m} R X).map f ≫ (evaluation.{m} R X).map (cokernel.π f) = 0 := by
    rw [← Functor.map_comp, cokernel.condition, Functor.map_zero]
  have hex := (ShortComplex.mk _ _ hz).exact_of_g_is_cokernel hc
  rw [ShortComplex.moduleCat_exact_iff] at hex
  intro y
  refine ⟨fun hy ↦ hex y hy, ?_⟩
  rintro ⟨x, hx⟩
  rw [← hx]
  exact congr($hz x)

end PresheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- A morphism of presheaves of modules is compatible with restriction. -/
private theorem app_restrictₛₗ {M N : PresheafOfModules.{m} R.obj} (f : M ⟶ N) {X Y : Cᵒᵖ}
    (g : X ⟶ Y) (x : M.obj X) : f.app Y (M.restrictₛₗ g x) = N.restrictₛₗ g (f.app X x) :=
  PresheafOfModules.naturality_apply f g x

section Presentation

variable {T W : C} {K I : Type w} {Q P : SheafOfModules.{max t r} R}
  {N : PresheafOfModules.{max t r} R.obj}
  (κ : ∀ _ : K, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ Q)
  (ι : ∀ _ : I, uliftForPresentation.{u, v, r, r, t} (unit R) ⟶ P)
  (h : W ⟶ T) (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Module A (Q.val.obj (op T))] [Module A (P.val.obj (op T))] [Module A (N.obj (op T))]
  [Module A (Q.val.obj (op W))] [Module B (Q.val.obj (op W))]
  [IsScalarTower A B (Q.val.obj (op W))]
  [Module A (P.val.obj (op W))] [Module B (P.val.obj (op W))]
  [IsScalarTower A B (P.val.obj (op W))]
  [Module A (N.obj (op W))] [Module B (N.obj (op W))]
  [IsScalarTower A B (N.obj (op W))]
  (basQT : Module.Basis K A (Q.val.obj (op T))) (basQW : Module.Basis K B (Q.val.obj (op W)))
  (basPT : Module.Basis I A (P.val.obj (op T))) (basPW : Module.Basis I B (P.val.obj (op W)))
  (hbasQT : ∀ k, basQT k = tautGen κ k (op T)) (hbasQW : ∀ k, basQW k = tautGen κ k (op W))
  (hbasPT : ∀ i, basPT i = tautGen ι i (op T)) (hbasPW : ∀ i, basPW i = tautGen ι i (op W))
  (rQ : Q.val.obj (op T) →ₗ[A] Q.val.obj (op W))
  (hrQ : ∀ x, rQ x = Q.val.restrictₛₗ h.op x)
  (rP : P.val.obj (op T) →ₗ[A] P.val.obj (op W))
  (hrP : ∀ x, rP x = P.val.restrictₛₗ h.op x)
  (rN : N.obj (op T) →ₗ[A] N.obj (op W))
  (hrN : ∀ x, rN x = N.restrictₛₗ h.op x)

include hbasQT hbasQW hbasPT hbasPW hrQ hrP hrN in
/-- Let `Q` and `P` be coproducts of copies of the structure sheaf that have the images of the unit
sections as bases over `T` and `W`, and `N` the presheaf cokernel of a morphism `Q ⟶ P`. Then
`B ⊗[A] N(T) ≃ N(W)`, where `1 ⊗ n` corresponds to the restriction of `n`. -/
theorem exists_baseChangeEquiv_of_isPresheafCokernel (a : Q ⟶ P) (π : P.val ⟶ N)
    (hπ : PresheafOfModules.IsPresheafCokernel a.val π)
    (aT : Q.val.obj (op T) →ₗ[A] P.val.obj (op T))
    (haT : ∀ q, aT q = a.val.app (op T) q)
    (bT : P.val.obj (op T) →ₗ[A] N.obj (op T))
    (hbT : ∀ p, bT p = π.app (op T) p)
    (aW : Q.val.obj (op W) →ₗ[B] P.val.obj (op W))
    (haW : ∀ q, aW q = a.val.app (op W) q)
    (bW : P.val.obj (op W) →ₗ[B] N.obj (op W))
    (hbW : ∀ p, bW p = π.app (op W) p) :
    ∃ e : B ⊗[A] N.obj (op T) ≃ₗ[B] N.obj (op W),
      ∀ n, e ((1 : B) ⊗ₜ[A] n) = N.restrictₛₗ h.op n := by
  have hsqa : ∀ q, rP (aT q) = aW (rQ q) := fun q ↦ by
    rw [haT, hrP, haW, hrQ, app_restrictₛₗ]
  have hsqb : ∀ p, rN (bT p) = bW (rP p) := fun p ↦ by
    rw [hbT, hrN, hbW, hrP, app_restrictₛₗ]
  have hsurjT : Function.Surjective bT := by
    rw [show ⇑bT = π.app (op T) from funext hbT]
    exact hπ.surjective _
  have hsurjW : Function.Surjective bW := by
    rw [show ⇑bW = π.app (op W) from funext hbW]
    exact hπ.surjective _
  have hzero : ∀ q, bT (aT q) = 0 := fun q ↦ by
    rw [hbT, haT]
    exact hπ.app_app_eq_zero (op T) q
  have hexW : ∀ p, bW p = 0 → p ∈ LinearMap.range aW := fun p hp ↦ by
    obtain ⟨q, hq⟩ := hπ.mem_range_of_app_eq_zero (op W) (y := p) (by rw [← hbW]; exact hp)
    exact ⟨q, by rw [haW]; exact hq⟩
  exact ⟨Module.BaseChange.baseChangeEquivOfPresentation aT bT aW bW rQ rP rN hsqa hsqb
      (bijective_liftBaseChange_of_tautBasis κ h A B basQT basQW hbasQT hbasQW rQ hrQ)
      (bijective_liftBaseChange_of_tautBasis ι h A B basPT basPW hbasPT hbasPW rP hrP)
      hsurjT hsurjW hzero hexW,
    fun n ↦ (Module.BaseChange.baseChangeEquivOfPresentation_one_tmul aT bT aW bW rQ rP rN
      hsqa hsqb _ _ hsurjT hsurjW hzero hexW n).trans (hrN n)⟩

end Presentation

end SheafOfModules
