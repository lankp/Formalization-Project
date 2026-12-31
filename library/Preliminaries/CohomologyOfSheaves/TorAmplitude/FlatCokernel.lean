/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Tensoring with a cokernel

Let `⊗` be a right exact additive bifunctor on an abelian category and let `S` be a short complex
which stays exact after tensoring with every object. Then tensoring with the cokernel of its second
map preserves monomorphisms.

## Main results

* `DCAG.Cohomology.TorAmplitude.FlatCokernel.preservesMonomorphisms_tensor_cokernel`
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.TorAmplitude.FlatCokernel

variable {C : Type*} [Category* C] [Abelian C]

/-- The lift in the diagram chase for `mono_cokernel_map_of_exact`: an element `x` of `S₁.X₃` which
becomes a boundary in `S₂` is, up to an epimorphism, a boundary in `S₁`. -/
private lemma exists_lift_of_exact
    {S₁ S₂ S₃ : ShortComplex C} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (hfg : f ≫ g = 0)
    (h₂ : (ShortComplex.mk f.τ₂ g.τ₂
      (by simpa using congrArg ShortComplex.Hom.τ₂ hfg)).Exact)
    (h₃ : S₃.Exact) [Epi g.τ₁] [Mono f.τ₃] {A : C} (x : A ⟶ S₁.X₃) (y : A ⟶ S₂.X₂)
    (hy : x ≫ f.τ₃ = y ≫ S₂.g) :
    ∃ (B : C) (π : B ⟶ A) (_ : Epi π) (v : B ⟶ S₁.X₂), π ≫ x = v ≫ S₁.g := by
  have hyg : (y ≫ g.τ₂) ≫ S₃.g = 0 := by
    have hf₃ : f.τ₃ ≫ g.τ₃ = 0 := by simpa using congrArg ShortComplex.Hom.τ₃ hfg
    rw [Category.assoc, g.comm₂₃, ← Category.assoc, ← hy, Category.assoc, hf₃, comp_zero]
  obtain ⟨A₁, π₁, hπ₁, t, ht⟩ := h₃.exact_up_to_refinements (y ≫ g.τ₂) hyg
  obtain ⟨A₂, π₂, hπ₂, s, hs⟩ := surjective_up_to_refinements_of_epi g.τ₁ t
  have hv : (π₂ ≫ π₁ ≫ y - s ≫ S₂.f) ≫ g.τ₂ = 0 := by
    rw [Preadditive.sub_comp, sub_eq_zero]
    simp only [Category.assoc, ht, ← g.comm₁₂]
    rw [← Category.assoc, hs, Category.assoc]
  obtain ⟨A₃, π₃, hπ₃, v, hv⟩ := h₂.exact_up_to_refinements _ hv
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, v, (cancel_mono f.τ₃).1 ?_⟩
  calc
    _ = (π₃ ≫ (π₂ ≫ π₁ ≫ y - s ≫ S₂.f)) ≫ S₂.g := by
      simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, S₂.zero, comp_zero,
        sub_zero, hy]
    _ = _ := by rw [hv]; simp only [Category.assoc, f.comm₂₃]

/-- Let `S₁ ⟶ S₂ ⟶ S₃` be short complexes with zero composite and exact middle column, let `S₃` be
exact, `g.τ₁` an epimorphism and `f.τ₃` a monomorphism. Then the map from the cokernel of `S₁.g` to
that of `S₂.g` is a monomorphism. -/
private lemma mono_cokernel_map_of_exact
    {S₁ S₂ S₃ : ShortComplex C} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (hfg : f ≫ g = 0)
    (h₂ : (ShortComplex.mk f.τ₂ g.τ₂
      (by simpa using congrArg ShortComplex.Hom.τ₂ hfg)).Exact)
    (h₃ : S₃.Exact) [Epi g.τ₁] [Mono f.τ₃]
    {Q₁ Q₂ : C} (q₁ : S₁.X₃ ⟶ Q₁) (q₂ : S₂.X₃ ⟶ Q₂) (w₁ : S₁.g ≫ q₁ = 0) (w₂ : S₂.g ≫ q₂ = 0)
    [Epi q₁] (hq₂ : (ShortComplex.mk S₂.g q₂ w₂).Exact)
    (φ : Q₁ ⟶ Q₂) (hφ : q₁ ≫ φ = f.τ₃ ≫ q₂) : Mono φ := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro A z hz
  obtain ⟨A₁, π₁, hπ₁, x, hx⟩ := surjective_up_to_refinements_of_epi q₁ z
  have hxf : (x ≫ f.τ₃) ≫ q₂ = 0 := by
    rw [Category.assoc, ← hφ, ← Category.assoc, ← hx, Category.assoc, hz, comp_zero]
  obtain ⟨A₂, π₂, hπ₂, y, hy⟩ := hq₂.exact_up_to_refinements (x ≫ f.τ₃) hxf
  obtain ⟨A₃, π₃, hπ₃, v, hv⟩ :=
    exists_lift_of_exact f g hfg h₂ h₃ (π₂ ≫ x) y ((Category.assoc _ _ _).trans hy)
  apply (cancel_epi (π₃ ≫ π₂ ≫ π₁)).1
  have h := congrArg (· ≫ q₁) hv
  simp only [Category.assoc, w₁, comp_zero] at h
  simp only [Category.assoc, hx, h, comp_zero]

/-- If `S` is a short complex such that `S ⊗ M` is exact for every `M`, then tensoring with the
cokernel of `S.g` preserves monomorphisms. -/
lemma preservesMonomorphisms_tensor_cokernel
    (T : C ⥤ C ⥤ C) [T.Additive] [∀ M, (T.obj M).Additive]
    [∀ M, (T.flip.obj M).Additive]
    [∀ M, PreservesFiniteColimits (T.obj M)]
    [∀ M, PreservesFiniteColimits (T.flip.obj M)]
    (S : ShortComplex C)
    [PreservesFiniteLimits (T.obj S.X₂)]
    [PreservesFiniteLimits (T.obj S.X₃)]
    (hS : ∀ M, (S.map (T.flip.obj M)).Exact) :
    (T.obj (cokernel S.g)).PreservesMonomorphisms where
  preserves {M N} f _ := by
    have hP := ShortComplex.exact_cokernel f
    let α := S.mapNatTrans (T.flip.map f)
    let β := S.mapNatTrans (T.flip.map (cokernel.π f))
    have hαβ : α ≫ β = 0 := by
      ext <;> simp [α, β, ← Functor.map_comp]
    have h₂ : (ShortComplex.mk α.τ₂ β.τ₂
        (by simpa using congrArg ShortComplex.Hom.τ₂ hαβ)).Exact :=
      hP.map (T.obj S.X₂)
    have hβ : Epi β.τ₁ := inferInstanceAs (Epi ((T.obj S.X₁).map (cokernel.π f)))
    have hα : Mono α.τ₃ := inferInstanceAs (Mono ((T.obj S.X₃).map f))
    have hQ := ShortComplex.exact_cokernel S.g
    exact mono_cokernel_map_of_exact α β hαβ h₂ (hS (cokernel f))
      ((T.flip.obj M).map (cokernel.π S.g))
      ((T.flip.obj N).map (cokernel.π S.g))
      (by simp [← NatTrans.comp_app, ← Functor.map_comp])
      (by simp [← NatTrans.comp_app, ← Functor.map_comp])
      (hQ.map_of_epi_of_preservesCokernel (T.flip.obj N) inferInstance inferInstance)
      ((T.obj (cokernel S.g)).map f)
      ((T.map (cokernel.π S.g)).naturality f).symm

end DCAG.Cohomology.TorAmplitude.FlatCokernel

end
