/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/PushforwardDisjointRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Direct images over an open that the morphism misses

## Main results

* `AlgebraicGeometry.Scheme.Modules.pushforward_app_eq_zero_of_disjoint_range`: a morphism into
  `f_* M` is zero on the sections over an open disjoint from the image of `f`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- The preimage of an open disjoint from the image of a morphism is empty. -/
theorem Scheme.Hom.preimage_eq_bot_of_disjoint_range (f : X ⟶ Y) (V : Y.Opens)
    (hV : (V : Set Y) ∩ Set.range f.base = ∅) : f ⁻¹ᵁ V = ⊥ := by
  ext x
  exact ⟨fun hx ↦ False.elim (hV.subset ⟨hx, x, rfl⟩), fun hx ↦ hx.elim⟩

/-- Over an open disjoint from the image of `f`, the direct image `f_* M` has only the zero
section. -/
theorem Scheme.Modules.subsingleton_pushforward_sections_of_disjoint_range (f : X ⟶ Y)
    (M : X.Modules) (V : Y.Opens) (hV : (V : Set Y) ∩ Set.range f.base = ∅) :
    Subsingleton Γ((Scheme.Modules.pushforward f).obj M, V) := by
  change Subsingleton Γ(M, f ⁻¹ᵁ V)
  rw [Scheme.Hom.preimage_eq_bot_of_disjoint_range f V hV]
  exact Module.subsingleton Γ(X, ⊥) _

/-- A morphism of modules into `f_* M` is zero on the sections over an open disjoint from the image
of `f`. -/
theorem Scheme.Modules.pushforward_app_eq_zero_of_disjoint_range (f : X ⟶ Y)
    {M : X.Modules} {N : Y.Modules} (φ : N ⟶ (Scheme.Modules.pushforward f).obj M)
    (V : Y.Opens) (hV : (V : Set Y) ∩ Set.range f.base = ∅) (a : Γ(N, V)) : φ.app V a = 0 :=
  @Subsingleton.elim _
    (Scheme.Modules.subsingleton_pushforward_sections_of_disjoint_range f M V hV) _ _

end AlgebraicGeometry
