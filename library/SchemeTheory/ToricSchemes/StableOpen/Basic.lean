/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.StableOpen.Defs
public import SchemeTheory.ToricSchemes.Variety.Defs

/-!
# The action maps a stable open subscheme into itself
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]

instance (W : Z.left.Opens) : Mono (overOpenι W) :=
  have : Mono ((Over.forget _).map (overOpenι W)) := inferInstanceAs (Mono W.ι)
  (Over.forget _).mono_of_mono_map this

/-- The action maps the product of `T` with a stable open subscheme `W` into `W`. -/
theorem IsStable.range_le {W : Z.left.Opens} (h : IsStable T W) :
    Set.range (T ◁ overOpenι W ≫ ModObj.smul (M := T) (X := Z)).left ⊆ Set.range W.ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  have h1 : (snd T Z).left ((T ◁ overOpenι W).left x) = W.ι ((snd T (overOpen W)).left x) :=
    congr($(congrArg (fun f : T ⊗ overOpen W ⟶ Z ↦ f.left)
      (whiskerLeft_snd T (overOpenι W))) x)
  have h2 : (T ◁ overOpenι W).left x ∈ (snd T Z).left ⁻¹ᵁ W := by
    change (snd T Z).left ((T ◁ overOpenι W).left x) ∈ W
    rw [h1]
    exact Subtype.property _
  exact h.ge h2

end DCAG.Toric
