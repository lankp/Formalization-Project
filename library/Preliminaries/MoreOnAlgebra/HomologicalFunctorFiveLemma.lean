/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Four and five lemmas for homological functors

A morphism of distinguished triangles gives a morphism of the long exact sequences of a homological
functor.  The four and five lemmas then read off its third component from the first two.

## Main definitions

* `CategoryTheory.Functor.homologySequenceComposableArrows₅Map`: the morphism of exact sequences.

## Main results

* `CategoryTheory.Functor.isIso_shift_map_hom₃`: the five lemma for the third component.
* `CategoryTheory.Functor.epi_shift_map_hom₃`: its half for epimorphisms.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits Pretriangulated ComposableArrows

variable {C A : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]
  (F : C ⥤ A) [F.ShiftSequence ℤ] {S T : Triangle C} (φ : S ⟶ T) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁)

/-- The morphism of the homology sequences with six terms that a morphism of triangles gives. -/
def homologySequenceComposableArrows₅Map :
    F.homologySequenceComposableArrows₅ S n₀ n₁ h ⟶
      F.homologySequenceComposableArrows₅ T n₀ n₁ h :=
  homMk₅ ((F.shift n₀).map φ.hom₁) ((F.shift n₀).map φ.hom₂) ((F.shift n₀).map φ.hom₃)
    ((F.shift n₁).map φ.hom₁) ((F.shift n₁).map φ.hom₂) ((F.shift n₁).map φ.hom₃)
    (by simp [← Functor.map_comp])
    (by simp [← Functor.map_comp])
    (F.homologySequenceδ_naturality φ n₀ n₁ h).symm
    (by simp [← Functor.map_comp])
    (by simp [← Functor.map_comp])

variable [F.IsHomological] {φ n₀ n₁}

include h in
/-- The five lemma for the third component of a morphism of distinguished triangles. -/
theorem isIso_shift_map_hom₃ (hS : S ∈ distTriang C) (hT : T ∈ distTriang C)
    (h₁ : Epi ((F.shift n₀).map φ.hom₁)) (h₂ : IsIso ((F.shift n₀).map φ.hom₂))
    (h₁' : IsIso ((F.shift n₁).map φ.hom₁)) (h₂' : Mono ((F.shift n₁).map φ.hom₂)) :
    IsIso ((F.shift n₀).map φ.hom₃) :=
  Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono' (k := 0) (by lia)
    (F.homologySequenceComposableArrows₅_exact S hS n₀ n₁ h)
    (F.homologySequenceComposableArrows₅_exact T hT n₀ n₁ h)
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h) 0 1 2 3 4 rfl rfl rfl rfl rfl h₁ h₂ h₁' h₂'

include h in
/-- The four lemma for the third component of a morphism of distinguished triangles. -/
theorem epi_shift_map_hom₃ (hS : S ∈ distTriang C) (hT : T ∈ distTriang C)
    (h₂ : Epi ((F.shift n₀).map φ.hom₂)) (h₁' : Epi ((F.shift n₁).map φ.hom₁))
    (h₂' : Mono ((F.shift n₁).map φ.hom₂)) : Epi ((F.shift n₀).map φ.hom₃) :=
  Abelian.epi_of_epi_of_epi_of_mono'' (k := 1) (by lia)
    (F.homologySequenceComposableArrows₅_exact S hS n₀ n₁ h)
    (F.homologySequenceComposableArrows₅_exact T hT n₀ n₁ h)
    (F.homologySequenceComposableArrows₅Map φ n₀ n₁ h) 1 2 3 4 rfl rfl rfl rfl h₂ h₁' h₂'

end CategoryTheory.Functor
