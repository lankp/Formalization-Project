/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Devissage/CompactGeneratedHomologicalNatTrans.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Natural transformations of homological functors on a distinguished triangle

A homological functor maps a distinguished triangle to a long exact sequence. If a natural
transformation of homological functors is an isomorphism at the shifts of two vertices of a
distinguished triangle, then it is one at the shifts of the third.

## Main definitions

* `DCAG.HomologicalDevissage.homologyRow`: five consecutive terms of the long exact sequence.

## Main results

* `DCAG.HomologicalDevissage.homologyRow_exact`: they form an exact sequence.
* `DCAG.HomologicalDevissage.isIso_app_obj₃`, `DCAG.HomologicalDevissage.isIso_app_shift_obj₃`: the
  third vertex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v v' u u'

namespace DCAG.HomologicalDevissage

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A : Type u'} [Category.{v'} A] [Abelian A]

/-- The sequence `H(X₁) ⟶ H(X₂) ⟶ H(X₃) ⟶ H(X₁⟦1⟧) ⟶ H(X₂⟦1⟧)` that a functor `H` associates with a
triangle. -/
def homologyRow (H : D ⥤ A) (T : Triangle D) : ComposableArrows A 4 :=
  ComposableArrows.mk₄ (H.map T.mor₁) (H.map T.mor₂) (H.map T.mor₃) (H.map T.rotate.mor₃)

/-- If `H` is homological and the triangle is distinguished, then the sequence is exact. -/
lemma homologyRow_exact (H : D ⥤ A) [H.IsHomological] (T : Triangle D)
    (hT : T ∈ distTriang D) : (homologyRow H T).Exact :=
  ComposableArrows.exact_of_δ₀ (H.map_distinguished_exact T hT).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀
      (H.map_distinguished_exact T.rotate (rot_of_distTriang _ hT)).exact_toComposableArrows
      (H.map_distinguished_exact T.rotate.rotate
          (rot_of_distTriang _ (rot_of_distTriang _ hT))).exact_toComposableArrows)

variable {H H' : D ⥤ A} (θ : H ⟶ H')

/-- The morphism of sequences that a natural transformation induces. -/
def homologyRowHom (T : Triangle D) : homologyRow H T ⟶ homologyRow H' T :=
  ComposableArrows.homMk₄ (θ.app T.obj₁) (θ.app T.obj₂) (θ.app T.obj₃)
    (θ.app (T.obj₁⟦(1 : ℤ)⟧)) (θ.app (T.obj₂⟦(1 : ℤ)⟧))
    (θ.naturality _) (θ.naturality _) (θ.naturality _) (θ.naturality _)

variable [H.IsHomological] [H'.IsHomological]

/-- Let `θ` be a natural transformation of homological functors. If `θ` is an isomorphism at `X₁`,
`X₂`, `X₁⟦1⟧` and `X₂⟦1⟧`, then it is an isomorphism at `X₃`. -/
theorem isIso_app_obj₃ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : IsIso (θ.app T.obj₁)) (h₂ : IsIso (θ.app T.obj₂))
    (h₁' : IsIso (θ.app (T.obj₁⟦(1 : ℤ)⟧))) (h₂' : IsIso (θ.app (T.obj₂⟦(1 : ℤ)⟧))) :
    IsIso (θ.app T.obj₃) := by
  refine Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (homologyRow_exact H T hT)
    (homologyRow_exact H' T hT) (homologyRowHom θ T) ?_ h₂ h₁' ?_
  · exact inferInstanceAs (Epi (θ.app T.obj₁))
  · exact inferInstanceAs (Mono (θ.app (T.obj₂⟦(1 : ℤ)⟧)))

/-- Let `θ` be a natural transformation of homological functors. If `θ` is an isomorphism at all
shifts of `X₁` and `X₂`, then it is an isomorphism at all shifts of `X₃`. -/
theorem isIso_app_shift_obj₃ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : ∀ n : ℤ, IsIso (θ.app (T.obj₁⟦n⟧))) (h₂ : ∀ n : ℤ, IsIso (θ.app (T.obj₂⟦n⟧)))
    (n : ℤ) : IsIso (θ.app (T.obj₃⟦n⟧)) :=
  isIso_app_obj₃ θ ((Triangle.shiftFunctor D n).obj T)
    (Triangle.shift_distinguished T hT n) (h₁ n) (h₂ n)
    ((NatTrans.isIso_app_iff_of_iso θ ((shiftFunctorAdd' D n 1 (n + 1) rfl).app T.obj₁)).1
      (h₁ (n + 1)))
    ((NatTrans.isIso_app_iff_of_iso θ ((shiftFunctorAdd' D n 1 (n + 1) rfl).app T.obj₂)).1
      (h₂ (n + 1)))

end DCAG.HomologicalDevissage

end
