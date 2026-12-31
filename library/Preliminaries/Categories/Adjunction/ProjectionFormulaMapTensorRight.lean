/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormulaInvertible/Abstract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
import Preliminaries.SheavesOfModules.Quasicoherent
import SchemeTheory.Schemes.TopoiBridge.ClosedImmersion
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
import Preliminaries.Categories.Adjunction.ProjectionFormulaMapEquivalence

/-!
# The projection formula for an invertible second factor

Let $L \dashv R$ be an adjunction between $C$ and $D$, let $A$ and $B$ be bifunctors on $C$ and $D$,
and let $\alpha : L(A(M, H)) \to B(LM, LH)$ be a natural transformation.  The projection formula map
$A(RG, H) \to R(B(G, LH))$ is an isomorphism if $\alpha$ is one at $H$ and if $A(-, H)$ and
$B(-, LH)$ are equivalences.

## Main definitions

* `DCAG.ProjectionFormula.tensorRightOf`: the functor $A(-, H)$.

## Main results

* `DCAG.ProjectionFormula.isIso_adjunctionTensorMap`: the projection formula.

## References

* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace DCAG.ProjectionFormula

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C]

/-- The functor $M \mapsto A(M, H)$ for a bifunctor $A$ and a fixed object $H$. -/
def tensorRightOf (A : C × C ⥤ C) (H : C) : C ⥤ C where
  obj M := A.obj (M, H)
  map g := A.map (g ×ₘ 𝟙 H)
  map_id M := by simp
  map_comp g g' := by
    rw [← A.map_comp]
    congr 1
    exact Prod.ext rfl (by simp)

/-- The value of `tensorRightOf A H` at $M$ is $A(M, H)$. -/
@[simp]
lemma tensorRightOf_obj (A : C × C ⥤ C) (H M : C) :
    (tensorRightOf A H).obj M = A.obj (M, H) := rfl

/-- The value of `tensorRightOf A H` at a morphism $g$ is $A(g, 1_H)$. -/
@[simp]
lemma tensorRightOf_map (A : C × C ⥤ C) (H : C) {M N : C} (g : M ⟶ N) :
    (tensorRightOf A H).map g = A.map (g ×ₘ 𝟙 H) := rfl

/-- If $\alpha$ is an isomorphism at $(M, H)$ for every $M$, and if $A(-, H)$ and $B(-, LH)$ are
equivalences, then the projection formula map $A(RG, H) \to R(B(G, LH))$ is an isomorphism. -/
theorem isIso_adjunctionTensorMap {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B) (G : D) (H : C)
    [(tensorRightOf A H).IsEquivalence] [(tensorRightOf B (L.obj H)).IsEquivalence]
    (hα : ∀ M : C, IsIso (α.app (M, H))) :
    IsIso (adjunctionTensorMap adj A B α G H) :=
  adj.isIso_homEquiv_comp_map_counit (P := tensorRightOf A H) (P' := tensorRightOf B (L.obj H))
    (NatIso.ofComponents (fun M ↦ @asIso _ _ _ _ _ (hα M))
      fun g ↦ by simpa using α.naturality (g ×ₘ 𝟙 H))
    (.ofFullyFaithful _) (.ofFullyFaithful _) G

end DCAG.ProjectionFormula

end
