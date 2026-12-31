/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartOpenRestrictionOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections

/-!
# Restriction of a quasi-coherent module to an open of an étale chart

Let $F$ be a quasi-coherent module on an algebraic space $X$, $A$ an étale chart of $X$ and $W
\subseteq A$ an open subscheme. The restriction of $F|_A$ to $W$ is $F|_W$, for $W$ as an étale
chart of $X$.

## Main results

* `AlgebraicGeometry.Space.nonempty_pullback_opens_restrictToChart`: the isomorphism $(F|_A)|_W
  \cong F|_W$.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

/-- For a quasi-coherent module $F$, an étale chart $A$ and an open $W \subseteq A$, the restriction
of $F|_A$ to $W$ is isomorphic to $F|_W$. -/
theorem nonempty_pullback_opens_restrictToChart
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) :
    Nonempty ((Scheme.Modules.pullback W.ι).obj (restrictToChart B S hS X.2 F A) ≅
      restrictToChart B S hS X.2 F ((chartOpens B S hS A).obj W)) := by
  obtain ⟨e⟩ := nonempty_pullback_restrictToChartScheme B S hS X F hF
    (chartOpensHom B S hS X A W)
  exact ⟨eqToIso (congrArg (fun N ↦ (Scheme.Modules.pullback W.ι).obj N)
      (restrictToChart_eq_restrictToChartScheme B S hS X.2 F A)) ≪≫ e ≪≫
    eqToIso (restrictToChart_eq_restrictToChartScheme B S hS X.2 F
      ((chartOpens B S hS A).obj W)).symm⟩

end AlgebraicGeometry.Space
