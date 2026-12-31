/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageAlgebraChartSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Sections of a direct image algebra over an étale chart

## Main definitions

* `AlgebraicGeometry.Space.pushforwardAlgebraSectionsIso`: for $f \colon Y \to X$ representable and
  an étale chart $V$ of $X$, the isomorphism $(f_*\mathcal O_Y)(V) \cong \Gamma(Y \times_X V,
  \mathcal O)$.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For a representable morphism $f \colon Y \to X$ and an étale chart $V$ of $X$, the isomorphism
$(f_*\mathcal O_Y)(V) \cong \Gamma(Y \times_X V, \mathcal O)$ ([Stacks, Tag 03G8]). -/
noncomputable def pushforwardAlgebraSectionsIso {X : AlgebraicSpaces B S hS} (Y : Over X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom) (V : SmallEtale B S hS X.1) :
    (pushforwardAlgebra B S hS Y).right.obj.obj (op V) ≅
      Γ(chartScheme ((smallBaseChange B S hS Y.hom hY).obj V), ⊤) :=
  let := (smallBaseChange_isMorphismOfSites B S hS Y.hom hY).toIsContinuous
  (sheafToPresheaf (SmallEtale.topology B S hS X.1) CommRingCat.{u} ⋙
      (evaluation (SmallEtale B S hS X.1)ᵒᵖ CommRingCat.{u}).obj (op V)).mapIso
    ((smallEtaleRingedToposHomRepresentableRingIso B S hS Y.hom hY).app
      (smallEtaleRingedTopos B S hS Y.left).O)

end AlgebraicGeometry.Space
