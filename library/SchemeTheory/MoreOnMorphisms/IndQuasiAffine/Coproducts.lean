/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/IndQuasiAffine/Coproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.IndQuasiAffine.Characterization
public import SchemeTheory.MorphismsOfSchemes.SigmaMap

/-!
# Disjoint unions of ind-quasi-affine morphisms

## Main results

* `AlgebraicGeometry.isIndQuasiAffineHom_sigmaMap`: a finite disjoint union of ind-quasi-affine
  morphisms is ind-quasi-affine.

## References

* [Stacks Project, Tag 0F1U](https://stacks.math.columbia.edu/tag/0F1U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry

/-- The morphism `∐ X ⟶ ∐ Y` induced by finitely many ind-quasi-affine morphisms `X j ⟶ Y j` is
ind-quasi-affine. -/
theorem isIndQuasiAffineHom_sigmaMap {ι : Type v} [Finite ι] {X Y : ι → Scheme.{u}}
    (g : ∀ j, X j ⟶ Y j) (hg : ∀ j, IsIndQuasiAffineHom (g j)) :
    IsIndQuasiAffineHom (Limits.Sigma.map g) :=
  IsZariskiLocalAtTarget.sigmaMap g hg

end AlgebraicGeometry
