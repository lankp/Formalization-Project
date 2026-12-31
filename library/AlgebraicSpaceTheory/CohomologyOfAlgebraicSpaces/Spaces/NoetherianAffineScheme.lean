/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperGlobalFunctionsFiniteOverAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import Mathlib.LinearAlgebra.Matrix.Rank
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
import Mathlib.CategoryTheory.Sites.SheafHom
import SchemeTheory.CohomologyOfSchemes.Coherent.AffineDiagonal
import SchemeTheory.Descent.LocalProperties.Noetherian

/-!
# Noetherian affine schemes as algebraic spaces

## References

* [Stacks Project, Tag 04ZL](https://stacks.math.columbia.edu/tag/04ZL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {W : AlgebraicSpaces B S hS} {T : BigFppfOver B S hS} (q : W ⟶ schemeSpace T)

variable [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]

/-- A Noetherian affine scheme is a Noetherian algebraic space. -/
theorem isNoetherian_yoneda_of_isAffine
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    IsNoetherian B S hS (yoneda.obj T) :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS T inferInstance,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj T)
      ⟨T, inferInstance, ⟨Functor.RepresentableBy.yoneda T⟩⟩,
    (exists_atlas_iff_of_representable B S hS (yoneda.obj T)
      (fun X : Scheme.{u} ↦ IsLocallyNoetherian X) T (Iso.refl _)).2
      (isLocallyNoetherian_of_affine_cover
        (S := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top ((BigFppfOver.toScheme B S hS).obj T)⟩)
        (by simp) fun _ ↦ inferInstance)⟩

end AlgebraicGeometry.Space
