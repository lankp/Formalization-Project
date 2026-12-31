/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QcqsOverAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction

/-!
# Morphisms of algebraic spaces with affine target

The source of a quasi-compact morphism to an affine algebraic space is quasi-compact, and the source
of a quasi-separated one is quasi-separated.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `X ⟶ Y` be quasi-compact and `Y` affine. Then `X` is quasi-compact. -/
theorem isQuasiCompactSpace_of_isQuasiCompact_hom_of_isAffineSpace {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsQuasiCompact B S hS f.hom) (hY : IsAffineSpace B S hS Y.1) :
    IsQuasiCompactSpace B S hS X.1 :=
  isQuasiCompactSpace_of_isQuasiCompact B S hS Y.2 hY.isQuasiCompactSpace f.hom hf


/-- Let `X ⟶ Y` be quasi-separated and `Y` affine. Then `X` is quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_of_isQuasiSeparated_hom_of_isAffineSpace
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1) : IsAbsolutelyQuasiSeparated B S hS X.1 :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS X.2
    (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hY) hf

/-- An affine étale chart is an affine algebraic space. -/
theorem isAffineSpace_chartSpace (Y : AlgebraicSpaces B S hS) (V : SmallEtale B S hS Y.1)
    (hV : IsAffineChart B S hS Y.1 V) : IsAffineSpace B S hS (chartSpace B S hS Y V).1 :=
  isAffineSpace_yoneda B S hS ((SmallEtale.toOver B S hS Y.1).obj V) hV

variable {X Y : AlgebraicSpaces B S hS}

/-- Let `X ⟶ Y` be quasi-separated and `V` an affine étale chart of `Y`. Then `V ×_Y X` is
quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_chartBaseChangeSpace (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1) (hV : IsAffineChart B S hS Y.1 V)
    (hf : IsQuasiSeparated B S hS f.hom) :
    IsAbsolutelyQuasiSeparated B S hS (chartBaseChangeSpace B S hS f V).1 :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated_hom_of_isAffineSpace B S hS
    (chartBaseChangeProjection B S hS f V)
    (isQuasiSeparated_chartBaseChangeProjection B S hS f V hf)
    (isAffineSpace_chartSpace B S hS Y V hV)

end AlgebraicGeometry.Space

end
