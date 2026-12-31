/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/DiagonalComplementClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations

/-!
# The complement of the diagonals as a subspace of a power

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.isOpenImmersion_diagonalComplementι` and
  `isClosedImmersion_diagonalComplementι`: for `U` étale and separated over `X`, the complement of
  the diagonals is open and closed in the `n`-fold fibre product of `U` over `X`.

## References

* [Stacks Project, Tag 0726](https://stacks.math.columbia.edu/tag/0726)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

namespace SpacesEtale

/-- The complement of the diagonals is open in the `n`-fold fibre product of `U` over `X`. -/
theorem isOpenImmersion_diagonalComplementι (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    IsOpenImmersion B S hS
      ((toSpaces B S hS X).map (diagonalComplementι B S hS X U n hsep)).hom :=
  (diagonalComplementSubspace B S hS X U n hsep).2.2

/-- The complement of the diagonals is closed in the `n`-fold fibre product of `U` over `X`. -/
theorem isClosedImmersion_diagonalComplementι (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    IsClosedImmersion B S hS
      ((toSpaces B S hS X).map (diagonalComplementι B S hS X U n hsep)).hom :=
  isClosedImmersion_of_isClosed_range_pointsMap B S hS _
    (isImmersion_of_isOpenImmersion B S hS
      (isOpenImmersion_diagonalComplementι B S hS X U n hsep))
    (range_pointsMap_diagonalComplementι B S hS X U n hsep ▸
      isClosed_diagonalComplementPoints B S hS X U n)

/-- If the `n`-fold fibre product of `U` over `X` is quasi-compact, then so is the complement of the
diagonals. -/
theorem isQuasiCompactSpace_diagonalComplement (U : SpacesEtale B S hS X) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom)
    (hqc : IsQuasiCompactSpace B S hS (underlying B S hS X (selfProd B S hS X U n)).1) :
    IsQuasiCompactSpace B S hS
      (underlying B S hS X (diagonalComplement B S hS X U n hsep)).1 :=
  isQuasiCompactSpace_of_isClosedImmersion B S hS hqc _
    (isClosedImmersion_diagonalComplementι B S hS X U n hsep)

end SpacesEtale

end AlgebraicGeometry.Space

end
