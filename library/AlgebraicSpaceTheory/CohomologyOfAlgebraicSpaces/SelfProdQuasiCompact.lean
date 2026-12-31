/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/SelfProdQuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.DiagonalComplementClosed
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdUnderlying

/-!
# Quasi-compact powers in the site of étale algebraic spaces over `X`

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.isQuasiCompactSpace_underlying_selfProd`: if `X` and `U ⟶ X`
  are quasi-compact, then so are the powers of `U` over `X`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

namespace SpacesEtale

/-- If `X` and `U ⟶ X` are quasi-compact, then the `n`-fold fibre product of `U` over `X` is
quasi-compact. -/
theorem isQuasiCompactSpace_underlying_selfProd (U : SpacesEtale B S hS X)
    (hX : IsQuasiCompactSpace B S hS X.1)
    (hU : IsQuasiCompact B S hS U.1.hom.hom) (n : ℕ) :
    IsQuasiCompactSpace B S hS (underlying B S hS X (selfProd B S hS X U n)).1 := by
  induction n with
  | zero =>
      have hlim : IsLimit (Fan.mk (∏ᶜ fun _ : Fin 0 ↦ U) (Pi.π fun _ : Fin 0 ↦ U)) :=
        productIsProduct _
      have hT : IsTerminal (selfProd B S hS X U 0) :=
        (isLimitEquivIsTerminalOfIsEmpty _ _) hlim
      refine IsQuasiCompactSpace.of_iso B S hS hX ?_
      exact ((ObjectProperty.ι (algebraicSpaceProperty B S hS)).mapIso
        ((toSpaces B S hS X).mapIso
          ((isTerminalFinal B S hS X).uniqueUpToIso hT)))
  | succ n ih =>
      have hqc := hU (underlying B S hS X (selfProd B S hS X U n)).1
        (underlying B S hS X (selfProd B S hS X U n)).2 ih
        (selfProd B S hS X U n).1.hom.hom
      refine IsQuasiCompactSpace.of_iso B S hS
        (IsQuasiCompactSpace.of_iso B S hS hqc
          (pullbackSymmetry (selfProd B S hS X U n).1.hom.hom U.1.hom.hom)) ?_
      refine (pullbackFiberProductIso B S hS U.1.hom
        (selfProd B S hS X U n).1.hom).symm ≪≫ ?_
      exact (ObjectProperty.ι (algebraicSpaceProperty B S hS)).mapIso
        (underlyingSelfProdSuccIso B S hS X U n).symm

/-- If `X` and the separated morphism `U ⟶ X` are quasi-compact, then the complement of the
diagonals in the `n`-fold fibre product of `U` over `X` is quasi-compact. -/
theorem isQuasiCompactSpace_underlying_diagonalComplement (U : SpacesEtale B S hS X)
    (hX : IsQuasiCompactSpace B S hS X.1)
    (hU : IsQuasiCompact B S hS U.1.hom.hom) (n : ℕ)
    (hsep : IsSeparated B S hS U.1.hom.hom) :
    IsQuasiCompactSpace B S hS
      (underlying B S hS X (diagonalComplement B S hS X U n hsep)).1 :=
  isQuasiCompactSpace_diagonalComplement B S hS X U n hsep
    (isQuasiCompactSpace_underlying_selfProd B S hS X U hX hU n)

end SpacesEtale

end AlgebraicGeometry.Space

end
