/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBridge/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Sheaves of graded algebras over a scheme

A quasi-coherent graded `𝒪_S`-algebra as in [Stacks, Tag 01NN]: a family of quasi-coherent
`𝒪_S`-modules indexed by the integers and zero in negative degrees, with a bilinear multiplication
which adds degrees and is associative, commutative and unital.

## Main definitions

* `SheafBilinearMap`: an `𝒪_S`-bilinear map of `𝒪_S`-modules, as bilinear maps on the sections over
  each open of `S` which commute with restriction.
* `SheafGradedAlgebra`: a commutative, nonnegatively graded, quasi-coherent `𝒪_S`-algebra, as a
  family of modules with a bilinear multiplication and a unit.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

variable {S : Scheme.{u}}

/-- An `𝒪_S`-bilinear map of `𝒪_S`-modules, as bilinear maps on the sections over each open of `S`
which commute with restriction. -/
structure SheafBilinearMap (M N P : S.Modules) where
  /-- The bilinear map on sections over an open. -/
  app (U : S.Opens) : Γ(M, U) →+ Γ(N, U) →+ Γ(P, U)
  /-- Linearity in the first variable. -/
  map_smul_left (U : S.Opens) (r : Γ(S, U)) (x : Γ(M, U)) (y : Γ(N, U)) :
    app U (r • x) y = r • app U x y
  /-- Linearity in the second variable. -/
  map_smul_right (U : S.Opens) (r : Γ(S, U)) (x : Γ(M, U)) (y : Γ(N, U)) :
    app U x (r • y) = r • app U x y
  /-- The bilinear map commutes with restriction. -/
  naturality {U V : S.Opens} (h : U ≤ V) (x : Γ(M, V)) (y : Γ(N, V)) :
    P.presheaf.map (homOfLE h).op (app V x y) =
      app U (M.presheaf.map (homOfLE h).op x) (N.presheaf.map (homOfLE h).op y)

/-- A commutative, nonnegatively graded, quasi-coherent `𝒪_S`-algebra, as a family of modules with a
bilinear multiplication and a unit. -/
@[stacks 01NN "the graded algebra"]
structure SheafGradedAlgebra (S : Scheme.{u}) where
  /-- The homogeneous piece in each degree. -/
  piece : ℤ → S.Modules
  /-- Multiplication of homogeneous local sections. -/
  mul (i j : ℤ) : SheafBilinearMap (piece i) (piece j) (piece (i + j))
  /-- The unit, as a restriction-compatible family of local sections of degree `0`. -/
  one (U : S.Opens) : Γ(piece 0, U)
  /-- The unit is compatible with restriction. -/
  one_res {U V : S.Opens} (h : U ≤ V) :
    (piece 0).presheaf.map (homOfLE h).op (one V) = one U
  /-- Multiplication is associative. -/
  mul_assoc (i j k : ℤ) (U : S.Opens) (a : Γ(piece i, U)) (b : Γ(piece j, U))
      (c : Γ(piece k, U)) :
    HEq ((mul (i + j) k).app U ((mul i j).app U a b) c)
      ((mul i (j + k)).app U a ((mul j k).app U b c))
  /-- The unit is a left identity. -/
  one_mul (i : ℤ) (U : S.Opens) (a : Γ(piece i, U)) :
    HEq ((mul 0 i).app U (one U) a) a
  /-- The unit is a right identity. -/
  mul_one (i : ℤ) (U : S.Opens) (a : Γ(piece i, U)) :
    HEq ((mul i 0).app U a (one U)) a
  /-- Multiplication is commutative. -/
  mul_comm (i j : ℤ) (U : S.Opens) (a : Γ(piece i, U)) (b : Γ(piece j, U)) :
    HEq ((mul i j).app U a b) ((mul j i).app U b a)
  /-- Negative homogeneous pieces vanish. -/
  negative_isZero (n : ℤ) (hn : n < 0) : IsZero (piece n)
  /-- Every homogeneous piece is quasi-coherent. -/
  isQuasicoherent (n : ℤ) : (piece n).IsQuasicoherent

namespace SheafGradedAlgebra

attribute [instance] isQuasicoherent

end SheafGradedAlgebra

end DCAG.AlgebraicGeometry.RelativeProjBridge

end
