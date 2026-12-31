/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/PushforwardAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal

/-!
# The direct image of the structure sheaf along an affine morphism

## Main results

* `DCAG.Modules.isQuasicoherent_pushforwardStructureSheaf`: for an affine morphism `f : X ⟶ S`, the
  module `f_* 𝒪_X` is quasi-coherent.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Modules

/-- The direct image of the structure sheaf along an affine morphism is quasi-coherent. -/
instance isQuasicoherent_pushforwardStructureSheaf {P Z : Scheme.{u}} (q : P ⟶ Z)
    [IsAffineHom q] : (DCAG.Morphisms.pushforwardStructureSheaf q).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom q _

end DCAG.Modules
