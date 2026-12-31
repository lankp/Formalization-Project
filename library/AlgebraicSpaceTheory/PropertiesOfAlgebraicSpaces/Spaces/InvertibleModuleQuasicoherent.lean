/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedInvertibleQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule

/-!
# Invertible modules on an algebraic space are quasi-coherent

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_of_isInvertibleModule`: an invertible module on an
  algebraic space is quasi-coherent.

## References

* [Stacks Project, Tag 0B8Q](https://stacks.math.columbia.edu/tag/0B8Q)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An invertible module on an algebraic space is quasi-coherent. -/
theorem isQuasicoherentOnSite_of_isInvertibleModule (Z : AlgebraicSpaces B S hS)
    (N : Modules.{u, u} B S hS Z.1 Z.2) (hN : IsInvertibleModule Z N) :
    N.IsQuasicoherentOnSite := isQuasicoherentOnSite_of_isInvertible B S hS Z N hN

end AlgebraicGeometry.Space
