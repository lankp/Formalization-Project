/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiRestrictionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction

/-!
# The restriction to a scheme of a quasi-coherent module on the algebraic space it represents

## Main results

* `AlgebraicGeometry.Space.isQuasicoherent_representedZariskiRestriction`: the restriction of a
  quasi-coherent module on $h_U$ to the Zariski site of $U$ is quasi-coherent.

## References

* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of a quasi-coherent module on the algebraic space $h_U$ to the Zariski site of
the scheme $U$ is quasi-coherent. -/
theorem isQuasicoherent_representedZariskiRestriction (U : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hM : M.IsQuasicoherentOnSite) :
    SheafOfModules.IsQuasicoherent
      (representedZariskiRestriction B S hS U (isAlgebraicSpace_yoneda B S hS U) M) :=
  isQuasicoherent_restrictToChart B S hS (schemeSpace U) M hM (selfChart B S hS U)

end AlgebraicGeometry.Space
