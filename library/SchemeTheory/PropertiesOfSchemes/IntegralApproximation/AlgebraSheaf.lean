/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IntegralApproximation/AlgebraSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Integral algebra sheaves

An algebra sheaf `A` over a scheme `X`, in the sense of
`DCAG.RelativeSpec.AlgebraSheaf`, is *integral* when its structural ring map
`Γ(X, U) → A(U)` is integral for every affine open `U` of `X`.  This is the hypothesis of
[Stacks, Tag 0817].

The file records the definition and the one elementary consequence of it that the approximation
theorem of tag 0817 uses: on an affine open, integral sections which are of finite type over the
structure sheaf are already module-finite.  That is the sectionwise form of [Stacks, Tag 02JJ],
and is what makes "finite type quasi-coherent subalgebra" and "finite quasi-coherent subalgebra"
the same condition for an integral algebra sheaf.

## Main definitions

* `DCAG.RelativeSpec.AlgebraSheaf.IsIntegral`: integrality of an algebra sheaf, tested on
  affine opens.

## Main results

* `DCAG.RelativeSpec.AlgebraSheaf.IsIntegral.finite_app_of_finiteType`: integral plus finite
  type implies finite, on the sections over an affine open.

## References

* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
* [Stacks Project, Tag 02JJ](https://stacks.math.columbia.edu/tag/02JJ)
-/

@[expose] public section

open AlgebraicGeometry Opposite

universe u

namespace DCAG.RelativeSpec.AlgebraSheaf

variable {X : Scheme.{u}}

/-- An algebra sheaf is *integral* when its structural ring map is integral on the sections over
every affine open. -/
def IsIntegral (A : AlgebraSheaf X) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U → RingHom.IsIntegral (A.hom.hom.app (op U)).hom

/-- On the sections over an affine open, an integral structural ring map which is of finite type
is module-finite.  This is [Stacks, Tag 02JJ] applied to the sections of an integral algebra
sheaf. -/
theorem IsIntegral.finite_app_of_finiteType {A : AlgebraSheaf X} (hA : A.IsIntegral)
    {U : X.Opens} (hU : IsAffineOpen U)
    (h : RingHom.FiniteType (A.hom.hom.app (op U)).hom) :
    RingHom.Finite (A.hom.hom.app (op U)).hom :=
  (hA U hU).to_finite h

end DCAG.RelativeSpec.AlgebraSheaf
