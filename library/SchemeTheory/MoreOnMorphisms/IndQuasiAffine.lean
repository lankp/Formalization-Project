/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/IndQuasiAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# Ind-quasi-affine schemes and morphisms

A scheme is ind-quasi-affine if its quasi-compact open subschemes are quasi-affine.  A morphism is
ind-quasi-affine if the inverse images of the affine open subschemes are ind-quasi-affine.

## Main definitions

* `AlgebraicGeometry.IsIndQuasiAffine`: ind-quasi-affine schemes.
* `AlgebraicGeometry.IsIndQuasiAffineHom`: ind-quasi-affine morphisms.

## References

* [Stacks Project, Tag 0AP6](https://stacks.math.columbia.edu/tag/0AP6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme is ind-quasi-affine if each quasi-compact open subscheme is quasi-affine. -/
@[stacks 0AP6 "schemes"]
class IsIndQuasiAffine (X : Scheme.{u}) : Prop where
  /-- A quasi-compact open subscheme is quasi-affine. -/
  isQuasiAffine (U : X.Opens) (hU : IsCompact (U : Set X)) : U.toScheme.IsQuasiAffine

/-- A morphism of schemes is ind-quasi-affine if the inverse image of each affine open subscheme of
the target is ind-quasi-affine. -/
@[stacks 0AP6 "morphisms"]
class IsIndQuasiAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- The inverse image of an affine open subscheme is ind-quasi-affine. -/
  isIndQuasiAffine_preimage (U : Y.Opens) (hU : IsAffineOpen U) :
    IsIndQuasiAffine (f ⁻¹ᵁ U).toScheme

mk_iff_of_inductive_prop AlgebraicGeometry.IsIndQuasiAffineHom
  AlgebraicGeometry.isIndQuasiAffineHom_iff

end AlgebraicGeometry
