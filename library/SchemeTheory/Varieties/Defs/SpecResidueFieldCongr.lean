/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/SpecResidueFieldCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Residue fields of points of the spectrum of a field

The residue field of a point of the spectrum of a field `k` is canonically isomorphic to `k`. This
isomorphism is compatible with the transport of residue fields along an equality of points.

## Main results

* `AlgebraicGeometry.spec_residueFieldEquiv_congr`: the canonical isomorphism $k ≅ κ(x)$ commutes
  with `AlgebraicGeometry.Scheme.residueFieldCongr`.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- For equal points `x` and `y` of the spectrum of a field `k`, the canonical isomorphism
$κ(x) ≅ κ(y)$ carries the image of each element of `k` in $κ(x)$ to its image in $κ(y)$. -/
lemma spec_residueFieldEquiv_congr (k : Type u) [Field k]
    (x y : Spec (.of k)) [x.asIdeal.IsPrime] [y.asIdeal.IsPrime] (h : x = y) (z : k) :
    (Scheme.residueFieldCongr h).hom
        ((Scheme.Spec.residueFieldIso (.of k) x).symm.commRingCatIsoToRingEquiv
          (x.asIdeal.algEquivResidueFieldOfField.toRingEquiv z)) =
      (Scheme.Spec.residueFieldIso (.of k) y).symm.commRingCatIsoToRingEquiv
        (y.asIdeal.algEquivResidueFieldOfField.toRingEquiv z) := by
  subst h
  rfl

end AlgebraicGeometry

end
