/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistRigidity/Pointwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic

/-!
# Pointwise arithmetic of the twists on an absolute `Proj`

Arithmetic in one local ring of `Proj S`, the pointwise formula for the canonical product of two
local sections of the twists, and the restrictions to an open of the global sections of the
twists attached to homogeneous elements.

## Main results

* `DCAG.AlgebraicGeometry.TwistRigidity.absoluteTwistProduct_apply`: the value of
  `DCAG.AlgebraicGeometry.RelativeProjTwists.absoluteTwistProduct` at a point is the product
  of the two local values.
* `DCAG.AlgebraicGeometry.TwistRigidity.twist_val_congr`: equal sections of a twist have equal
  values at every point.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjTwists
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.TwistRigidity

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### The canonical product of two local sections of the twists -/

variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The value at a point of the canonical product of two local sections of the absolute twists
is the product of the two local values. -/
public theorem absoluteTwistProduct_apply (i j : ℤ) (V : (AlgebraicGeometry.Proj 𝒜).Opens)
    (a : (twistingSheaf 𝒜 i).val.obj (op V)) (b : (twistingSheaf 𝒜 j).val.obj (op V)) (x : V) :
    (absoluteTwistProduct 𝒜 i j V a b).1 x = a.1 x * b.1 x :=
  DCAG.AlgebraicGeometry.TwistTensor.twistMultiplicationMap_tmul 𝒜 i j V a b x

/-- Two equal sections of a twist have equal values at every point. -/
public theorem twist_val_congr {n : ℤ} {V : Opens (ProjectiveSpectrum.top 𝒜)}
    {s s' : (twistingSheaf 𝒜 n).val.obj (op V)} (h : s = s') (y : V) : s.1 y = s'.1 y := by
  rw [h]

end DCAG.AlgebraicGeometry.TwistRigidity

end
