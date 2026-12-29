/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ThetaMultiplicative/Pointwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Criterion

/-!
# Multiplicativity and the fixing hypothesis from a pointwise description

Let `α` be a family of endomorphisms of the twists `𝒪(n)` on an absolute `Proj` which acts on
sections by applying, at each point, one ring homomorphism of the fibre there, the same in every
degree and over every open. Then `α` satisfies
`DCAG.AlgebraicGeometry.TwistRigidity.IsMultiplicative`, and it fixes the homogeneous global
sections as soon as its fibre homomorphisms fix the constant fractions `c / 1`. These are the two
hypotheses of `DCAG.AlgebraicGeometry.TwistRigidity.eq_id` and of its relative form
`DCAG.AlgebraicGeometry.RelativeTwistRigidity.eq_id_res`.

## Main results

* `DCAG.AlgebraicGeometry.ThetaMultiplicative.absoluteTwistProduct_apply_comm`: the canonical
  product of two local sections of the twists is commutative on values.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.TwistRigidity

namespace DCAG.AlgebraicGeometry.ThetaMultiplicative

universe u w u' w'

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### Commutativity of the canonical product, on values -/

/-- The canonical product of two local sections of the twists is commutative on values: the
products `a * b` and `b * a`, sections of the twists indexed by `i + j` and by `j + i`, have the
same value at every point. -/
public theorem absoluteTwistProduct_apply_comm (i j : ℤ)
    (V : (AlgebraicGeometry.Proj 𝒜).Opens) (a : (twistingSheaf 𝒜 i).val.obj (op V))
    (b : (twistingSheaf 𝒜 j).val.obj (op V)) (x : V) :
    (absoluteTwistProduct 𝒜 i j V a b).1 x = (absoluteTwistProduct 𝒜 j i V b a).1 x :=
  ((absoluteTwistProduct_apply 𝒜 i j V a b x).trans (mul_comm (a.1 x) (b.1 x))).trans
    (absoluteTwistProduct_apply 𝒜 j i V b a x).symm

end DCAG.AlgebraicGeometry.ThetaMultiplicative

end
