/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ThetaMultiplicative/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Values of products and of the unit section of the twists

On `Proj 𝒜`, the products of local sections of the twists commute at every point, and the unit
section of `𝒪(0)` has the value `1` at every point.

## Main results

* `absoluteTwistProduct_apply_comm`: the products `a * b` and `b * a` of local sections of two
  twists have the same value at every point.
* `absoluteTwistUnit_apply`: the unit section of `𝒪(0)` has the value `1` at every point.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjTwists
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.ThetaMultiplicative

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### Products and the unit at points -/

/-- The products `a * b` and `b * a` of local sections of two twists have the same value at every
point. -/
theorem absoluteTwistProduct_apply_comm (i j : ℤ)
    (V : (AlgebraicGeometry.Proj 𝒜).Opens) (a : (twistingSheaf 𝒜 i).val.obj (op V))
    (b : (twistingSheaf 𝒜 j).val.obj (op V)) (x : V) :
    (absoluteTwistProduct 𝒜 i j V a b).1 x = (absoluteTwistProduct 𝒜 j i V b a).1 x :=
  ((TwistRigidity.absoluteTwistProduct_apply 𝒜 i j V a b x).trans (mul_comm (a.1 x) (b.1 x))).trans
    (TwistRigidity.absoluteTwistProduct_apply 𝒜 j i V b a x).symm

omit [SetLike σ A] [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The fraction `1 / 1` is the unit of the localization. -/
@[ega "0 1.2.2" "i_A^S preserves 1"]
theorem localizedModule_mk_one_one (P : Submonoid A) :
    (LocalizedModule.mk (1 : A) (1 : P) : LocalizedModule P A) = 1 := by
  change Localization.mk (1 : A) (1 : P) = 1
  exact Localization.mk_one

/-- The unit section of `𝒪(0)` has the value `1` at every point. -/
theorem absoluteTwistUnit_apply (V : Opens (ProjectiveSpectrum.top 𝒜)) (y : V) :
    (absoluteTwistUnit 𝒜 V).1 y = 1 :=
  (degreeSection_apply 𝒜 0 ⟨1, SetLike.one_mem_graded 𝒜⟩ ⟨y.1, trivial⟩).trans
    (localizedModule_mk_one_one _)

end DCAG.AlgebraicGeometry.ThetaMultiplicative

end
