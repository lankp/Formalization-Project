/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ThetaMultiplicative/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic
public import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Pointwise
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The twist comparison preserves the canonical product and unit

For a homomorphism `ψ : 𝒜 →+*ᵍ ℬ` of nonnegatively graded rings,
`DCAG.AlgebraicGeometry.ProjTwistCompare.twistPushforwardMap` is the adjoint form of the
comparison `θ` of Tag 01MY: a morphism `𝒪_{Proj 𝒜}(n) ⟶ mapHom_* (𝒪_{Proj ℬ}(n)|_{U(ψ)})`, given
pointwise by the fibre comparison `DCAG.AlgebraicGeometry.ProjTwistCompare.twistFibreMap`, a ring
homomorphism between localizations. We show that it carries the canonical product
`DCAG.AlgebraicGeometry.RelativeProjTwists.absoluteTwistProduct` and the unit section
`DCAG.AlgebraicGeometry.RelativeProjTwists.absoluteTwistUnit` of the twists on `Proj 𝒜` to those
on `Proj ℬ`, as equalities of sections.

## Main results

* `DCAG.AlgebraicGeometry.ThetaMultiplicative.absoluteTwistUnit_apply`: the value of the unit
  section at every point is `1`.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.ProjTwistTheta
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

/-! ### The unit section, pointwise -/

omit [SetLike σ A] [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- The fraction `1 / 1` in `LocalizedModule P A` is the unit of the localization. -/
@[ega "0 1.2.2" "i_A^S preserves 1"]
public theorem localizedModule_mk_one_one (P : Submonoid A) :
    (LocalizedModule.mk (1 : A) (1 : P) : LocalizedModule P A) = 1 := by
  change Localization.mk (1 : A) (1 : P) = 1
  exact Localization.mk_one

/-- The value of the unit section of the degree-zero twist at every point is `1`. -/
public theorem absoluteTwistUnit_apply (V : Opens (ProjectiveSpectrum.top 𝒜)) (y : V) :
    (absoluteTwistUnit 𝒜 V).1 y = 1 :=
  (degreeSection_apply 𝒜 0 ⟨1, SetLike.one_mem_graded 𝒜⟩ ⟨y.1, trivial⟩).trans
    (localizedModule_mk_one_one _)

end DCAG.AlgebraicGeometry.ThetaMultiplicative

end
