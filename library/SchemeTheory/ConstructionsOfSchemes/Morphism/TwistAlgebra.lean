/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/TwistAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjMapCard.Multiplication
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import SchemeTheory.ConstructionsOfSchemes.Morphism.TwistMulLeg
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The map `θ` of `ℤ`-graded algebras attached to a homomorphism of graded algebras

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras, with open
`U(ψ) ⊆ Proj_S(B)` and morphism `r_ψ : U(ψ) ⟶ Proj_S(A)` over `S`. This file defines the map of
`ℤ`-graded `𝒪_{U(ψ)}`-algebras

`θ : r_ψ^*(⨁_{d ∈ ℤ} 𝒪_{Proj_S(A)}(d)) ⟶ ⨁_{d ∈ ℤ} 𝒪_{U(ψ)}(d)`

and proves that the triple `(U(ψ), r_ψ, θ)` is characterised by agreeing, over every affine open
`W` of the base, with the triple attached to the induced homomorphism `Γ(W, A) ⟶ Γ(W, B)` of graded
rings.

Here `⨁_{d ∈ ℤ} 𝒪_{Proj_S(A)}(d)` is the glued graded algebra
`DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra A |>.algebra`, and the source
and target of `θ` are its inverse images `pullbackGradedAlgebra r_ψ (twistAlgebra A)` and
`pullbackGradedAlgebra ι (twistAlgebra B)` (`DCAG.RingedSpace.pullbackGradedAlgebra`).

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjMapTwist.comparison_comp_mulSheaf_pullbackGradedAlgebra` and
  `mulSheaf_pullbackGradedAlgebra_eq_pbMul`: the product of a pulled-back graded algebra is the
  pulled-back product.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NM](https://stacks.math.columbia.edu/tag/01NM)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.RingedSpace PresheafOfModules RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ProjMapCard
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.ProjTwistTheta
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.RelativeProjMap
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.RelativeProjMapTwist

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}}

/-! ### The product of a pulled-back graded algebra -/

variable {X Y : Scheme.{u}}

/-- The comparison `f^*A_i ⊗ f^*A_j ≅ f^*(A_i ⊗ A_j)` followed by the morphism-level product of
`f^*A` is the inverse image of the morphism-level product of `A`. -/
public theorem comparison_comp_mulSheaf_pullbackGradedAlgebra (f : X ⟶ Y)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y.toRingedSpace)) (i j : ℤ) :
    (DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).hom.app
          (A.piece i, A.piece j) ≫
        SheafOfModules.GradedAlgebra.mulSheaf
          (DCAG.RingedSpace.pullbackGradedAlgebra f.toLRSHom.toShHom A) i j =
      (Scheme.Modules.pullback f).map (SheafOfModules.GradedAlgebra.mulSheaf A i j) := by
  refine pullbackTensor_hom_ext f.toLRSHom.toShHom (A.piece i) (A.piece j) _ _ fun V a b => ?_
  refine Eq.trans
    (congrArg
      (Hom.app (SheafOfModules.GradedAlgebra.mulSheaf
        (DCAG.RingedSpace.pullbackGradedAlgebra f.toLRSHom.toShHom A) i j).val
        (op ((opensMap f.toLRSHom.toShHom).obj V)))
      (comparison_pullbackUnit_tensorSheafUnit f.toLRSHom.toShHom
        (A.piece i) (A.piece j) V a b)) ?_
  refine Eq.trans
    (SheafOfModules.GradedAlgebra.mulSheaf_unit
      (DCAG.RingedSpace.pullbackGradedAlgebra f.toLRSHom.toShHom A) i j
      (op ((opensMap f.toLRSHom.toShHom).obj V))
      (pullbackUnit f.toLRSHom.toShHom (A.piece i) (op V) a)
      (pullbackUnit f.toLRSHom.toShHom (A.piece j) (op V) b)) ?_
  refine Eq.trans
    (DCAG.RingedSpace.pullbackGradedAlgebra_mul_pullbackUnit
      f.toLRSHom.toShHom A i j V a b) ?_
  refine Eq.trans
    (congrArg (pullbackUnit f.toLRSHom.toShHom (A.piece (i + j)) (op V))
      (SheafOfModules.GradedAlgebra.mulSheaf_unit A i j (op V) a b).symm) ?_
  exact (pullbackUnit_naturality f.toLRSHom.toShHom
    (SheafOfModules.GradedAlgebra.mulSheaf A i j) (op V)
    (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
        Y.toRingedSpace.sheaf).unit.app
      (PresheafOfModules.tensorObj (O := (Y.toRingedSpace).presheaf)
        ((A.piece i)).val ((A.piece j)).val)) (op V) (a ⊗ₜ b))).symm

/-- The product of `f^*A` is the inverse image of the product of `A`, in the form
`DCAG.AlgebraicGeometry.TwistMulLeg.pbMul` of the product of `A`. -/
public theorem mulSheaf_pullbackGradedAlgebra_eq_pbMul (f : X ⟶ Y)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y.toRingedSpace)) (i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf
        (DCAG.RingedSpace.pullbackGradedAlgebra f.toLRSHom.toShHom A) i j =
      TwistMulLeg.pbMul f (SheafOfModules.GradedAlgebra.mulSheaf A i j) :=
  (Iso.cancel_iso_hom_left ((DCAG.PullbackTensorIso.pullbackTensorIso f.toLRSHom.toShHom).app
      (A.piece i, A.piece j)) _ _).mp
    ((comparison_comp_mulSheaf_pullbackGradedAlgebra f A i j).trans
      (TwistMulLeg.comparison_comp_pbMul f (SheafOfModules.GradedAlgebra.mulSheaf A i j)).symm)

end DCAG.AlgebraicGeometry.RelativeProjMapTwist

end
