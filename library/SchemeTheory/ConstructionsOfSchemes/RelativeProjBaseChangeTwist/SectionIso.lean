/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBaseChangeTwist/SectionIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Preliminaries.SheavesOnSpaces.ChartTransNonNested.Glue
public import Preliminaries.SheavesOnSpaces.SchemeModuleGlue.Chart
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj
public import SchemeTheory.ConstructionsOfSchemes.IsIsoRestrict
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.MapDomain
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.Iso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjLeftGradedTensorGlueHom
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartHypothesisBaseChange
public import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartTranspose
public import SchemeTheory.ConstructionsOfSchemes.TwistDataConstruction.Absolute
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
public import SchemeTheory.Divisors.AwayBaseChange
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly

/-!
# The homomorphism of graded rings of sections of a base change

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `g : S' ⟶ S` a morphism and `U`,
`U' ⊆ g⁻¹(U)` affine opens. The homomorphism `𝒜(U) ⟶ (g^*𝒜)(U')` sends a section to the restriction
of its inverse image.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.sectionBaseChange_of`: this statement for
  homogeneous sections.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.ProjPresentation

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist

variable {S S' : Scheme.{u}} (A : SheafGradedAlgebra S) (g : S' ⟶ S)

/-- The homomorphism `𝒜(U) ⟶ (g^*𝒜)(U')` sends a section of degree `k` to the restriction to `U'` of
its inverse image. -/
theorem sectionBaseChange_of (U : S.AffineZariskiSite) (U' : S'.AffineZariskiSite)
    (h : U'.toOpens ≤ g ⁻¹ᵁ U.toOpens) (k : ℕ) (a : A.sectionPieces U.toOpens k) :
    sectionBaseChange A g U U' h (DirectSum.of (A.sectionPieces U.toOpens) k a) =
      DirectSum.of ((A.pullback g).sectionPieces U'.toOpens) k
        (Scheme.Modules.pullbackSection g (A.piece (k : ℤ)) U.toOpens U'.toOpens h a) := by
  have e1 := situationSectionRingEquiv_of (algebra A) (isCommutative A)
    (vanishesInNegativeDegrees A) A.isQuasicoherent U.toOpens k a
  have e2 := DCAG.RelativeProj.Situation.sectionRingBaseChange_of (s := situation A)
    (s' := situation (A.pullback g)) g (pullbackHom A g) U.toOpens U'.toOpens h k a
  have e3 := situationSectionRingEquiv_symm_of (algebra (A.pullback g))
    (isCommutative (A.pullback g)) (vanishesInNegativeDegrees (A.pullback g))
    (A.pullback g).isQuasicoherent U'.toOpens k
    (Scheme.Modules.pullbackSection g (A.piece (k : ℤ)) U.toOpens U'.toOpens h a)
  exact (congrArg (situationSectionRingEquiv (algebra (A.pullback g))
    (isCommutative (A.pullback g)) (vanishesInNegativeDegrees (A.pullback g))
    (A.pullback g).isQuasicoherent U'.toOpens).symm
      ((congrArg (DCAG.RelativeProj.Situation.sectionRingBaseChange (s := situation A)
        (s' := situation (A.pullback g)) g (pullbackHom A g) U.toOpens U'.toOpens h) e1).trans
        e2)).trans e3

end DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist

end
