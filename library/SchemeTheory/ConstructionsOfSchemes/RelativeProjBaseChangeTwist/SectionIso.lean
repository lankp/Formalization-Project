/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBaseChangeTwist/SectionIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.Iso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartBaseChange
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Comparison
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.Divisors.AwayBaseChange
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.MapDomain
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartTranspose
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart
public import Preliminaries.SheavesOnSpaces.SchemeModuleGlue.Chart
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj
public import Preliminaries.SheavesOnSpaces.ChartTransNonNested.Glue
public import SchemeTheory.ConstructionsOfSchemes.TwistUnique.Basic
public import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistDataConstruction.Absolute
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartHypothesisBaseChange

/-!
# The graded ring map of sections of a base change, and its twist comparisons

For a quasi-coherent graded `𝒪_S`-algebra `A`, a morphism `g : S' ⟶ S` and affine opens
`U' ⊆ g⁻¹U`, `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.sectionBaseChange` is the graded
ring map `Γ(U, A) ⟶ Γ(U', g^*A)`. This file computes it on homogeneous sections and proves that
Tag 01MY's comparison maps on the twists of `Proj` along it are isomorphisms.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjBaseChangeTwist.sectionBaseChange_of`: a homogeneous
  section goes to the restriction of its pullback.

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

/-- **The graded ring map of sections on a homogeneous section**: a section of `A` of degree `k`
over `U` goes to the restriction to `U'` of its pullback, in degree `k`. -/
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
