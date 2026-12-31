/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensor/PullbackAlgebraMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import SchemeTheory.Divisors.RelativeProjFlat.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import SchemeTheory.ConstructionsOfSchemes.ProjMapCard.Multiplication
public import SchemeTheory.ConstructionsOfSchemes.TwistDataConstruction.Absolute
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerInteger
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import Mathlib.CategoryTheory.Category.Basic
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Integer
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique

/-!
# Functoriality of the pullback of a sheaf of graded algebras

## Main definitions

* `DCAG.RingedSpace.pullbackGradedAlgebraMap`: the homomorphism `f^*A ⟶ f^*B` of sheaves of graded
  algebras given by a homomorphism `A ⟶ B`.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite

universe u

namespace DCAG.RingedSpace

open RingedSpaceModuleAdjunction SheafOfModules.GradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  {A B D : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)}

/-- The pullback `f^*A ⟶ f^*B` of a homomorphism `A ⟶ B` of sheaves of graded algebras. -/
def pullbackGradedAlgebraMap (φ : A ⟶ B) :
    pullbackGradedAlgebra f A ⟶ pullbackGradedAlgebra f B where
  app n := (pullbackFunctor f).map (φ.app n)
  map_mul i j U x y := by
    obtain ⟨U⟩ := U
    refine pullbackBilinear_ext f
      (bilinPostcomp ((pullbackGradedAlgebra f A).mul i j)
        ((pullbackFunctor f).map (φ.app (i + j))))
      ((((pullbackGradedAlgebra f B).mul i j).compLeft
          ((pullbackFunctor f).map (φ.app i)).val).compRight
        ((pullbackFunctor f).map (φ.app j)).val) (fun V a b ↦ ?_) U x y
    change Hom.app ((pullbackFunctor f).map (φ.app (i + j))).val (op ((opensMap f).obj V))
        (((pullbackGradedAlgebra f A).mul i j).app (op ((opensMap f).obj V))
          (pullbackUnit f (A.piece i) (op V) a) (pullbackUnit f (A.piece j) (op V) b)) =
      ((pullbackGradedAlgebra f B).mul i j).app (op ((opensMap f).obj V))
        (Hom.app ((pullbackFunctor f).map (φ.app i)).val (op ((opensMap f).obj V))
          (pullbackUnit f (A.piece i) (op V) a))
        (Hom.app ((pullbackFunctor f).map (φ.app j)).val (op ((opensMap f).obj V))
          (pullbackUnit f (A.piece j) (op V) b))
    rw [pullbackGradedAlgebra_mul_pullbackUnit]
    refine (pullbackUnit_naturality f (φ.app (i + j)) (op V) _).trans ?_
    refine Eq.trans ?_ (congrArg₂ (fun p q ↦ ((pullbackGradedAlgebra f B).mul i j).app
      (op ((opensMap f).obj V)) p q) (pullbackUnit_naturality f (φ.app i) (op V) a).symm
      (pullbackUnit_naturality f (φ.app j) (op V) b).symm)
    refine Eq.trans ?_ (pullbackGradedAlgebra_mul_pullbackUnit f B i j V _ _).symm
    exact congrArg (pullbackUnit f (B.piece (i + j)) (op V)) (φ.map_mul i j (op V) a b)

/-- The component of `f^*φ` in degree `n` is the pullback of the component of `φ`. -/
@[simp] theorem pullbackGradedAlgebraMap_app (φ : A ⟶ B) (n : ℤ) :
    (pullbackGradedAlgebraMap f φ).app n = (pullbackFunctor f).map (φ.app n) := rfl

end DCAG.RingedSpace
