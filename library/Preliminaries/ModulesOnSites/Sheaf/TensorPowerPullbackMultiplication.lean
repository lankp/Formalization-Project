/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerPullbackMultiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerMapMultiplication
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerPullback
import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided

/-!
# Pullback respects the multiplication of tensor powers

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

open DCAG.RingedSpace DCAG.PullbackTensorCoherence

open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.TensorPowerPullback

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
  DCAG.PullbackTensorCoherence.braidedCategory

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The isomorphism `f^*(M ⊗ N) ≅ f^* M ⊗ f^* N`. -/
def pullbackTensorator (M N : SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).obj (M ⊗ N) ≅
      (pullbackFunctor f).obj M ⊗ (pullbackFunctor f).obj N :=
  asIso (pullbackTensorComparison f M N)

variable (L : SheafOfModules.{u} (structureRingSheaf Y))
  [DCAG.SheafOfModules.IsInvertible Y.presheaf (isSheafStructure Y) L]

/-- `pullbackTensorator` is natural in the first variable. -/
theorem isNaturalLeft_pullback :
    IsNaturalLeft Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) :=
  fun u ↦ pullbackTensorComparison_naturality_left f u

/-- `pullbackTensorator` is natural in the second variable. -/
theorem isNaturalRight_pullback :
    IsNaturalRight Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) :=
  fun v ↦ pullbackTensorComparison_naturality_right f v

/-- `pullbackTensorator` respects the associators. -/
theorem isAssociative_pullback :
    IsAssociative Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) :=
  fun A N P ↦ pullbackTensorComparison_associator f A N P

/-- `pullbackTensorator` respects the braidings. -/
theorem isSymmetric_pullback :
    IsSymmetric Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) :=
  fun A N ↦ pullbackTensorComparison_braiding f A N

/-- `pullbackTensorator` respects the left unitors. -/
theorem isLeftUnital_pullback :
    IsLeftUnital Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) (pullbackUnitSheafIso f) :=
  fun M ↦ pullbackTensorComparison_leftUnitor f M

/-- `pullbackTensorator` respects the right unitors. -/
theorem isRightUnital_pullback :
    IsRightUnital Y.presheaf (isSheafStructure Y) X.presheaf (isSheafStructure X)
      (pullbackFunctor f) (pullbackTensorator f) (pullbackUnitSheafIso f) := by
  intro M
  rw [tensorSheafMapIso_refl_left X.presheaf (isSheafStructure X)
      ((pullbackFunctor f).obj M) (pullbackUnitSheafIso f),
    ← DCAG.SheafOfModules.rightUnitor_eq_tensorSheafRightUnitor X.presheaf (isSheafStructure X),
    ← DCAG.SheafOfModules.rightUnitor_eq_tensorSheafRightUnitor Y.presheaf (isSheafStructure Y)]
  exact pullbackTensorComparison_rightUnitor f M

/-- The isomorphisms `f^*(L^{⊗ n}) ≅ (f^* L)^{⊗ n}` are multiplicative. -/
theorem pullbackIntPowIso_coherentMulIso (n m : ℤ) :
    (pullbackFunctor f).map
          (coherentMulIso Y.presheaf (isSheafStructure Y) L n m).hom ≫
        (pullbackIntPowIso f L (n + m)).hom =
      (pullbackTensorator f (tensorPower Y.presheaf (isSheafStructure Y) L n)
          (tensorPower Y.presheaf (isSheafStructure Y) L m)).hom ≫
        (tensorSheafMapIso X.presheaf (isSheafStructure X) (pullbackIntPowIso f L n)
          (pullbackIntPowIso f L m)).hom ≫
        (coherentMulIso X.presheaf (isSheafStructure X)
          ((pullbackFunctor f).obj L) n m).hom :=
  map_coherentMulIso_tensorPowerComparison Y.presheaf (isSheafStructure Y) X.presheaf
    (isSheafStructure X) (pullbackFunctor f) L (pullbackTensorator f)
    (pullbackUnitSheafIso f) (isLeftUnital_pullback f) (isRightUnital_pullback f)
    (isNaturalLeft_pullback f) (isNaturalRight_pullback f) (isAssociative_pullback f)
    (isSymmetric_pullback f) n m

end DCAG.TensorPowerPullback
