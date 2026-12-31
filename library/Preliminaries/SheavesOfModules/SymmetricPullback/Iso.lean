/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricPullback/Iso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.PullbackTensor.UniversalGradedAlgebra
public import Preliminaries.SheavesOfModules.SymmetricPullback.Commutes

/-!
# Inverse images of symmetric powers

## Main definitions

* `DCAG.RingedSpace.pullbackSymmetricPieceIso`: the isomorphism `f^*(Symⁿ F) ≅ Symⁿ(f^* F)`, for
  symmetric algebras given by their universal property.

## Main results

* `DCAG.RingedSpace.pullbackSymmetricPieceIso_generator`: in degree one, the isomorphism `f^*(Symⁿ
  F) ≅ Symⁿ(f^* F)` is compatible with the canonical morphisms of `f^* F`.
* `DCAG.RingedSpace.pullbackSymmetricPieceIso_mul`: the isomorphisms `f^*(Symⁿ F) ≅ Symⁿ(f^* F)` are
  compatible with products.
* `DCAG.RingedSpace.pullbackSymmetricPieceIso_one`: in degree zero, the isomorphism `f^*(Symⁿ F) ≅
  Symⁿ(f^* F)` sends `1` to `1`.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace PresheafOfModules Opposite
open scoped TensorProduct
universe u

namespace DCAG.RingedSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace RingedSpaceModuleAdjunction
open SheafOfModules.GradedAlgebra

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf Y)}
  {F : SheafOfModules.{u} (structureRingSheaf Y)}

variable {ι : F ⟶ A.piece 1}

variable {B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X)}
  {κ : (pullbackFunctor f).obj F ⟶ B.piece 1}

/-- The isomorphism `f^*(Symⁿ F) ≅ Symⁿ(f^* F)`, for symmetric algebras given by their universal
property. -/
@[stacks 01CI "symmetric algebra"]
noncomputable def pullbackSymmetricPieceIso (hA : IsSymmetricAlgebra A ι)
    (hB : IsSymmetricAlgebra B κ) (n : ℤ) :
    (pullbackFunctor f).obj (A.piece n) ≅ B.piece n :=
  (isSymmetricAlgebra_pullbackGradedAlgebra f hA).isUniversal.pieceIso hB.isUniversal n

/-- In degree one, the isomorphism `f^*(Symⁿ F) ≅ Symⁿ(f^* F)` is compatible with the canonical
morphisms of `f^* F`. -/
theorem pullbackSymmetricPieceIso_generator (hA : IsSymmetricAlgebra A ι)
    (hB : IsSymmetricAlgebra B κ) :
    pullbackGen f A ι ≫ (pullbackSymmetricPieceIso f hA hB 1).hom = κ :=
  (isSymmetricAlgebra_pullbackGradedAlgebra f hA).isUniversal.pieceIso_generator hB.isUniversal

/-- The isomorphisms `f^*(Symⁿ F) ≅ Symⁿ(f^* F)` are compatible with products. -/
theorem pullbackSymmetricPieceIso_mul (hA : IsSymmetricAlgebra A ι)
    (hB : IsSymmetricAlgebra B κ) (i j : ℤ) (U : (Opens X.carrier)ᵒᵖ)
    (x : ((pullbackFunctor f).obj (A.piece i)).val.obj U)
    (y : ((pullbackFunctor f).obj (A.piece j)).val.obj U) :
    (pullbackSymmetricPieceIso f hA hB (i + j)).hom.val.app U
        (((pullbackGradedAlgebra f A).mul i j).app U x y) =
      (B.mul i j).app U ((pullbackSymmetricPieceIso f hA hB i).hom.val.app U x)
        ((pullbackSymmetricPieceIso f hA hB j).hom.val.app U y) :=
  (isSymmetricAlgebra_pullbackGradedAlgebra f hA).isUniversal.pieceIso_mul hB.isUniversal
    i j U x y

/-- In degree zero, the isomorphism `f^*(Symⁿ F) ≅ Symⁿ(f^* F)` sends `1` to `1`. -/
theorem pullbackSymmetricPieceIso_one (hA : IsSymmetricAlgebra A ι)
    (hB : IsSymmetricAlgebra B κ) (U : (Opens X.carrier)ᵒᵖ) :
    (pullbackSymmetricPieceIso f hA hB 0).hom.val.app U
        ((pullbackGradedAlgebra f A).one.eval U) = B.one.eval U :=
  (isSymmetricAlgebra_pullbackGradedAlgebra f hA).isUniversal.pieceIso_one hB.isUniversal U

end DCAG.RingedSpace

end
