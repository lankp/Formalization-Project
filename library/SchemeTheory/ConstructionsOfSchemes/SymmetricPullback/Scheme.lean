/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricPullback/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import Preliminaries.SheavesOfModules.SymmetricPullback.Iso
public import SchemeTheory.ConstructionsOfSchemes.SymmetricFree.Presentation

/-!
# The symmetric powers of a pullback

For a morphism of schemes `g : X ⟶ Y` and a module `E` on `Y`, the symmetric powers of
`g^*E` are the pullbacks of those of `E`.

## Main definitions

* `DCAG.SymmetricAlgebra.pullbackSheafifiedPieceIsoOfIso`: `g^*Symⁿ(E) ≅ Symⁿ(E')`, for a module
  `E'` with an isomorphism `E' ≅ g^*E`.
* `DCAG.RelativeProj.symmetricSituationPullbackPieceIso`: the same for the graded algebra of the
  projective bundle of a quasi-coherent module.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite SheafOfModules
universe u

namespace DCAG.SymmetricAlgebra

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The isomorphism `g^*Symⁿ(E) ≅ Symⁿ(E')` for a module `E'` with an isomorphism `E' ≅ g^*E`. -/
noncomputable def pullbackSheafifiedPieceIsoOfIso (E : Y.Modules) (E' : X.Modules)
    (hE : E' ≅ (Scheme.Modules.pullback g).obj E) (n : ℤ) :
    (Scheme.Modules.pullback g).obj
        ((sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥Y) E).piece n) ≅
      (sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥X) E').piece n :=
  DCAG.RingedSpace.pullbackSymmetricPieceIso g.toLRSHom.toShHom
    (isSymmetricAlgebra_sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥Y) E)
    (GradedAlgebra.isSymmetricAlgebra_ofIso hE.symm
      (isSymmetricAlgebra_sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥X) E')) n

/-- In degree one, `pullbackSheafifiedPieceIsoOfIso` is the inverse of the given isomorphism
`E' ≅ g^*E`. -/
theorem pullbackSheafifiedPieceIsoOfIso_generator (E : Y.Modules) (E' : X.Modules)
    (hE : E' ≅ (Scheme.Modules.pullback g).obj E) :
    DCAG.RingedSpace.pullbackGen g.toLRSHom.toShHom
        (sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥Y) E)
        (sheafifiedSymmetricGenerator (Opens.grothendieckTopology ↥Y) E) ≫
      (pullbackSheafifiedPieceIsoOfIso g E E' hE 1).hom =
      hE.inv ≫ sheafifiedSymmetricGenerator (Opens.grothendieckTopology ↥X) E' :=
  DCAG.RingedSpace.pullbackSymmetricPieceIso_generator _ _ _

end DCAG.SymmetricAlgebra

namespace DCAG.RelativeProj

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

/-- The homogeneous pieces of the graded algebra of the projective bundle of `E'` are the pullbacks
of those of `E`, for `E' ≅ g^*E`. -/
@[ega "II 4.1.3" "(E)"]
noncomputable def symmetricSituationPullbackPieceIso (E : Y.Modules) [E.IsQuasicoherent]
    (E' : X.Modules) [E'.IsQuasicoherent]
    (hE : E' ≅ (Scheme.Modules.pullback g).obj E) (n : ℤ) :
    (Scheme.Modules.pullback g).obj
        ((symmetricSituationOfQuasicoherent Y E).algebra.piece n) ≅
      (symmetricSituationOfQuasicoherent X E').algebra.piece n :=
  DCAG.SymmetricAlgebra.pullbackSheafifiedPieceIsoOfIso g E E' hE n

end DCAG.RelativeProj
