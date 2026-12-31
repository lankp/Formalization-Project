/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ProjectiveBundleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBundle.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing
public import SchemeTheory.ConstructionsOfSchemes.SymmetricPullback.Scheme

/-!
# Base change of a projective bundle

Let `g : X ⟶ Y` be a morphism of schemes and `E` a quasi-coherent module on `Y`. The projective
bundle `ℙ(g^* E)` is the pullback of `ℙ(E)` along `g`.

## Main definitions

* `symmetricSituationPullbackHom`: the isomorphism `g^* Sym(E) ≅ Sym(E')` of graded algebras, for
  `E' ≅ g^* E`.
* `projectiveBundleBaseChange`: the morphism `ℙ(E') ⟶ ℙ(E)` for `E' ≅ g^* E`.

## Main results

* `isPullback_projectiveBundleBaseChange`: for `E' ≅ g^* E`, `ℙ(E')` is the pullback of `ℙ(E)` along
  `g`.
* `isPullback_projectiveBundleToBase_baseChange`: for `E' ≅ g^* E`, `ℙ(E')` is the pullback of `g`
  and `ℙ(E) ⟶ Y`.

## References

* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.RelativeProj

variable {X Y : Scheme.{u}} (g : X ⟶ Y) (E : Y.Modules) [E.IsQuasicoherent]
  (E' : X.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The isomorphism `g^* Sym(E) ≅ Sym(E')` of graded algebras, for `E' ≅ g^* E`. -/
def symmetricSituationPullbackHom :
    SheafOfModules.GradedAlgebra.UnitalHom
      (DCAG.Conormal.gradedPullback g (symmetricSituationOfQuasicoherent Y E).algebra)
      (symmetricSituationOfQuasicoherent X E').algebra where
  app n := (symmetricSituationPullbackPieceIso g E E' hE n).hom
  map_mul i j U x y :=
    DCAG.RingedSpace.pullbackSymmetricPieceIso_mul g.toLRSHom.toShHom
      (SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra
        (Opens.grothendieckTopology ↥Y) E)
      (SheafOfModules.GradedAlgebra.isSymmetricAlgebra_ofIso hE.symm
        (SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra
          (Opens.grothendieckTopology ↥X) E')) i j U x y
  map_one U :=
    DCAG.RingedSpace.pullbackSymmetricPieceIso_one g.toLRSHom.toShHom
      (SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra
        (Opens.grothendieckTopology ↥Y) E)
      (SheafOfModules.GradedAlgebra.isSymmetricAlgebra_ofIso hE.symm
        (SheafOfModules.isSymmetricAlgebra_sheafifiedSymmetricAlgebra
          (Opens.grothendieckTopology ↥X) E')) U

/-- The homomorphism `symmetricSituationPullbackHom` is an isomorphism in every degree. -/
instance isIso_symmetricSituationPullbackHom_app (n : ℤ) :
    IsIso ((symmetricSituationPullbackHom g E E' hE).app n) :=
  (symmetricSituationPullbackPieceIso g E E' hE n).isIso_hom

/-- The morphism `ℙ(E') ⟶ ℙ(E)` for `E' ≅ g^* E`. -/
def projectiveBundleBaseChange : projectiveBundle X E' ⟶ projectiveBundle Y E :=
  Situation.relativeProjBaseChange
    (s := symmetricSituationOfQuasicoherent Y E) (s' := symmetricSituationOfQuasicoherent X E')
    g (symmetricSituationPullbackHom g E E' hE)
    (fun m ↦ isIso_symmetricSituationPullbackHom_app g E E' hE (m : ℤ))

/-- For `E' ≅ g^* E`, `ℙ(E')` is the pullback of `ℙ(E)` along `g`. -/
theorem isPullback_projectiveBundleBaseChange :
    IsPullback (projectiveBundleBaseChange g E E' hE) (projectiveBundleToBase X E')
      (projectiveBundleToBase Y E) g :=
  Situation.isPullback_relativeProjBaseChange
    (s := symmetricSituationOfQuasicoherent Y E) (s' := symmetricSituationOfQuasicoherent X E')
    g (symmetricSituationPullbackHom g E E' hE)
    (fun m ↦ isIso_symmetricSituationPullbackHom_app g E E' hE (m : ℤ))

/-- The morphism `ℙ(E') ⟶ ℙ(E)` is a morphism over `g`. -/
theorem projectiveBundleBaseChange_comp_projectiveBundleToBase :
    projectiveBundleBaseChange g E E' hE ≫ projectiveBundleToBase Y E =
      projectiveBundleToBase X E' ≫ g :=
  (isPullback_projectiveBundleBaseChange g E E' hE).w

/-- For `E' ≅ g^* E`, `ℙ(E')` is the pullback of `g` and `ℙ(E) ⟶ Y`. -/
theorem isPullback_projectiveBundleToBase_baseChange :
    IsPullback (projectiveBundleToBase X E') (projectiveBundleBaseChange g E E' hE) g
      (projectiveBundleToBase Y E) :=
  (isPullback_projectiveBundleBaseChange g E E' hE).flip

end DCAG.RelativeProj

end
