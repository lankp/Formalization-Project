/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ExternalTensorPullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.ConstructionsOfSchemes.SegreProdIso.Main
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible

/-!
# Pullback of an external tensor product

Let `p : P ⟶ S`, `q : Q ⟶ S` be morphisms of schemes and `j : X ⟶ P`, `j' : X ⟶ Q` morphisms that
agree over `S`. The pullback of `ℱ ⊠ 𝒢` along `(j, j') : X ⟶ P ×_S Q` is `j^* ℱ ⊗ j'^* 𝒢`.

## Main definitions

* `DCAG.ExternalTensorPullback.schemePullbackTensorIso`: the isomorphism `g^* (𝒜 ⊗ ℬ) ≅ g^* 𝒜 ⊗ g^*
  ℬ`.
* `DCAG.ExternalTensorPullback.externalTensorProductPullbackLiftIso`: the isomorphism `(j, j')^* (ℱ
  ⊠ 𝒢) ≅ j^* ℱ ⊗ j'^* 𝒢`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AmpleProjectiveImmersion

namespace DCAG.ExternalTensorPullback

universe u

/-- The isomorphism `g^* (𝒜 ⊗ ℬ) ≅ g^* 𝒜 ⊗ g^* ℬ`. -/
def schemePullbackTensorIso {X Y : Scheme.{u}} (g : X ⟶ Y) (A B : Y.Modules) :
    (Scheme.Modules.pullback g).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (A)).obj (B))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.pullback g).obj A))).obj (((Scheme.Modules.pullback g).obj B))) :=
  @asIso _ _ _ _ (DCAG.RingedSpace.comparison g.toLRSHom.toShHom A B)
    (DCAG.RingedSpace.comparison_isIso g.toLRSHom.toShHom A B)

/-- The isomorphism `𝒜 ⊗ ℬ ≅ 𝒜' ⊗ ℬ'` of two isomorphisms `𝒜 ≅ 𝒜'` and `ℬ ≅ ℬ'`. -/
def tensorSheafMapIso {X : Scheme.{u}} {A A' B B' : X.Modules} (eA : A ≅ A') (eB : B ≅ B') :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (A)).obj (B)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (A')).obj (B')) :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).mapIso eA).app B ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj A').mapIso eB

/-- For `g ≫ h = k`, the isomorphism `g^* h^* ℳ ≅ k^* ℳ`. -/
def pullbackCompCongrIso {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) {k : X ⟶ Z}
    (hk : g ≫ h = k) (M : Z.Modules) :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj M) ≅
      (Scheme.Modules.pullback k).obj M :=
  (Scheme.Modules.pullbackComp g h).app M ≪≫ (Scheme.Modules.pullbackCongr hk).app M

/-- For morphisms `j : X ⟶ P` and `j' : X ⟶ Q` that agree over `S`, the isomorphism `(j, j')^* (ℱ ⊠
𝒢) ≅ j^* ℱ ⊗ j'^* 𝒢`. -/
def externalTensorProductPullbackLiftIso {X S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (j : X ⟶ P) (j' : X ⟶ Q) (hcomm : j ≫ p = j' ≫ q) (F : P.Modules) (G : Q.Modules) :
    (Scheme.Modules.pullback (pullback.lift j j' hcomm)).obj (externalTensorProduct p q F G) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.pullback j).obj F))).obj (((Scheme.Modules.pullback j').obj G))) :=
  schemePullbackTensorIso (pullback.lift j j' hcomm) _ _ ≪≫
    tensorSheafMapIso
      (pullbackCompCongrIso (pullback.lift j j' hcomm) (pullback.fst p q)
        (pullback.lift_fst j j' hcomm) F)
      (pullbackCompCongrIso (pullback.lift j j' hcomm) (pullback.snd p q)
        (pullback.lift_snd j j' hcomm) G)

end DCAG.ExternalTensorPullback
