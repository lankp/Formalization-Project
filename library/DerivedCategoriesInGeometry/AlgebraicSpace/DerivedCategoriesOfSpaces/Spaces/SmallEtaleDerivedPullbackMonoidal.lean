/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
public import Preliminaries.Categories.Monoidal.OplaxOfAssociativity

/-!
# The derived pullback as a monoidal functor

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackMonoidal`: for a morphism `g : X' ⟶ X` of
  algebraic spaces, the functor `Lg^* : D(𝒪_X) ⥤ D(𝒪_{X'})` is monoidal, with the isomorphisms
  `Lg^*(K ⊗^L L) ≅ Lg^* K ⊗^L Lg^* L`.

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X X' : AlgebraicSpaces B S hS}

/-- The isomorphism `Lg^*(K ⊗^L L) ≅ Lg^* K ⊗^L Lg^* L` is natural in `K`. -/
theorem smallEtaleDerivedPullbackTensorIso_naturality_left (g : X' ⟶ X)
    {K K' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
    (f : K ⟶ K')
    (L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) ≫
        ((smallEtaleDerivedTensor B S hS X').map
            ((smallEtaleDerivedModulePullback B S hS g).map f)).app
          ((smallEtaleDerivedModulePullback B S hS g).obj L) =
      (smallEtaleDerivedModulePullback B S hS g).map
          (((smallEtaleDerivedTensor B S hS X).map f).app L) ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (K', L) := by
  simpa using ((smallEtaleDerivedPullbackTensorIso g).hom.naturality
    ((f, 𝟙 L) : ((K, L) : _ × _) ⟶ (K', L))).symm

/-- The isomorphism `Lg^*(K ⊗^L L) ≅ Lg^* K ⊗^L Lg^* L` is natural in `L`. -/
theorem smallEtaleDerivedPullbackTensorIso_naturality_right (g : X' ⟶ X)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    {L L' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
    (f : L ⟶ L') :
    (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) ≫
        ((smallEtaleDerivedTensor B S hS X').obj
            ((smallEtaleDerivedModulePullback B S hS g).obj K)).map
          ((smallEtaleDerivedModulePullback B S hS g).map f) =
      (smallEtaleDerivedModulePullback B S hS g).map
          (((smallEtaleDerivedTensor B S hS X).obj K).map f) ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L') := by
  simpa using ((smallEtaleDerivedPullbackTensorIso g).hom.naturality
    ((𝟙 K, f) : ((K, L) : _ × _) ⟶ (K, L'))).symm

/-- The oplax monoidal structure of `Lg^*` with the maps `Lg^*(K ⊗^L L) ⟶ Lg^* K ⊗^L Lg^* L`. -/
@[instance_reducible]
def smallEtaleDerivedPullbackOplaxMonoidal (g : X' ⟶ X) :
    @Functor.OplaxMonoidal
      (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) _
      (smallEtaleDerivedMonoidal X) (DerivedCategory (SheafOfModules.{u}
        (ringedToposStructureRingSheaf B S hS X'))) _ (smallEtaleDerivedMonoidal X')
      (smallEtaleDerivedModulePullback B S hS g) :=
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u}
    (ringedToposStructureRingSheaf B S hS X))) := smallEtaleDerivedMonoidal X
  letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u}
    (ringedToposStructureRingSheaf B S hS X'))) := smallEtaleDerivedMonoidal X'
  OplaxOfAssoc.oplaxMonoidal (smallEtaleDerivedModulePullback B S hS g)
    (fun K L => (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L))
    (fun f L => smallEtaleDerivedPullbackTensorIso_naturality_left g f L)
    (fun K f => smallEtaleDerivedPullbackTensorIso_naturality_right g K f)
    (fun A A' A'' => (smallEtaleDerivedPullbackTensorIso_associativity g A A' A'').symm)
    (smallEtaleDerivedModulePullbackUnitIso g)

/-- The unit map of `smallEtaleDerivedPullbackOplaxMonoidal` is an isomorphism. -/
theorem isIso_smallEtaleDerivedPullbackOplaxMonoidal_η (g : X' ⟶ X) :
    @IsIso _ _ _ _ (@Functor.OplaxMonoidal.η
      (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) _
      (smallEtaleDerivedMonoidal X) (DerivedCategory (SheafOfModules.{u}
        (ringedToposStructureRingSheaf B S hS X'))) _ (smallEtaleDerivedMonoidal X') _
      (smallEtaleDerivedPullbackOplaxMonoidal g)) :=
  let : MonoidalCategory (DerivedCategory (SheafOfModules.{u}
    (ringedToposStructureRingSheaf B S hS X))) := smallEtaleDerivedMonoidal X
  let : MonoidalCategory (DerivedCategory (SheafOfModules.{u}
    (ringedToposStructureRingSheaf B S hS X'))) := smallEtaleDerivedMonoidal X'
  OplaxOfAssoc.isIso_counit (smallEtaleDerivedModulePullback B S hS g)
    (fun K L => (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L))
    (smallEtaleDerivedModulePullbackUnitIso g)

/-- The monoidal structure of `Lg^* : D(𝒪_X) ⥤ D(𝒪_{X'})` with the isomorphisms `Lg^*(K ⊗^L L) ≅
Lg^* K ⊗^L Lg^* L`. -/
@[instance_reducible]
def smallEtaleDerivedPullbackMonoidal (g : X' ⟶ X) :
    @Functor.Monoidal
      (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) _
      (smallEtaleDerivedMonoidal X) (DerivedCategory (SheafOfModules.{u}
        (ringedToposStructureRingSheaf B S hS X'))) _ (smallEtaleDerivedMonoidal X')
      (smallEtaleDerivedModulePullback B S hS g) :=
  @Functor.Monoidal.ofOplaxMonoidal _ _ (smallEtaleDerivedMonoidal X) _ _
    (smallEtaleDerivedMonoidal X') (smallEtaleDerivedModulePullback B S hS g)
    (smallEtaleDerivedPullbackOplaxMonoidal g) (isIso_smallEtaleDerivedPullbackOplaxMonoidal_η g)
    (fun K L => inferInstanceAs (IsIso ((smallEtaleDerivedPullbackTensorIso g).hom.app (K, L))))

end AlgebraicGeometry.Space

end
