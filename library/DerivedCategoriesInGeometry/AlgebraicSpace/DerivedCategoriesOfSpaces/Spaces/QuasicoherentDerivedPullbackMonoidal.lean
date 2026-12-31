/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedPullbackMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
public import Preliminaries.Categories.Monoidal.OplaxOfAssociativity
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral

/-!
# The derived pullback as a monoidal functor on `D_QCoh`

Let `f : X ⟶ Y` be a morphism of algebraic spaces. The isomorphisms `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L
Lf^* L` are compatible with the associators, and make `Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)` a monoidal
functor. Since `Lf^* 𝒪_Y ≅ 𝒪_X`, the unit is determined by these isomorphisms.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedPullbackMonoidal`: the monoidal structure.

## Main results

* `AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison_associativity`: the
  compatibility on `D_QCoh`.

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace CategoryTheory

/-- The comparison of two tensor products with exchanged factors along a functor is natural in the
first variable. -/
theorem swapUncurry_naturality_left {C D : Type*} [Category C] [Category D] (T : C ⥤ C ⥤ C)
    (T' : D ⥤ D ⥤ D) (F : C ⥤ D)
    (α : (CategoryTheory.Prod.swap C C ⋙ Functor.uncurry.obj T) ⋙ F ⟶
      F.prod F ⋙ (CategoryTheory.Prod.swap D D ⋙ Functor.uncurry.obj T'))
    {K K' : C} (g : K ⟶ K') (L : C) :
    α.app (L, K) ≫ (T'.map (F.map g)).app (F.obj L) = F.map ((T.map g).app L) ≫ α.app (L, K') := by
  simpa using (α.naturality ((𝟙 L, g) : ((L, K) : C × C) ⟶ (L, K'))).symm

/-- The comparison of two tensor products with exchanged factors along a functor is natural in the
second variable. -/
theorem swapUncurry_naturality_right {C D : Type*} [Category C] [Category D] (T : C ⥤ C ⥤ C)
    (T' : D ⥤ D ⥤ D) (F : C ⥤ D)
    (α : (CategoryTheory.Prod.swap C C ⋙ Functor.uncurry.obj T) ⋙ F ⟶
      F.prod F ⋙ (CategoryTheory.Prod.swap D D ⋙ Functor.uncurry.obj T'))
    (K : C) {L L' : C} (g : L ⟶ L') :
    α.app (L, K) ≫ (T'.obj (F.obj K)).map (F.map g) = F.map ((T.obj K).map g) ≫ α.app (L', K) := by
  simpa using (α.naturality ((g, 𝟙 K) : ((L, K) : C × C) ⟶ (L', K))).symm

end CategoryTheory

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The map `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L` on `D_QCoh` is an isomorphism. -/
instance isIso_quasicoherentDerivedPullbackTensorComparison_app (f : X ⟶ Y)
    (P : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ×
      QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso ((quasicoherentDerivedPullbackTensorComparison f).app P) :=
  (ObjectProperty.isIso_hom_iff _).1
    (inferInstanceAs (IsIso ((smallEtaleDerivedPullbackTensorIso f).hom.app (P.2.obj, P.1.obj))))

/-- The maps `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L` on `D_QCoh(𝒪_Y)` are compatible with the
associators. -/
theorem quasicoherentDerivedPullbackTensorComparison_associativity (f : X ⟶ Y)
    (K L M : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    letI := quasicoherentDerivedMonoidal X
    letI := quasicoherentDerivedMonoidal Y
    (quasicoherentDerivedPullbackTensorComparison f).app (M, K ⊗ L) ≫
        (quasicoherentDerivedPullbackTensorComparison f).app (L, K) ▷
          (quasicoherentDerivedModulePullback f).obj M ≫
        (α_ ((quasicoherentDerivedModulePullback f).obj K)
          ((quasicoherentDerivedModulePullback f).obj L)
          ((quasicoherentDerivedModulePullback f).obj M)).hom =
      (quasicoherentDerivedModulePullback f).map (α_ K L M).hom ≫
        (quasicoherentDerivedPullbackTensorComparison f).app (L ⊗ M, K) ≫
          (quasicoherentDerivedModulePullback f).obj K ◁
            (quasicoherentDerivedPullbackTensorComparison f).app (M, L) := by
  let := quasicoherentDerivedMonoidal X
  let := quasicoherentDerivedMonoidal Y
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    quasicoherentDerivedMonoidal_associator_hom_hom]
  have hmap : ((quasicoherentDerivedModulePullback f).map (α_ K L M).hom).hom =
      (smallEtaleDerivedModulePullback B S hS f).map
        ((smallEtaleDerivedTensorProduct B S hS Y).associatorGeneral K.obj L.obj M.obj).hom :=
    congrArg (smallEtaleDerivedModulePullback B S hS f).map
      (quasicoherentDerivedMonoidal_associator_hom_hom Y K L M)
  rw [hmap]
  exact (smallEtaleDerivedPullbackTensorIso_associativity f K.obj L.obj M.obj).symm

/-- The isomorphism `Lf^* 𝒪_Y ≅ 𝒪_X` in `D_QCoh(𝒪_X)`. -/
def quasicoherentDerivedPullbackUnitIso (f : X ⟶ Y) :
    letI := quasicoherentDerivedMonoidal X
    letI := quasicoherentDerivedMonoidal Y
    (quasicoherentDerivedModulePullback f).obj (𝟙_ _) ≅ 𝟙_ _ :=
  ObjectProperty.isoMk _ (smallEtaleDerivedModulePullbackUnitIso f)

/-- The oplax monoidal structure of `Lf^*` on `D_QCoh` with the maps `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L
Lf^* L`. -/
@[instance_reducible]
def quasicoherentDerivedPullbackOplaxMonoidal (f : X ⟶ Y) :
    @Functor.OplaxMonoidal _ _ (quasicoherentDerivedMonoidal Y) _ _ (quasicoherentDerivedMonoidal X)
      (quasicoherentDerivedModulePullback f) :=
  letI := quasicoherentDerivedMonoidal X
  letI := quasicoherentDerivedMonoidal Y
  OplaxOfAssoc.oplaxMonoidal (quasicoherentDerivedModulePullback f)
    (fun K L => (quasicoherentDerivedPullbackTensorComparison f).app (L, K))
    (fun g L => CategoryTheory.swapUncurry_naturality_left _ _ _
      (quasicoherentDerivedPullbackTensorComparison f) g L)
    (fun K g => CategoryTheory.swapUncurry_naturality_right _ _ _
      (quasicoherentDerivedPullbackTensorComparison f) K g)
    (quasicoherentDerivedPullbackTensorComparison_associativity f)
    (quasicoherentDerivedPullbackUnitIso f)

/-- The unit map of `quasicoherentDerivedPullbackOplaxMonoidal` is an isomorphism. -/
theorem isIso_quasicoherentDerivedPullbackOplaxMonoidal_η (f : X ⟶ Y) :
    @IsIso _ _ _ _ (@Functor.OplaxMonoidal.η _ _ (quasicoherentDerivedMonoidal Y) _ _
      (quasicoherentDerivedMonoidal X) _ (quasicoherentDerivedPullbackOplaxMonoidal f)) :=
  let := quasicoherentDerivedMonoidal X
  let := quasicoherentDerivedMonoidal Y
  OplaxOfAssoc.isIso_counit (quasicoherentDerivedModulePullback f)
    (fun K L => (quasicoherentDerivedPullbackTensorComparison f).app (L, K))
    (quasicoherentDerivedPullbackUnitIso f)

/-- The monoidal structure of `Lf^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_X)` with the isomorphisms `Lf^*(K ⊗^L
L) ≅ Lf^* K ⊗^L Lf^* L`. -/
@[instance_reducible]
def quasicoherentDerivedPullbackMonoidal (f : X ⟶ Y) :
    @Functor.Monoidal _ _ (quasicoherentDerivedMonoidal Y) _ _ (quasicoherentDerivedMonoidal X)
      (quasicoherentDerivedModulePullback f) :=
  letI := quasicoherentDerivedMonoidal X
  letI := quasicoherentDerivedMonoidal Y
  letI := quasicoherentDerivedPullbackOplaxMonoidal f
  haveI := isIso_quasicoherentDerivedPullbackOplaxMonoidal_η f
  haveI : ∀ K L, IsIso (Functor.OplaxMonoidal.δ (quasicoherentDerivedModulePullback f) K L) :=
    fun K L => inferInstanceAs (IsIso ((quasicoherentDerivedPullbackTensorComparison f).app (L, K)))
  Functor.Monoidal.ofOplaxMonoidal _

/-- The tensor map of `quasicoherentDerivedPullbackMonoidal` is `Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L`.
-/
theorem quasicoherentDerivedPullbackMonoidal_δ (f : X ⟶ Y)
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    @Functor.OplaxMonoidal.δ _ _ (quasicoherentDerivedMonoidal Y) _ _
        (quasicoherentDerivedMonoidal X) _
        (quasicoherentDerivedPullbackMonoidal f).toOplaxMonoidal K L =
      (quasicoherentDerivedPullbackTensorComparison f).app (L, K) := by
  rfl

end AlgebraicGeometry.Space

end
