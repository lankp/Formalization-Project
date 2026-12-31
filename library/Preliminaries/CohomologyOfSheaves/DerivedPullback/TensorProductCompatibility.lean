/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/TensorProductCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.KFlat.TensorProduct
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace

/-!
# The pullback of a total tensor product of complexes

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`f^*(A ⊗ B) ≅ f^* A ⊗ f^* B` for sheaves of modules induces an isomorphism
`f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` for complexes of `O_Y`-modules, since `f^*` preserves
coproducts.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.comparisonAppIso`: the isomorphism for sheaves of modules.
* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso`: the isomorphism for
  complexes.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.kFlat_tensorComplex`: the total tensor product of two
  K-flat complexes is K-flat.

## References

* [Stacks Project, Tag 079R](https://stacks.math.columbia.edu/tag/079R)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules.Tensor
  (sheafTensor sheafTensor_uncurry_map sheafTensor_map_app sheafTensor_obj_map
    sheafTensor_additive sheafTensor_obj_additive hasMapBifunctor_sheafTensor)
open DCAG.SheafOfModules.KFlatPullback (kFlat_modulePullback)

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

noncomputable section

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf
  AlgebraicGeometry.SheafedSpace.sheaf structureSheafRing
attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

/-! ### The tensor product of K-flat complexes -/

section KFlat

variable (Y : RingedSpace.{u, u})

/-- The total tensor product of two K-flat complexes of `O_Y`-modules is K-flat. See
[Stacks, Tag 079R]. -/
theorem kFlat_tensorComplex (K L : CochainComplex
  (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K) (hL :
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y
      (((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨Y.presheaf, Y.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)).obj K).obj L) :=
  let := sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩
  let := sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩
  let := fun (left right : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) =>
    hasMapBifunctor_sheafTensor.{u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩ left right
  DCAG.SheafOfModules.kFlat_tensorComplex (R := ⟨Y.presheaf, Y.IsSheaf⟩) hK hL

end KFlat

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### Coproducts in a total complex -/

/-- The pullback `f^*` preserves colimits indexed by categories in `Type 0`. -/
lemma modulePullback_preservesColimitsOfSize_zero :
    PreservesColimitsOfSize.{0, 0} (DCAG.KFlat.modulePullback f) :=
  let := RingedSpaceModuleAdjunction.preservesColimits_modulePullback f
  preservesColimitsOfSize_shrink (RingedSpaceModuleAdjunction.modulePullback f)

/-- The pullback `f^*` preserves the coproducts in the total complex of a double complex. -/
lemma modulePullback_preservesAntidiagonalCoproducts (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⁻¹' {n}))
      (DCAG.KFlat.modulePullback f) :=
  let := modulePullback_preservesColimitsOfSize_zero f
  inferInstance

/-! ### The pullback of a total tensor product -/

open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback (Modules) in
/-- Let `ε : f^*(A ⊗ B) ≅ f^* A ⊗ f^* B` be isomorphisms natural in the `O_Y`-modules `A` and `B`.
This is the isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` that they induce, for complexes `K`
and `L`. -/
def pullbackTensorComplexIso
    (ε : ∀ A B : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y,
      (DCAG.KFlat.modulePullback f).obj
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨(Y).presheaf, (Y).IsSheaf⟩).obj A).obj B) ≅
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(X).presheaf, (X).IsSheaf⟩).obj
            ((DCAG.KFlat.modulePullback f).obj A)).obj
          ((DCAG.KFlat.modulePullback f).obj B))
    (hε₁ : ∀ {A A' : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y} (u : A ⟶ A') (B :
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y),
      (DCAG.KFlat.modulePullback f).map
            (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨(Y).presheaf, (Y).IsSheaf⟩).map u).app B) ≫ (ε A' B).hom =
        (ε A B).hom ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨(X).presheaf, (X).IsSheaf⟩).map
              ((DCAG.KFlat.modulePullback f).map u)).app
            ((DCAG.KFlat.modulePullback f).obj B))
    (hε₂ : ∀ (A : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) {B B' :
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y} (v : B ⟶ B'),
      (DCAG.KFlat.modulePullback f).map
            (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨(Y).presheaf, (Y).IsSheaf⟩).obj A).map v) ≫ (ε A B').hom =
        (ε A B).hom ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨(X).presheaf, (X).IsSheaf⟩).obj
              ((DCAG.KFlat.modulePullback f).obj A)).map
            ((DCAG.KFlat.modulePullback f).map v))
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    ((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨Y.presheaf, Y.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)).obj K).obj L) ≅
      ((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨X.presheaf, X.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨X.presheaf, X.IsSheaf⟩)).obj
          (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)).obj
        (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) := by
  letI : (Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} Y
  letI : (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} X
  letI := fun n : ℤ ↦ modulePullback_preservesAntidiagonalCoproducts f n
  letI : (show Modules Y ⥤ Modules X from DCAG.KFlat.modulePullback f).Additive :=
    DCAG.KFlat.modulePullback_additive f
  letI : (show Modules Y ⥤ Modules Y ⥤ Modules Y from
      sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).Additive :=
    sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩
  letI : ∀ A : Modules Y, ((show Modules Y ⥤ Modules Y ⥤ Modules Y from
      sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).Additive :=
    sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩
  letI : (show Modules X ⥤ Modules X ⥤ Modules X from
      sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).Additive :=
    sheafTensor_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩
  letI : ∀ A : Modules X, ((show Modules X ⥤ Modules X ⥤ Modules X from
      sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj A).Additive :=
    sheafTensor_obj_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩
  exact CategoryTheory.Functor.mapBifunctorTotalIso
    (sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
    (sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
    (DCAG.KFlat.modulePullback f) (DCAG.KFlat.modulePullback f) (DCAG.KFlat.modulePullback f) ε
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) hε₁ hε₂ K L

/-! ### The canonical isomorphism -/

section DegreewiseComparison

open scoped CategoryTheory.Prod


/-- The canonical isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B` for `O_Y`-modules `A` and `B`. See
[Stacks, Tag 01CD]. -/
def comparisonAppIso (A B : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)) :
    (DCAG.RingedSpace.pullbackFunctor f).obj
        (((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B) ≅
      ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj A)).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj B) :=
  letI := DCAG.RingedSpace.comparisonNatTrans_app_isIso f (A, B)
  asIso ((DCAG.RingedSpace.comparisonNatTrans f).app (A, B))

/-- The comparison `comparisonNatTrans` is natural in both variables. -/
private lemma comparisonAppIso_naturality_aux
    {A A' B B' : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)}
    (v : A ⟶ A') (w : B ⟶ B')
    {p : (DCAG.RingedSpace.pullbackFunctor f).obj A ⟶
      (DCAG.RingedSpace.pullbackFunctor f).obj A'}
    {q : (DCAG.RingedSpace.pullbackFunctor f).obj B ⟶
      (DCAG.RingedSpace.pullbackFunctor f).obj B'}
    (hp : (DCAG.RingedSpace.pullbackFunctor f).map v = p)
    (hq : (DCAG.RingedSpace.pullbackFunctor f).map w = q)
    {m : ((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B ⟶
      ((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A').obj B'}
    {m' : ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj A)).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj B) ⟶
      ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj A')).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj B')}
    (hm : (Functor.uncurry.obj (sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)).map
      (v ×ₘ w) = m)
    (hm' : (Functor.uncurry.obj (sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)).map
      (p ×ₘ q) = m') :
    (DCAG.RingedSpace.pullbackFunctor f).map m ≫ (comparisonAppIso f A' B').hom =
      (comparisonAppIso f A B).hom ≫ m' := by
  subst hp hq hm hm'
  exact (DCAG.RingedSpace.comparisonNatTrans f).naturality (v ×ₘ w)

/-- The degreewise comparison is natural in the first module variable: this is the naturality
square of `DCAG.RingedSpace.comparisonNatTrans` at a morphism `v ×ₘ 𝟙` of the product
category, with `f^*(𝟙 B)` normalised to `𝟙 (f^*B)`. -/
lemma comparisonAppIso_naturality_left
    {A A' : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)} (v : A ⟶ A')
    (B : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)) :
    (DCAG.RingedSpace.pullbackFunctor f).map
          (((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).map v).app B) ≫
        (comparisonAppIso f A' B).hom =
      (comparisonAppIso f A B).hom ≫
        ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).map
          ((DCAG.RingedSpace.pullbackFunctor f).map v)).app
          ((DCAG.RingedSpace.pullbackFunctor f).obj B) :=
  comparisonAppIso_naturality_aux f v (𝟙 B) rfl ((DCAG.RingedSpace.pullbackFunctor f).map_id B)
    ((sheafTensor_uncurry_map ⟨Y.presheaf, Y.IsSheaf⟩ v (𝟙 B)).trans
      (sheafTensor_map_app ⟨Y.presheaf, Y.IsSheaf⟩ v B).symm)
    ((sheafTensor_uncurry_map ⟨X.presheaf, X.IsSheaf⟩ ((DCAG.RingedSpace.pullbackFunctor f).map v)
      (𝟙 ((DCAG.RingedSpace.pullbackFunctor f).obj B))).trans
        (sheafTensor_map_app ⟨X.presheaf, X.IsSheaf⟩ ((DCAG.RingedSpace.pullbackFunctor f).map v)
          ((DCAG.RingedSpace.pullbackFunctor f).obj B)).symm)

/-- The degreewise comparison is natural in the second module variable. -/
lemma comparisonAppIso_naturality_right
    (A : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y))
    {B B' : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)} (w : B ⟶ B') :
    (DCAG.RingedSpace.pullbackFunctor f).map
          (((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).map w) ≫
        (comparisonAppIso f A B').hom =
      (comparisonAppIso f A B).hom ≫
        ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
          ((DCAG.RingedSpace.pullbackFunctor f).obj A)).map
          ((DCAG.RingedSpace.pullbackFunctor f).map w) :=
  comparisonAppIso_naturality_aux f (𝟙 A) w ((DCAG.RingedSpace.pullbackFunctor f).map_id A) rfl
    ((sheafTensor_uncurry_map ⟨Y.presheaf, Y.IsSheaf⟩ (𝟙 A) w).trans
      (sheafTensor_obj_map ⟨Y.presheaf, Y.IsSheaf⟩ A w).symm)
    ((sheafTensor_uncurry_map ⟨X.presheaf, X.IsSheaf⟩
      (𝟙 ((DCAG.RingedSpace.pullbackFunctor f).obj A))
      ((DCAG.RingedSpace.pullbackFunctor f).map w)).trans
        (sheafTensor_obj_map ⟨X.presheaf, X.IsSheaf⟩ ((DCAG.RingedSpace.pullbackFunctor f).obj A)
          ((DCAG.RingedSpace.pullbackFunctor f).map w)).symm)

/-- The canonical isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` for complexes `K` and `L` of
`O_Y`-modules. -/
def pullbackTensorComplexIsoOfIsIso (K L : CochainComplex
  (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    ((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨Y.presheaf, Y.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)).obj K).obj L) ≅
      ((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨X.presheaf, X.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨X.presheaf, X.IsSheaf⟩)).obj
          (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)).obj
        (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) :=
  pullbackTensorComplexIso f (comparisonAppIso f)
    (fun {_ _} v B ↦ comparisonAppIso_naturality_left f v B)
    (fun A {_ _} w ↦ comparisonAppIso_naturality_right f A w) K L

end DegreewiseComparison

end

end DCAG.Cohomology.DerivedPullbackTensor

end
