/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComparisonAssociator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.BifunctorComparisonAssocModels
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatTripleDescent
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparisonBraiding
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula

/-!
# The isomorphism of derived pullback and tensor product is compatible with the associators

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is compatible with the associators of the derived tensor
products on `Y` and on `X`. For K-flat complexes this follows from the same statement for
`f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.complexAssociatorPair`: the associator of total tensor
  products of complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.comparisonPair`: the isomorphism `K ⊗^L L ≅ Tot(K ⊗ L)` for
  K-flat complexes.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso_associator_pair`: the statement
  for complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_associator_app_of_kFlat`: the
  statement for K-flat complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_associator`: the statement.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  TopologicalSpace
open DCAG.SheafOfModules.KFlatPullback (kFlat_modulePullback)
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.SheafOfModules.DerivedMonoidal

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

section Pinned

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory

attribute [local implicit_reducible]
  DCAG.KFlat.modulePullback CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf
  TopCat.Sheaf TopCat.Presheaf.IsSheaf DCAG.SheafOfModules.Tensor.ringSheaf

/-- A functor preserves the composite of three morphisms. -/
private lemma map_comp₃ {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B B' E : C} (a : A ⟶ B) (b : B ⟶ B') (c : B' ⟶ E) :
    F.map (a ≫ b ≫ c) = F.map a ≫ F.map b ≫ F.map c := by
  rw [F.map_comp, F.map_comp]

/-! ### The total tensor product of a morphism and an identity -/

section TotalComplexMaps

variable (Z : RingedSpace.{u, u})

/-- The morphism `Tot(K ⊗ L) ⟶ Tot(K' ⊗ L)` given by a morphism of complexes `K ⟶ K'`. -/
def totalComplexMapRight
    {A A' : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (a : A ⟶ A')
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (totalComplexPair
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (A, B) ⟶
      (totalComplexPair
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (A', B) :=
  (totalComplexPair
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).map (a ×ₘ 𝟙 B)

/-- The morphism `Tot(K ⊗ L) ⟶ Tot(K ⊗ L')` given by a morphism of complexes `L ⟶ L'`. -/
def totalComplexMapLeft
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    {B B' : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (b : B ⟶ B') :
    (totalComplexPair
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (A, B) ⟶
      (totalComplexPair
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (A, B') :=
  (totalComplexPair
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).map (𝟙 A ×ₘ b)

/-- The morphism `totalComplexMapRight` is the right whiskering of the monoidal category of
complexes. -/
theorem totalComplexMapRight_eq_whiskerRight
    {A A' : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (a : A ⟶ A')
    (B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    totalComplexMapRight Z a B = a ▷ B :=
  HomologicalComplex.hom_ext _ _ fun n ↦
    (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n)
        (totalComplexPair_map
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) a (𝟙 B))).trans
      (HomologicalComplex.Monoidal.whiskerRight_f a B n).symm

/-- `DCAG.Cohomology.DerivedPullbackTensor.totalComplexMapLeft` is the left whiskering of the
monoidal structure on complexes; the companion of `totalComplexMapRight_eq_whiskerRight`. -/
theorem totalComplexMapLeft_eq_whiskerLeft
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    {B B' : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (b : B ⟶ B') :
    totalComplexMapLeft Z A b = A ◁ b :=
  HomologicalComplex.hom_ext _ _ fun n ↦
    (congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n)
        (totalComplexPair_map
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) (𝟙 A) b)).trans
      (HomologicalComplex.Monoidal.whiskerLeft_f A b n).symm

/-- The associator `Tot(Tot(K ⊗ L) ⊗ M) ⟶ Tot(K ⊗ Tot(L ⊗ M))` of total tensor products of
complexes. -/
def complexAssociatorPair
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj
        ((totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (K, L), M) ⟶
      (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj
        (K, (totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (L, M)) :=
  (α_ K L M).hom

/-- The total tensor product of two K-flat complexes is K-flat. -/
theorem kFlat_totalComplexPair
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z
      ((totalComplexPair
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (K, L)) :=
  kFlat_tensorComplex Z K L hK hL

end TotalComplexMaps

/-! ### The derived tensor product and its associator on one ringed space -/

section Comparison

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The derived tensor product of a morphism with an identity in the second variable is the right
whiskering. -/
theorem uncurry_derivedTensor_map_id_right
    {G H : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (u : G ⟶ H)
    (W : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)) :
    (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
        (u ×ₘ 𝟙 W) =
      canonicalWhiskerRight Z.sheaf u W :=
  DCAG.Cohomology.DerivedProjectionFormula.uncurry_map_id_right
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf) u W

/-- The derived tensor product of a morphism with an identity in the first variable is the left
whiskering. -/
theorem uncurry_derivedTensor_map_id_left
    (G : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
    {H W : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (v : H ⟶ W) :
    (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
        (𝟙 G ×ₘ v) =
      canonicalWhiskerLeft Z.sheaf G v :=
  DCAG.Cohomology.DerivedProjectionFormula.uncurry_map_id_left
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf) G v

/-- The associator of the derived tensor product is natural in the three objects. -/
theorem canonicalAssociatorHom_naturality
    {G G' G'' H H' H'' :
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (u : G ⟶ H) (v : G' ⟶ H') (w : G'' ⟶ H'') :
    (Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
        ((Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
            (u ×ₘ v) ×ₘ w) ≫
        canonicalAssociatorHom Z.sheaf H H' H'' =
      canonicalAssociatorHom Z.sheaf G G' G'' ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
            (u ×ₘ (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
                (v ×ₘ w)) :=
  letI := canonicalDerivedMonoidal Z.sheaf
  MonoidalCategory.associator_naturality u v w

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` is natural in the complex `K`. -/
theorem derivedToTensorNatTrans_naturality_right
    {A A' B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (a : A ⟶ A') :
    (Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
        (DerivedCategory.Q.map a ×ₘ 𝟙 (DerivedCategory.Q.obj B)) ≫
        (derivedToTensorNatTrans Z).app (A', B) =
      (derivedToTensorNatTrans Z).app (A, B) ≫
        DerivedCategory.Q.map (totalComplexMapRight Z a B) :=
  (congrArg
        (fun t ↦ (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
            (DerivedCategory.Q.map a ×ₘ t) ≫ (derivedToTensorNatTrans Z).app (A', B))
        (DerivedCategory.Q.map_id B)).symm.trans
    ((derivedToTensorNatTrans Z).naturality (a ×ₘ 𝟙 B))

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` is natural in the complex `L`. -/
theorem derivedToTensorNatTrans_naturality_left
    {A B B' : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (b : B ⟶ B') :
    (Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
        (𝟙 (DerivedCategory.Q.obj A) ×ₘ DerivedCategory.Q.map b) ≫
        (derivedToTensorNatTrans Z).app (A, B') =
      (derivedToTensorNatTrans Z).app (A, B) ≫
        DerivedCategory.Q.map (totalComplexMapLeft Z A b) :=
  (congrArg
        (fun t ↦ (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
            (t ×ₘ DerivedCategory.Q.map b) ≫ (derivedToTensorNatTrans Z).app (A, B'))
        (DerivedCategory.Q.map_id A)).symm.trans
    ((derivedToTensorNatTrans Z).naturality (𝟙 A ×ₘ b))

/-- The canonical morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` for K-flat complexes `K` and `L`. -/
def comparisonPair
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).obj
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ⟶
      DerivedCategory.Q.obj
        ((totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (K, L)) :=
  canonicalComparisonHom Z.sheaf K L hK hL

/-- `DCAG.Cohomology.DerivedPullbackTensor.comparisonPair` is the component at `(K, L)` of the
natural map `K ⊗^L L ⟶ Tot(K ⊗ L)`. -/
theorem comparisonPair_eq_app
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    comparisonPair Z K L hK hL = (derivedToTensorNatTrans Z).app (K, L) :=
  (derivedToTensorNatTrans_app_eq_canonicalComparisonHom Z K L hK hL).symm

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` is an isomorphism for K-flat complexes `K` and `L`. -/
theorem isIso_comparisonPair
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    IsIso (comparisonPair Z K L hK hL) :=
  isIso_canonicalComparisonHom Z K L hK hL

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` for K-flat complexes is natural in `K`. -/
theorem comparisonPair_naturality_right
    {A A' B : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (a : A ⟶ A')
    (hA : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z A)
    (hA' : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z A')
    (hB : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z B) :
    (Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
        (DerivedCategory.Q.map a ×ₘ 𝟙 (DerivedCategory.Q.obj B)) ≫
        comparisonPair Z A' B hA' hB =
      comparisonPair Z A B hA hB ≫
        DerivedCategory.Q.map (totalComplexMapRight Z a B) := by
  rw [comparisonPair_eq_app, comparisonPair_eq_app]
  exact derivedToTensorNatTrans_naturality_right Z a

/-- The morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` for K-flat complexes is natural in `L`. -/
theorem comparisonPair_naturality_left
    {A B B' : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ}
    (b : B ⟶ B')
    (hA : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z A)
    (hB : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z B)
    (hB' : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z B') :
    (Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
        (𝟙 (DerivedCategory.Q.obj A) ×ₘ DerivedCategory.Q.map b) ≫
        comparisonPair Z A B' hA hB' =
      comparisonPair Z A B hA hB ≫
        DerivedCategory.Q.map (totalComplexMapLeft Z A b) := by
  rw [comparisonPair_eq_app, comparisonPair_eq_app]
  exact derivedToTensorNatTrans_naturality_left Z b

/-- For K-flat complexes, the morphisms `K ⊗^L L ⟶ Tot(K ⊗ L)` are compatible with the associators
of the derived and of the total tensor product. -/
theorem canonicalComparison_associator_uncurried
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z M) :
    (Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
          (comparisonPair Z K L hK hL ×ₘ 𝟙 (DerivedCategory.Q.obj M)) ≫
        comparisonPair Z
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (K, L)) M
            (kFlat_totalComplexPair Z K L hK hL) hM ≫
          DerivedCategory.Q.map (complexAssociatorPair Z K L M) =
      canonicalAssociatorHom Z.sheaf (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
          (DerivedCategory.Q.obj M) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map
            (𝟙 (DerivedCategory.Q.obj K) ×ₘ comparisonPair Z L M hL hM) ≫
          comparisonPair Z K
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (L, M)) hK
            (kFlat_totalComplexPair Z L M hL hM) := by
  have h := canonicalComparison_associator Z.sheaf K L M hK hL hM
  rw [uncurry_derivedTensor_map_id_right, uncurry_derivedTensor_map_id_left]
  exact h

end Comparison

/-! ### The isomorphism with total tensor products and the associator -/

section Complexes

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The morphism `f^* Tot(K ⊗ L) ⟶ Tot(f^* K ⊗ f^* L)` is compatible with the associators. -/
theorem pullbackTensorComplexIso_associator_hom
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexMuHom f (K ⊗ L) M ≫
        pullbackTensorComplexMuHom f K L ▷ (pullbackComplex f).obj M ≫
          (α_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
            ((pullbackComplex f).obj M)).hom =
      (pullbackComplex f).map (α_ K L M).hom ≫
        pullbackTensorComplexMuHom f K (L ⊗ M) ≫
          (pullbackComplex f).obj K ◁ pullbackTensorComplexMuHom f L M := by
  have h := pullbackTensorComplexIso_associator f K L M
  have hu : pullbackTensorComplexMuHom f K L ▷ (pullbackComplex f).obj M ≫
      pullbackTensorComplexMu f K L ▷ (pullbackComplex f).obj M = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, pullbackTensorComplexMuHom_comp_mu,
      MonoidalCategory.id_whiskerRight]
  have hv : pullbackTensorComplexMuHom f (K ⊗ L) M ≫ pullbackTensorComplexMu f (K ⊗ L) M = 𝟙 _ :=
    pullbackTensorComplexMuHom_comp_mu f (K ⊗ L) M
  have hq : (pullbackComplex f).obj K ◁ pullbackTensorComplexMu f L M ≫
      (pullbackComplex f).obj K ◁ pullbackTensorComplexMuHom f L M = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, mu_comp_pullbackTensorComplexMuHom,
      MonoidalCategory.whiskerLeft_id]
  have hr : pullbackTensorComplexMu f K (L ⊗ M) ≫ pullbackTensorComplexMuHom f K (L ⊗ M) = 𝟙 _ :=
    mu_comp_pullbackTensorComplexMuHom f K (L ⊗ M)
  have h₂ : pullbackTensorComplexMu f K L ▷ (pullbackComplex f).obj M ≫
        pullbackTensorComplexMu f (K ⊗ L) M ≫
          (pullbackComplex f).map (α_ K L M).hom ≫
            pullbackTensorComplexMuHom f K (L ⊗ M) ≫
              (pullbackComplex f).obj K ◁ pullbackTensorComplexMuHom f L M =
      (α_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
        ((pullbackComplex f).obj M)).hom := by
    rw [reassoc_of% h, reassoc_of% hr, hq, Category.comp_id]
  rw [← h₂, reassoc_of% hu, reassoc_of% hv]

/-- The left-hand side of `pullbackTensorComplexIso_associator_pair`, in the monoidal category of
complexes. -/
theorem pullbackTensorComplexIso_associator_lhs
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackTensorComplexNatIso f).hom.app
          ((totalComplexPair
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L), M) ≫
        totalComplexMapRight X ((pullbackTensorComplexNatIso f).hom.app (K, L))
            ((pullbackComplex f).obj M) ≫
          complexAssociatorPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
            ((pullbackComplex f).obj M) =
      pullbackTensorComplexMuHom f (K ⊗ L) M ≫
        pullbackTensorComplexMuHom f K L ▷ (pullbackComplex f).obj M ≫
          (α_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
            ((pullbackComplex f).obj M)).hom := by
  exact congrArg (fun z ↦ (pullbackTensorComplexNatIso f).hom.app _ ≫ z ≫
    complexAssociatorPair X _ _ _) (totalComplexMapRight_eq_whiskerRight ..)

/-- The right-hand side of `pullbackTensorComplexIso_associator_pair`, in the monoidal category of
complexes. -/
theorem pullbackTensorComplexIso_associator_rhs
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackComplex f).map (complexAssociatorPair Y K L M) ≫
        (pullbackTensorComplexNatIso f).hom.app
            (K, (totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj
              (L, M)) ≫
          totalComplexMapLeft X ((pullbackComplex f).obj K)
            ((pullbackTensorComplexNatIso f).hom.app (L, M)) =
      (pullbackComplex f).map (α_ K L M).hom ≫
        pullbackTensorComplexMuHom f K (L ⊗ M) ≫
          (pullbackComplex f).obj K ◁ pullbackTensorComplexMuHom f L M := by
  exact congrArg (fun z ↦ (pullbackComplex f).map (complexAssociatorPair Y K L M) ≫
    (pullbackTensorComplexNatIso f).hom.app _ ≫ z) (totalComplexMapLeft_eq_whiskerLeft ..)

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` is compatible with the associators. -/
theorem pullbackTensorComplexIso_associator_pair
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackTensorComplexNatIso f).hom.app
          ((totalComplexPair
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L), M) ≫
        totalComplexMapRight X ((pullbackTensorComplexNatIso f).hom.app (K, L))
            ((pullbackComplex f).obj M) ≫
          complexAssociatorPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
            ((pullbackComplex f).obj M) =
      (pullbackComplex f).map (complexAssociatorPair Y K L M) ≫
        (pullbackTensorComplexNatIso f).hom.app
            (K, (totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj
              (L, M)) ≫
          totalComplexMapLeft X ((pullbackComplex f).obj K)
            ((pullbackTensorComplexNatIso f).hom.app (L, M)) :=
  (pullbackTensorComplexIso_associator_lhs f K L M).trans
    ((pullbackTensorComplexIso_associator_hom f K L M).trans
      (pullbackTensorComplexIso_associator_rhs f K L M).symm)

/-- The statement of `pullbackTensorComplexIso_associator_pair` in the derived category. -/
theorem pullbackTensorComplexIso_associator_pair_Q
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    DerivedCategory.Q.map
          ((pullbackTensorComplexNatIso f).hom.app
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L),
              M)) ≫
        DerivedCategory.Q.map
            (totalComplexMapRight X ((pullbackTensorComplexNatIso f).hom.app (K, L))
              ((pullbackComplex f).obj M)) ≫
          DerivedCategory.Q.map
            (complexAssociatorPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
              ((pullbackComplex f).obj M)) =
      DerivedCategory.Q.map ((pullbackComplex f).map (complexAssociatorPair Y K L M)) ≫
        DerivedCategory.Q.map
            ((pullbackTensorComplexNatIso f).hom.app
              (K, (totalComplexPair
                (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj
                (L, M))) ≫
          DerivedCategory.Q.map
            (totalComplexMapLeft X ((pullbackComplex f).obj K)
              ((pullbackTensorComplexNatIso f).hom.app (L, M))) :=
  (map_comp₃ DerivedCategory.Q _ _ _).symm.trans
    ((congrArg DerivedCategory.Q.map
        (pullbackTensorComplexIso_associator_pair f K L M)).trans
      (map_comp₃ DerivedCategory.Q _ _ _))

end Complexes

/-! ### The compatibility on K-flat complexes -/

section KFlat

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism `Lf^*(Q(Tot(K ⊗ L))) ⟶ Q(Tot(f^* K ⊗ f^* L))` is compatible with the
associators. -/
theorem pullbackTensorModel_assoc_pair
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackTensorModel f
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) M ≫
          DerivedCategory.Q.map
            (totalComplexMapRight X ((pullbackTensorComplexNatIso f).hom.app (K, L))
              ((pullbackComplex f).obj M))) ≫
        DerivedCategory.Q.map
          (complexAssociatorPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
            ((pullbackComplex f).obj M)) =
      (derivedPullback f).map
          (DerivedCategory.Q.map (complexAssociatorPair Y K L M)) ≫
        (pullbackTensorModel f K
              ((totalComplexPair
                (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj
                (L, M)) ≫
          DerivedCategory.Q.map
            (totalComplexMapLeft X ((pullbackComplex f).obj K)
              ((pullbackTensorComplexNatIso f).hom.app (L, M)))) := by
  have hnat := (derivedPullbackNatTrans f).naturality (complexAssociatorPair Y K L M)
  dsimp only [pullbackTensorModel]
  simp only [Category.assoc]
  rw [pullbackTensorComplexIso_associator_pair_Q f K L M, reassoc_of% hnat]

/-- For K-flat complexes `K` and `L`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`
corresponds to the isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)`. -/
theorem derivedPullbackTensorIso_hom_app_comp_comparisonPair
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) ≫
          comparisonPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
            (kFlat_modulePullback f K hK)
            (kFlat_modulePullback f L hL) =
      (derivedPullback f).map (comparisonPair Y K L hK hL) ≫ pullbackTensorModel f K L :=
  derivedPullbackTensorIso_hom_app_comp_canonicalComparisonHom f K L hK hL

/-- For K-flat complexes, the isomorphism `Lf^*(Tot(K ⊗ L) ⊗^L M) ≅ Lf^* Tot(K ⊗ L) ⊗^L Lf^* M`
corresponds to the isomorphism with `Tot(Tot(f^* K ⊗ f^* L) ⊗ f^* M)`. -/
theorem derivedPullbackTensorIso_hom_app_comp_comparisonPair_left
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)),
              DerivedCategory.Q.obj M) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            (pullbackTensorModel f K L ×ₘ (derivedPullbackNatTrans f).app M) ≫
          comparisonPair X
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
              ((pullbackComplex f).obj K, (pullbackComplex f).obj L))
            ((pullbackComplex f).obj M)
            (kFlat_totalComplexPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
              (kFlat_modulePullback f K hK)
              (kFlat_modulePullback f L hL))
            (kFlat_modulePullback f M hM) =
      (derivedPullback f).map
          (comparisonPair Y
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) M
            (kFlat_totalComplexPair Y K L hK hL) hM) ≫
        (pullbackTensorModel f
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) M ≫
          DerivedCategory.Q.map
            (totalComplexMapRight X ((pullbackTensorComplexNatIso f).hom.app (K, L))
              ((pullbackComplex f).obj M))) :=
  bifunctor_comparison_model_comp_left
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
    (derivedPullbackTensorIso f).hom
    (derivedPullbackTensorIso_hom_app_comp_comparisonPair f
      ((totalComplexPair
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) M
      (kFlat_totalComplexPair Y K L hK hL) hM)
    (comparisonPair_naturality_right X ((pullbackTensorComplexNatIso f).hom.app (K, L))
      (kFlat_modulePullback f
        ((totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L))
        (kFlat_totalComplexPair Y K L hK hL))
      (kFlat_totalComplexPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
        (kFlat_modulePullback f K hK) (kFlat_modulePullback f L hL))
      (kFlat_modulePullback f M hM))

/-- For K-flat complexes, the isomorphism `Lf^*(K ⊗^L Tot(L ⊗ M)) ≅ Lf^* K ⊗^L Lf^* Tot(L ⊗ M)`
corresponds to the isomorphism with `Tot(f^* K ⊗ Tot(f^* L ⊗ f^* M))`. -/
theorem derivedPullbackTensorIso_hom_app_comp_comparisonPair_right
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K,
            DerivedCategory.Q.obj
              ((totalComplexPair
                (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj
                (L, M))) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app K ×ₘ pullbackTensorModel f L M) ≫
          comparisonPair X ((pullbackComplex f).obj K)
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
              ((pullbackComplex f).obj L, (pullbackComplex f).obj M))
            (kFlat_modulePullback f K hK)
            (kFlat_totalComplexPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
              (kFlat_modulePullback f L hL)
              (kFlat_modulePullback f M hM)) =
      (derivedPullback f).map
          (comparisonPair Y K
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (L, M)) hK
            (kFlat_totalComplexPair Y L M hL hM)) ≫
        (pullbackTensorModel f K
              ((totalComplexPair
                (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj
                (L, M)) ≫
          DerivedCategory.Q.map
            (totalComplexMapLeft X ((pullbackComplex f).obj K)
              ((pullbackTensorComplexNatIso f).hom.app (L, M)))) :=
  bifunctor_comparison_model_comp_right
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
    (derivedPullbackTensorIso f).hom
    (derivedPullbackTensorIso_hom_app_comp_comparisonPair f K
      ((totalComplexPair
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (L, M)) hK
      (kFlat_totalComplexPair Y L M hL hM))
    (comparisonPair_naturality_left X ((pullbackTensorComplexNatIso f).hom.app (L, M))
      (kFlat_modulePullback f K hK)
      (kFlat_modulePullback f
        ((totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (L, M))
        (kFlat_totalComplexPair Y L M hL hM))
      (kFlat_totalComplexPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
        (kFlat_modulePullback f L hL) (kFlat_modulePullback f M hM)))

omit [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- For K-flat complexes, the morphism `Lf^* K ⊗^L (Lf^* L ⊗^L Lf^* M) ⟶ Tot(f^* K ⊗ Tot(f^* L ⊗ f^*
M))` is an isomorphism. -/
theorem isIso_modelCorner
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    IsIso ((Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
          ((derivedPullbackNatTrans f).app K ×ₘ
            ((Functor.uncurry.obj
                  (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
                ((derivedPullbackNatTrans f).app L ×ₘ (derivedPullbackNatTrans f).app M) ≫
              comparisonPair X ((pullbackComplex f).obj L)
                ((pullbackComplex f).obj M) (kFlat_modulePullback f L hL)
                (kFlat_modulePullback f M hM))) ≫
        comparisonPair X ((pullbackComplex f).obj K)
          ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
            ((pullbackComplex f).obj L, (pullbackComplex f).obj M))
          (kFlat_modulePullback f K hK)
          (kFlat_totalComplexPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
            (kFlat_modulePullback f L hL)
            (kFlat_modulePullback f M hM))) := by
  have hKx := kFlat_modulePullback f K hK
  have hLx := kFlat_modulePullback f L hL
  have hMx := kFlat_modulePullback f M hM
  have h₁ := isIso_derivedPullbackNatTrans_app f K hK
  have h₂ := isIso_derivedPullbackNatTrans_app f L hL
  have h₃ := isIso_derivedPullbackNatTrans_app f M hM
  have key : ∀ {A A' B B' : DerivedCategory
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)}
      (a : A ⟶ A') (b : B ⟶ B'), IsIso a → IsIso b → IsIso
        ((Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map (a ×ₘ b)) :=
    fun a b ha hb ↦
      @Functor.map_isIso _ _ _ _ _ _ _ _ ((isIso_prod_iff (f := a ×ₘ b)).mpr ⟨ha, hb⟩)
  exact IsIso.comp_isIso'
    (key _ _ h₁ (IsIso.comp_isIso' (key _ _ h₂ h₃)
      (isIso_comparisonPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M) hLx hMx)))
    (isIso_comparisonPair X ((pullbackComplex f).obj K)
      ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
        ((pullbackComplex f).obj L, (pullbackComplex f).obj M))
      hKx (kFlat_totalComplexPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
        hLx hMx))

omit [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- For K-flat complexes, the morphism `Lf^* K ⊗^L (Lf^* L ⊗^L Lf^* M) ⟶ Tot(f^* K ⊗ Tot(f^* L ⊗ f^*
M))` is a monomorphism. -/
theorem mono_modelCorner
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    Mono ((Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
          ((derivedPullbackNatTrans f).app K ×ₘ
            ((Functor.uncurry.obj
                  (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
                ((derivedPullbackNatTrans f).app L ×ₘ (derivedPullbackNatTrans f).app M) ≫
              comparisonPair X ((pullbackComplex f).obj L)
                ((pullbackComplex f).obj M) (kFlat_modulePullback f L hL)
                (kFlat_modulePullback f M hM))) ≫
        comparisonPair X ((pullbackComplex f).obj K)
          ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
            ((pullbackComplex f).obj L, (pullbackComplex f).obj M))
          (kFlat_modulePullback f K hK)
          (kFlat_totalComplexPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
            (kFlat_modulePullback f L hL)
            (kFlat_modulePullback f M hM))) := by
  have := isIso_modelCorner f K L M hK hL hM
  infer_instance

end KFlat

end Pinned

/-! ### The statement for K-flat complexes -/

section Fusion

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The compatibilities of the morphisms `K ⊗^L L ⟶ Tot(K ⊗ L)` on `Y` and on `X` with the
associators, and the naturality of the associator on `X`. -/
private theorem assocModelLaws
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    AssocModelLaws (derivedPullback f)
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
      (canonicalAssociatorHom Y.sheaf (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
        (DerivedCategory.Q.obj M))
      (canonicalAssociatorHom X.sheaf (DerivedCategory.Q.obj ((pullbackComplex f).obj K))
        (DerivedCategory.Q.obj ((pullbackComplex f).obj L))
        (DerivedCategory.Q.obj ((pullbackComplex f).obj M)))
      (canonicalAssociatorHom X.sheaf ((derivedPullback f).obj (DerivedCategory.Q.obj K))
        ((derivedPullback f).obj (DerivedCategory.Q.obj L))
        ((derivedPullback f).obj (DerivedCategory.Q.obj M)))
      ((derivedPullbackNatTrans f).app K) ((derivedPullbackNatTrans f).app L)
      ((derivedPullbackNatTrans f).app M)
      (comparisonPair Y K L hK hL) (comparisonPair Y L M hL hM)
      (comparisonPair Y
        ((totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) M
        (kFlat_totalComplexPair Y K L hK hL) hM)
      (comparisonPair Y K
        ((totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (L, M)) hK
        (kFlat_totalComplexPair Y L M hL hM))
      (DerivedCategory.Q.map (complexAssociatorPair Y K L M))
      (comparisonPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
        (kFlat_modulePullback f K hK) (kFlat_modulePullback f L hL))
      (comparisonPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
        (kFlat_modulePullback f L hL) (kFlat_modulePullback f M hM))
      (comparisonPair X
        ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
          ((pullbackComplex f).obj K, (pullbackComplex f).obj L))
        ((pullbackComplex f).obj M)
        (kFlat_totalComplexPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
          (kFlat_modulePullback f K hK) (kFlat_modulePullback f L hL))
        (kFlat_modulePullback f M hM))
      (comparisonPair X ((pullbackComplex f).obj K)
        ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
          ((pullbackComplex f).obj L, (pullbackComplex f).obj M))
        (kFlat_modulePullback f K hK)
        (kFlat_totalComplexPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
          (kFlat_modulePullback f L hL) (kFlat_modulePullback f M hM)))
      (DerivedCategory.Q.map (complexAssociatorPair X ((pullbackComplex f).obj K)
        ((pullbackComplex f).obj L) ((pullbackComplex f).obj M))) :=
  ⟨canonicalComparison_associator_uncurried Y K L M hK hL hM,
    canonicalComparison_associator_uncurried X ((pullbackComplex f).obj K)
      ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
      (kFlat_modulePullback f K hK)
      (kFlat_modulePullback f L hL) (kFlat_modulePullback f M hM),
    canonicalAssociatorHom_naturality X ((derivedPullbackNatTrans f).app K)
      ((derivedPullbackNatTrans f).app L) ((derivedPullbackNatTrans f).app M)⟩

/-- The isomorphisms of `Lf^*(K ⊗^L L)` and `Lf^*(L ⊗^L M)` with tensor products, in terms of total
tensor products. -/
private theorem assocModelPairs
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    AssocModelPairs (derivedPullback f)
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
      (derivedPullbackTensorIso f).hom
      ((derivedPullbackNatTrans f).app K) ((derivedPullbackNatTrans f).app L)
      ((derivedPullbackNatTrans f).app M)
      (comparisonPair Y K L hK hL) (comparisonPair Y L M hL hM)
      (comparisonPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
        (kFlat_modulePullback f K hK) (kFlat_modulePullback f L hL))
      (comparisonPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
        (kFlat_modulePullback f L hL) (kFlat_modulePullback f M hM))
      (pullbackTensorModel f K L) (pullbackTensorModel f L M) :=
  ⟨derivedPullbackTensorIso_hom_app_comp_comparisonPair f K L hK hL,
    derivedPullbackTensorIso_hom_app_comp_comparisonPair f L M hL hM⟩

/-- The isomorphism of `Lf^*(Tot(K ⊗ L) ⊗^L M)` with a tensor product, in terms of total tensor
products. -/
private theorem assocModelTripleLeft
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    AssocModelTripleLeft (derivedPullback f)
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
      (derivedPullbackTensorIso f).hom
      ((derivedPullbackNatTrans f).app M)
      (comparisonPair Y
        ((totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) M
        (kFlat_totalComplexPair Y K L hK hL) hM)
      (comparisonPair X
        ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
          ((pullbackComplex f).obj K, (pullbackComplex f).obj L))
        ((pullbackComplex f).obj M)
        (kFlat_totalComplexPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)
          (kFlat_modulePullback f K hK) (kFlat_modulePullback f L hL))
        (kFlat_modulePullback f M hM))
      (pullbackTensorModel f K L)
      (pullbackTensorModel f
          ((totalComplexPair
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) M ≫
        DerivedCategory.Q.map
          (totalComplexMapRight X ((pullbackTensorComplexNatIso f).hom.app (K, L))
            ((pullbackComplex f).obj M))) :=
  ⟨derivedPullbackTensorIso_hom_app_comp_comparisonPair_left f K L M hK hL hM⟩

/-- The isomorphism of `Lf^*(K ⊗^L Tot(L ⊗ M))` with a tensor product, in terms of total tensor
products. -/
private theorem assocModelTripleRight
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    AssocModelTripleRight (derivedPullback f)
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
      (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
      (derivedPullbackTensorIso f).hom
      ((derivedPullbackNatTrans f).app K)
      (comparisonPair Y K
        ((totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (L, M)) hK
        (kFlat_totalComplexPair Y L M hL hM))
      (comparisonPair X ((pullbackComplex f).obj K)
        ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
          ((pullbackComplex f).obj L, (pullbackComplex f).obj M))
        (kFlat_modulePullback f K hK)
        (kFlat_totalComplexPair X ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)
          (kFlat_modulePullback f L hL) (kFlat_modulePullback f M hM)))
      (pullbackTensorModel f L M)
      (pullbackTensorModel f K
          ((totalComplexPair
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (L, M)) ≫
        DerivedCategory.Q.map
          (totalComplexMapLeft X ((pullbackComplex f).obj K)
            ((pullbackTensorComplexNatIso f).hom.app (L, M)))) :=
  ⟨derivedPullbackTensorIso_hom_app_comp_comparisonPair_right f K L M hK hL hM⟩

/-- The compatibility of the isomorphisms of complexes with the associators, in the derived
category. -/
private theorem assocModelLink
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    AssocModelLink (derivedPullback f)
      (DerivedCategory.Q.map (complexAssociatorPair Y K L M))
      (DerivedCategory.Q.map (complexAssociatorPair X ((pullbackComplex f).obj K)
        ((pullbackComplex f).obj L) ((pullbackComplex f).obj M)))
      (pullbackTensorModel f
          ((totalComplexPair
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) M ≫
        DerivedCategory.Q.map
          (totalComplexMapRight X ((pullbackTensorComplexNatIso f).hom.app (K, L))
            ((pullbackComplex f).obj M)))
      (pullbackTensorModel f K
          ((totalComplexPair
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (L, M)) ≫
        DerivedCategory.Q.map
          (totalComplexMapLeft X ((pullbackComplex f).obj K)
            ((pullbackTensorComplexNatIso f).hom.app (L, M)))) :=
  ⟨pullbackTensorModel_assoc_pair f K L M⟩

/-- For K-flat complexes `K`, `L` and `M` of `O_Y`-modules, the isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is compatible with the associators. -/
theorem derivedPullbackTensorIso_associator_app_of_kFlat
    (K L M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hM : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y M) :
    (derivedPullbackTensorIso f).hom.app
          ((Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)).obj
            (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L), DerivedCategory.Q.obj M) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackTensorIso f).hom.app
                (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ×ₘ
              𝟙 ((derivedPullback f).obj (DerivedCategory.Q.obj M))) ≫
          canonicalAssociatorHom X.sheaf
            ((derivedPullback f).obj (DerivedCategory.Q.obj K))
            ((derivedPullback f).obj (DerivedCategory.Q.obj L))
            ((derivedPullback f).obj (DerivedCategory.Q.obj M)) =
      (derivedPullback f).map
          (canonicalAssociatorHom Y.sheaf (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
            (DerivedCategory.Q.obj M)) ≫
        (derivedPullbackTensorIso f).hom.app
            (DerivedCategory.Q.obj K,
              (Functor.uncurry.obj
                  (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)).obj
                (DerivedCategory.Q.obj L, DerivedCategory.Q.obj M)) ≫
          (Functor.uncurry.obj
                (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
              (𝟙 ((derivedPullback f).obj (DerivedCategory.Q.obj K)) ×ₘ
                (derivedPullbackTensorIso f).hom.app
                  (DerivedCategory.Q.obj L, DerivedCategory.Q.obj M)) :=
  bifunctor_comparison_assoc_of_bundles (mono_modelCorner f K L M hK hL hM)
    (assocModelLaws f K L M hK hL hM) (assocModelPairs f K L M hK hL hM)
    (assocModelTripleLeft f K L M hK hL hM) (assocModelTripleRight f K L M hK hL hM)
    (assocModelLink f K L M)

end Fusion

/-! ### The compatibility on the derived category -/

section Descended

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory

attribute [local implicit_reducible]
  DCAG.KFlat.modulePullback TopCat.Sheaf TopCat.Presheaf.IsSheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

section Triple

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The first of three objects of `D(O_Z)`. It is reducible since it only abbreviates a
projection. -/
abbrev tripleFst :
    DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ×
          DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ⥤
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  CategoryTheory.Prod.fst _ _

/-- The second of three objects of `D(O_Z)`. It is reducible since it only abbreviates a
projection. -/
abbrev tripleSnd :
    DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ×
          DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ⥤
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _

/-- The third of three objects of `D(O_Z)`. It is reducible since it only abbreviates a
projection. -/
abbrev tripleThd :
    DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ×
          DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ⥤
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) :=
  CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _

/-- The functor `(M, N, R) ↦ (M ⊗^L N) ⊗^L R` on `D(O_Z)³`. It is reducible since it only
abbreviates a composite of functors. -/
abbrev tripleTensorLeft :=
  Functor.prod'
      (Functor.prod' (tripleFst Z) (tripleSnd Z) ⋙
        Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))
      (tripleThd Z) ⋙
    Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)

/-- The functor `(M, N, R) ↦ M ⊗^L (N ⊗^L R)` on `D(O_Z)³`. It is reducible since it only
abbreviates a composite of functors. -/
abbrev tripleTensorRight :=
  Functor.prod' (tripleFst Z)
      (Functor.prod' (tripleSnd Z) (tripleThd Z) ⋙
        Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)) ⋙
    Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)

/-- The associator of the derived tensor product, as a natural transformation of functors on
`D(O_Z)³`. -/
def canonicalAssociatorNatTrans : tripleTensorLeft Z ⟶ tripleTensorRight Z where
  app W := canonicalAssociatorHom Z.sheaf W.1 W.2.1 W.2.2
  naturality _ _ g := canonicalAssociatorHom_naturality Z g.1 g.2.1 g.2.2

end Triple

section Descent

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The derived pullback in three variables. It is reducible since it only abbreviates a product of
functors. -/
abbrev pullbackTriple :=
  (derivedPullback f).prod ((derivedPullback f).prod (derivedPullback f))

/-- The natural transformation `Lf^*((M ⊗^L N) ⊗^L R) ⟶ Lf^* M ⊗^L (Lf^* N ⊗^L Lf^* R)` given by the
comparisons for the two tensor products, followed by the associator. -/
def comparisonThenAssociator :
    tripleTensorLeft Y ⋙ derivedPullback f ⟶ pullbackTriple f ⋙ tripleTensorRight X :=
  Functor.whiskerLeft
      (Functor.prod'
        (Functor.prod' (tripleFst Y) (tripleSnd Y) ⋙
          Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
        (tripleThd Y))
      (derivedPullbackTensorIso f).hom ≫
    Functor.whiskerRight
        (NatTrans.prod'
          (Functor.whiskerLeft (Functor.prod' (tripleFst Y) (tripleSnd Y))
            (derivedPullbackTensorIso f).hom)
          (NatTrans.id (tripleThd Y ⋙ derivedPullback f)))
        (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)) ≫
      Functor.whiskerLeft (pullbackTriple f) (canonicalAssociatorNatTrans X)

/-- The natural transformation `Lf^*((M ⊗^L N) ⊗^L R) ⟶ Lf^* M ⊗^L (Lf^* N ⊗^L Lf^* R)` given by the
derived pullback of the associator, followed by the comparisons `derivedPullbackTensorIso` for the
outer and then for the inner tensor product. -/
def associatorThenComparison :
    tripleTensorLeft Y ⋙ derivedPullback f ⟶ pullbackTriple f ⋙ tripleTensorRight X :=
  Functor.whiskerRight (canonicalAssociatorNatTrans Y) (derivedPullback f) ≫
    Functor.whiskerLeft
        (Functor.prod' (tripleFst Y)
          (Functor.prod' (tripleSnd Y) (tripleThd Y) ⋙
            Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)))
        (derivedPullbackTensorIso f).hom ≫
      Functor.whiskerRight
        (NatTrans.prod' (NatTrans.id (tripleFst Y ⋙ derivedPullback f))
          (Functor.whiskerLeft (Functor.prod' (tripleSnd Y) (tripleThd Y))
            (derivedPullbackTensorIso f).hom))
        (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))

/-- The components of `comparisonThenAssociator`. -/
theorem comparisonThenAssociator_app
    (M N R : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    (comparisonThenAssociator f).app (M, N, R) =
      (derivedPullbackTensorIso f).hom.app
          ((Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)).obj (M, N),
            R) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackTensorIso f).hom.app (M, N) ×ₘ
              𝟙 ((derivedPullback f).obj R)) ≫
          canonicalAssociatorHom X.sheaf ((derivedPullback f).obj M)
            ((derivedPullback f).obj N) ((derivedPullback f).obj R) :=
  rfl

/-- The components of `associatorThenComparison`. -/
theorem associatorThenComparison_app
    (M N R : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    (associatorThenComparison f).app (M, N, R) =
      (derivedPullback f).map (canonicalAssociatorHom Y.sheaf M N R) ≫
        (derivedPullbackTensorIso f).hom.app
            (M, (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)).obj (N, R)) ≫
          (Functor.uncurry.obj
                (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
              (𝟙 ((derivedPullback f).obj M) ×ₘ
                (derivedPullbackTensorIso f).hom.app (N, R)) :=
  rfl

/-- As natural transformations on `D(O_Y)³`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`
followed by the associator is the associator followed by the isomorphism. -/
theorem comparisonThenAssociator_eq :
    comparisonThenAssociator f = associatorThenComparison f :=
  natTrans_ext_of_kFlat₃ Y _ _ fun K L M hK hL hM ↦
    (comparisonThenAssociator_app f _ _ _).trans
      ((derivedPullbackTensorIso_associator_app_of_kFlat f K L M hK hL hM).trans
        (associatorThenComparison_app f _ _ _).symm)

/-- For `M`, `N` and `R` in `D(O_Y)`, the isomorphisms `Lf^*(M ⊗^L N) ≅ Lf^* M ⊗^L Lf^* N` are
compatible with the associators of the derived tensor products. -/
theorem derivedPullbackTensorIso_associator
    (M N R : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    (derivedPullbackTensorIso f).hom.app
          ((Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)).obj (M, N),
            R) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackTensorIso f).hom.app (M, N) ×ₘ
              𝟙 ((derivedPullback f).obj R)) ≫
          canonicalAssociatorHom X.sheaf ((derivedPullback f).obj M)
            ((derivedPullback f).obj N) ((derivedPullback f).obj R) =
      (derivedPullback f).map (canonicalAssociatorHom Y.sheaf M N R) ≫
        (derivedPullbackTensorIso f).hom.app
            (M, (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf)).obj (N, R)) ≫
          (Functor.uncurry.obj
                (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
              (𝟙 ((derivedPullback f).obj M) ×ₘ
                (derivedPullbackTensorIso f).hom.app (N, R)) :=
  (comparisonThenAssociator_app f M N R).symm.trans
    ((congrArg (fun τ ↦ τ.app (M, N, R)) (comparisonThenAssociator_eq f)).trans
      (associatorThenComparison_app f M N R))

end Descent

end Descended

end DCAG.Cohomology.DerivedPullbackTensor

end
