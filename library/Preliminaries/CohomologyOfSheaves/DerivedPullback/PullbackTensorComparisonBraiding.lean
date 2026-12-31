/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComparisonBraiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.BifunctorComparisonConstraints
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatPairDescent
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComplexBraiding
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorIsoAlongAComposite
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure

/-!
# The isomorphism of derived pullback and tensor product is compatible with the symmetries

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is compatible with the symmetries of the derived tensor products
on `Y` and on `X`. For K-flat complexes this follows from the same statement for
`f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.complexBraidingPair`: the symmetry of total tensor products
  of complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorModel`: the morphism
  `Lf^*(Q(Tot(K ⊗ L))) ⟶ Q(Tot(f^* K ⊗ f^* L))`.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_braiding_app_of_kFlat`: the
  statement for K-flat complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_braiding`: the statement.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  TopologicalSpace
open DCAG.SheafOfModules.KFlatPullback (kFlat_modulePullback)
open scoped CategoryTheory.Prod
open DCAG.SheafOfModules.DerivedMonoidal

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory

attribute [local implicit_reducible]
  DCAG.KFlat.modulePullback CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf
  TopCat.Sheaf TopCat.Presheaf.IsSheaf DCAG.SheafOfModules.Tensor.ringSheaf

/-! ### The derived tensor product and its symmetry on one ringed space -/

section Comparison

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For K-flat complexes, the morphism `K ⊗^L L ⟶ Tot(K ⊗ L)` is `canonicalComparisonHom`. -/
theorem derivedToTensorNatTrans_app_eq_canonicalComparisonHom
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    (derivedToTensorNatTrans Z).app (K, L) = canonicalComparisonHom Z.sheaf K L hK hL :=
  (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    Z.sheaf).toTensor_eq_comparison K L hK hL

/-- For K-flat complexes, the morphism `canonicalComparisonHom` is an isomorphism. -/
theorem isIso_canonicalComparisonHom
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    IsIso (canonicalComparisonHom Z.sheaf K L hK hL) :=
  Iso.isIso_hom (canonicalComparison Z.sheaf K L hK hL)

/-- The symmetry of the derived tensor product is natural in both objects. -/
theorem canonicalBraidingHom_naturality
    {G G' H H' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (u : G ⟶ H) (v : G' ⟶ H') :
    (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map (u ×ₘ v) ≫
        canonicalBraidingHom Z.sheaf H H' =
      canonicalBraidingHom Z.sheaf G G' ≫
        (Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).map (v ×ₘ u) :=
  letI := canonicalDerivedMonoidal Z.sheaf
  letI := canonicalDerivedSymmetric Z.sheaf
  BraidedCategory.braiding_naturality u v

end Comparison

/-! ### The isomorphism with total tensor products and the symmetry -/

section Complexes

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The morphism `f^*(K ⊗ L) ⟶ f^* K ⊗ f^* L` for complexes, in the monoidal category of
complexes. -/
def pullbackTensorComplexMuHom
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackComplex f).obj (K ⊗ L) ⟶
      (pullbackComplex f).obj K ⊗ (pullbackComplex f).obj L :=
  (pullbackTensorComplexIsoOfIsIso f K L).hom

/-- `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexMuHom` is inverse to the
tensorator. -/
theorem pullbackTensorComplexMuHom_comp_mu
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexMuHom f K L ≫ pullbackTensorComplexMu f K L = 𝟙 _ :=
  (pullbackTensorComplexIsoOfIsIso f K L).hom_inv_id

/-- `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexMu` is inverse to it. -/
theorem mu_comp_pullbackTensorComplexMuHom
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexMu f K L ≫ pullbackTensorComplexMuHom f K L = 𝟙 _ :=
  (pullbackTensorComplexIsoOfIsIso f K L).inv_hom_id

/-- The symmetry `Tot(K ⊗ L) ⟶ Tot(L ⊗ K)` of total tensor products of complexes. -/
def complexBraidingPair (Z : RingedSpace.{u, u})
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (totalComplexPair
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (K, L) ⟶
      (totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (L, K) :=
  (β_ K L).hom

/-- The morphism `f^*(K ⊗ L) ⟶ f^* K ⊗ f^* L` for complexes is compatible with the symmetries. -/
theorem pullbackTensorComplexIso_braiding_hom
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorComplexMuHom f K L ≫
        (β_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)).hom =
      (pullbackComplex f).map (β_ K L).hom ≫ pullbackTensorComplexMuHom f L K := by
  have hβ : (β_ ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)).hom =
      pullbackTensorComplexMu f K L ≫
        (pullbackComplex f).map (β_ K L).hom ≫ pullbackTensorComplexMuHom f L K := by
    rw [← Category.assoc, pullbackTensorComplexIso_braiding f K L, Category.assoc,
      mu_comp_pullbackTensorComplexMuHom, Category.comp_id]
  rw [hβ, ← Category.assoc, pullbackTensorComplexMuHom_comp_mu, Category.id_comp]

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` is compatible with the symmetries. -/
theorem pullbackTensorComplexIso_braiding_pair
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackTensorComplexNatIso f).hom.app (K, L) ≫
        complexBraidingPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L) =
      (pullbackComplex f).map (complexBraidingPair Y K L) ≫
        (pullbackTensorComplexNatIso f).hom.app (L, K) :=
  pullbackTensorComplexIso_braiding_hom f K L

end Complexes

/-! ### The compatibility on K-flat complexes -/

section KFlat

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The model of `Lf^*(QK ⊗^L QL)` on the target: the derived pullback of a complex, then the
comparison of total tensor complexes. -/
def pullbackTensorModel
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
        (DerivedCategory.Q.obj
          ((totalComplexPair
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L))) ⟶
      DerivedCategory.Q.obj
        ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).obj
          ((pullbackComplex f).obj K, (pullbackComplex f).obj L)) :=
  (derivedPullbackNatTrans f).app
      ((totalComplexPair
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).obj (K, L)) ≫
    DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).hom.app (K, L))

/-- For K-flat complexes `K` and `L`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`
corresponds to the isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)`. -/
theorem derivedPullbackTensorIso_hom_app_comp_canonicalComparisonHom
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) ≫
          canonicalComparisonHom X.sheaf ((pullbackComplex f).obj K)
              ((pullbackComplex f).obj L) (kFlat_modulePullback f K hK)
              (kFlat_modulePullback f L hL) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (canonicalComparisonHom Y.sheaf K L hK hL) ≫ pullbackTensorModel f K L := by
  rw [← derivedToTensorNatTrans_app_eq_canonicalComparisonHom X _ _
      (kFlat_modulePullback f K hK) (kFlat_modulePullback f L hL),
    ← derivedToTensorNatTrans_app_eq_canonicalComparisonHom Y K L hK hL]
  exact derivedPullbackTensorIso_hom_app_comp_derivedToTensor f K L hK hL

/-- The morphism `Lf^*(Q(Tot(K ⊗ L))) ⟶ Q(Tot(f^* K ⊗ f^* L))` is compatible with the symmetries. -/
theorem pullbackTensorModel_braiding_pair
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorModel f K L ≫
          DerivedCategory.Q.map
            (complexBraidingPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (DerivedCategory.Q.map (complexBraidingPair Y K L)) ≫
        pullbackTensorModel f L K := by
  have hQ : DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).hom.app (K, L)) ≫
        DerivedCategory.Q.map
          (complexBraidingPair X ((pullbackComplex f).obj K) ((pullbackComplex f).obj L)) =
      DerivedCategory.Q.map ((pullbackComplex f).map (complexBraidingPair Y K L)) ≫
        DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).hom.app (L, K)) :=
    (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map (pullbackTensorComplexIso_braiding_pair f K L)).trans
        (DerivedCategory.Q.map_comp _ _))
  have hnat := (derivedPullbackNatTrans f).naturality (complexBraidingPair Y K L)
  dsimp only [pullbackTensorModel]
  rw [Category.assoc, hQ, reassoc_of% hnat]

/-- The morphism `pullbackTensorModel` is compatible with the symmetries, written as
`canonicalBraidingHom` for complexes. -/
theorem pullbackTensorModel_braiding
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    pullbackTensorModel f K L ≫ complexBraidingHom X.sheaf ((pullbackComplex f).obj K)
          ((pullbackComplex f).obj L) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (complexBraidingHom Y.sheaf K L) ≫ pullbackTensorModel f L K :=
  pullbackTensorModel_braiding_pair f K L

omit [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- For K-flat complexes `K` and `L`, the morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* K ⊗ f^* L` is an
isomorphism. -/
private theorem isIso_map_comp_canonicalComparisonHom
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    IsIso ((Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
      ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) ≫
    canonicalComparisonHom X.sheaf ((pullbackComplex f).obj K)
      ((pullbackComplex f).obj L) (kFlat_modulePullback f K hK) (kFlat_modulePullback f L hL)) := by
  have hpair : IsIso ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) := by
    rw [isIso_prod_iff]
    exact ⟨isIso_derivedPullbackNatTrans_app f K hK, isIso_derivedPullbackNatTrans_app f L hL⟩
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ hpair)
    (isIso_canonicalComparisonHom X _ _ _ _)

/-- For K-flat complexes `K` and `L` of `O_Y`-modules, the isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is compatible with the symmetries. -/
theorem derivedPullbackTensorIso_braiding_app_of_kFlat
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (canonicalBraidingHom Y.sheaf (DerivedCategory.Q.obj K)
            (DerivedCategory.Q.obj L)) ≫
        (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj L, DerivedCategory.Q.obj K) =
      (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        canonicalBraidingHom X.sheaf
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
            (DerivedCategory.Q.obj K))
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
            (DerivedCategory.Q.obj L)) := by
  have hKx := kFlat_modulePullback f K hK
  have hLx := kFlat_modulePullback f L hL
  exact bifunctor_comparison_braiding_of_models
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf))
    (derivedPullbackTensorIso f).hom
    (canonicalBraidingHom Y.sheaf (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L))
    (canonicalBraidingHom X.sheaf (DerivedCategory.Q.obj ((pullbackComplex f).obj K))
      (DerivedCategory.Q.obj ((pullbackComplex f).obj L)))
    (canonicalBraidingHom X.sheaf
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
        (DerivedCategory.Q.obj K))
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj
        (DerivedCategory.Q.obj L)))
    (@IsIso.mono_of_iso _ _ _ _ _ (isIso_map_comp_canonicalComparisonHom f L K hL hK))
    (canonicalComparison_braiding Y.sheaf K L hK hL)
    (canonicalComparison_braiding X.sheaf ((pullbackComplex f).obj K)
      ((pullbackComplex f).obj L) hKx hLx)
    (canonicalBraidingHom_naturality X ((derivedPullbackNatTrans f).app K)
      ((derivedPullbackNatTrans f).app L))
    (derivedPullbackTensorIso_hom_app_comp_canonicalComparisonHom f K L hK hL)
    (derivedPullbackTensorIso_hom_app_comp_canonicalComparisonHom f L K hL hK)
    (pullbackTensorModel_braiding f K L)

end KFlat

/-! ### The compatibility on the derived category -/

section Descent

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The symmetry of the derived tensor product, as a natural transformation of functors on
`D(O_Z) × D(O_Z)`. -/
def canonicalBraidingNatTrans (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf) ⟶
      CategoryTheory.Prod.swap _ _ ⋙
        Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf) where
  app MN := canonicalBraidingHom Z.sheaf MN.1 MN.2
  naturality _ _ g := canonicalBraidingHom_naturality Z g.1 g.2

/-- The natural transformation `Lf^*(M ⊗^L N) ⟶ Lf^* N ⊗^L Lf^* M` given by the symmetry, followed
by the comparison for `(N, M)`. -/
def braidingThenComparison :
    pullbackOfTensor f ⟶ CategoryTheory.Prod.swap _ _ ⋙ tensorOfPullbacks f :=
  Functor.whiskerRight (canonicalBraidingNatTrans Y)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) ≫
    Functor.whiskerLeft (CategoryTheory.Prod.swap _ _) (derivedPullbackTensorIso f).hom

/-- The comparison `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` followed by the symmetry of the derived
tensor product on `X`. -/
def comparisonThenBraiding :
    pullbackOfTensor f ⟶ CategoryTheory.Prod.swap _ _ ⋙ tensorOfPullbacks f :=
  (derivedPullbackTensorIso f).hom ≫
    Functor.whiskerLeft
      ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).prod
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f))
      (canonicalBraidingNatTrans X)

/-- The components of `braidingThenComparison`. -/
theorem braidingThenComparison_app
    (M N : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    (braidingThenComparison f).app (M, N) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (canonicalBraidingHom Y.sheaf M N) ≫
        (derivedPullbackTensorIso f).hom.app (N, M) :=
  rfl

/-- The components of `comparisonThenBraiding`. -/
theorem comparisonThenBraiding_app
    (M N : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    (comparisonThenBraiding f).app (M, N) =
      (derivedPullbackTensorIso f).hom.app (M, N) ≫
        canonicalBraidingHom X.sheaf
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj M)
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj N) :=
  rfl

/-- As natural transformations on `D(O_Y) × D(O_Y)`, the symmetry followed by the isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is the isomorphism followed by the symmetry. -/
theorem braidingThenComparison_eq :
    braidingThenComparison f = comparisonThenBraiding f :=
  natTrans_ext_of_kFlat Y _ _ fun K L hK hL ↦
    (braidingThenComparison_app f _ _).trans
      ((derivedPullbackTensorIso_braiding_app_of_kFlat f K L hK hL).trans
        (comparisonThenBraiding_app f _ _).symm)

/-- For `M` and `N` in `D(O_Y)`, the isomorphism `Lf^*(M ⊗^L N) ≅ Lf^* M ⊗^L Lf^* N` is compatible
with the symmetries of the derived tensor products. -/
theorem derivedPullbackTensorIso_braiding
    (M N : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (canonicalBraidingHom Y.sheaf M N) ≫
        (derivedPullbackTensorIso f).hom.app (N, M) =
      (derivedPullbackTensorIso f).hom.app (M, N) ≫
        canonicalBraidingHom X.sheaf
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj M)
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).obj N) :=
  (braidingThenComparison_app f M N).symm.trans
    ((congrArg (fun τ ↦ τ.app (M, N)) (braidingThenComparison_eq f)).trans
      (comparisonThenBraiding_app f M N))

end Descent

end DCAG.Cohomology.DerivedPullbackTensor

end
