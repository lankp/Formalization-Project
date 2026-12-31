/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TensorProductCompatibility
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite

/-!
# Derived pullback commutes with derived tensor products

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. There is a canonical isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`, natural in `K` and `L` in `D(O_Y)`. For K-flat complexes it is
given by the isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)`, and `D(O_Y)` is a localization of
the K-flat complexes.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackTensor.leftComparison`,
  `DCAG.Cohomology.DerivedPullbackTensor.rightComparison`: the morphisms from `Lf^*(K ⊗^L L)` and
  from `Lf^* K ⊗^L Lf^* L` to `f^* Tot(K ⊗ L)`, for complexes `K` and `L`.
* `DCAG.Cohomology.DerivedPullbackTensor.modelComparison`: the isomorphism for K-flat complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`: the isomorphism.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.kFlatQPair_isLocalization`: the category `D(O_Y) × D(O_Y)`
  is a localization of the pairs of K-flat complexes.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules.KFlatPullback (kFlat_modulePullback)
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

noncomputable section

/-! ### The image of a total complex under a functor -/

section Transport

variable {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
  (F : A ⥤ A ⥤ A) (G : B ⥤ B ⥤ B) (P : A ⥤ B)
  [F.Additive] [∀ Z, (F.obj Z).Additive] [G.Additive] [∀ Z, (G.obj Z).Additive] [P.Additive]
  [∀ K L : CochainComplex A ℤ, HomologicalComplex.HasMapBifunctorReg K L F (ComplexShape.up ℤ)]
  [∀ K L : CochainComplex B ℤ, HomologicalComplex.HasMapBifunctorReg K L G (ComplexShape.up ℤ)]

/-- The total complex `Tot(F(K, L))` of a bifunctor `F`, as a functor on pairs of complexes. -/
@[reducible] def totalComplexPair :
    CochainComplex A ℤ × CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
  Functor.uncurry.obj (F.map₂HomologicalComplexReg (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ))

/-- The total complex of a bifunctor, on a morphism of the product category: it is the total
complex of the pair of morphisms.  `CategoryTheory.Functor.uncurry` splits a morphism of a
product into its two one-sided parts, and
`HomologicalComplex.mapBifunctorMap_eq_map₂_comp` recombines them. -/
theorem totalComplexPair_map {K K' L L' : CochainComplex A ℤ} (a : K ⟶ K') (b : L ⟶ L') :
    (totalComplexPair F).map (a ×ₘ b) =
      HomologicalComplex.mapBifunctorMapReg a b F (ComplexShape.up ℤ) :=
  HomologicalComplex.mapBifunctorMap_eq_map₂_comp F _ a b

variable
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) ⁻¹' {n})) P]
  [∀ K L : CochainComplex A ℤ, HomologicalComplex₂.HasTotal
    (HomologicalComplex₂.mapBicomplex P
      (((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj K).obj L)) (ComplexShape.up ℤ)]
  (ε : ∀ a b : A, P.obj ((F.obj a).obj b) ≅ (G.obj (P.obj a)).obj (P.obj b))
  (hε₁ : ∀ {a a' : A} (u : a ⟶ a') (b : A),
    P.map ((F.map u).app b) ≫ (ε a' b).hom = (ε a b).hom ≫ (G.map (P.map u)).app (P.obj b))
  (hε₂ : ∀ (a : A) {b b' : A} (v : b ⟶ b'),
    P.map ((F.obj a).map v) ≫ (ε a b').hom = (ε a b).hom ≫ (G.obj (P.obj a)).map (P.map v))

/-- Let `P` be an additive functor that carries `F` to `G` by natural isomorphisms
`P(F(A, B)) ≅ G(P A, P B)`, and that preserves the coproducts in a total complex. This is the
natural isomorphism `P(Tot(F(K, L))) ≅ Tot(G(P K, P L))`. -/
def totalComplexPairTransport :
    totalComplexPair F ⋙ P.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (P.mapHomologicalComplex (ComplexShape.up ℤ)).prod
          (P.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ totalComplexPair G :=
  NatIso.ofComponents
    (fun KL ↦ CategoryTheory.Functor.mapBifunctorTotalIso F G P P P ε
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) hε₁ hε₂ KL.1 KL.2)
    (fun {KL KL'} g ↦ by
      have hA : (totalComplexPair F ⋙ P.mapHomologicalComplex (ComplexShape.up ℤ)).map g =
          (P.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (HomologicalComplex.mapBifunctorMapReg g.1 g.2 F (ComplexShape.up ℤ)) :=
        congrArg (P.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (totalComplexPair_map F g.1 g.2)
      have hB : ((P.mapHomologicalComplex (ComplexShape.up ℤ)).prod
            (P.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ totalComplexPair G).map g =
          HomologicalComplex.mapBifunctorMapReg
            ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map g.1)
            ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map g.2) G (ComplexShape.up ℤ) :=
        totalComplexPair_map G _ _
      rw [hA, hB]
      exact CategoryTheory.Functor.mapBifunctorTotalIso_hom_naturality F G P P P ε
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) hε₁ hε₂ KL.1 KL'.1 KL.2 KL'.2 g.1 g.2)

end Transport

attribute [local instance] modulePullback_preservesAntidiagonalCoproducts

attribute [local implicit_reducible] DCAG.KFlat.modulePullback structureSheafRing
  DCAG.SheafOfModules.Tensor.ringSheaf
  CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf
  TopCat.Presheaf.IsSheaf TopCat.Sheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The degreewise pullback `f^*` of complexes of modules. It is reducible since it only abbreviates
the functor on complexes induced by `f^*`. -/
abbrev pullbackComplex :
    CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ ⥤
      CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ :=
  (DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The total complex of the degreewise pullback of a tensor double complex exists: `f^*`
preserves the antidiagonal coproducts it is assembled from. -/
instance hasTotal_mapBicomplex_modulePullback
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    HomologicalComplex₂.HasTotal
      (HomologicalComplex₂.mapBicomplex (DCAG.KFlat.modulePullback f)
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            Y.sheaf).mapBifunctorHomologicalComplex
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L)) (ComplexShape.up ℤ) :=
  inferInstance

/-- The isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)`, natural in the pair of complexes `(K, L)`
of `O_Y`-modules. -/
def pullbackTensorComplexNatIso :
    totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) ⋙
        pullbackComplex f ≅
      (pullbackComplex f).prod (pullbackComplex f) ⋙
        totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf) :=
  totalComplexPairTransport (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)
    (DCAG.KFlat.modulePullback f)
    (comparisonAppIso f) (fun {_ _} w B ↦ comparisonAppIso_naturality_left f w B)
    (fun A {_ _} w ↦ comparisonAppIso_naturality_right f A w)

/-! ### The comparison of derived and degreewise pullback -/

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- The comparison `Lf^*(Q M) ⟶ Q(f^* M)`, as a natural transformation of functors on complexes. -/
def derivedPullbackNatTrans :
    DerivedCategory.Q ⋙ DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f ⟶
      pullbackComplex f ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (DerivedCategory.quotientCompQhIso _).inv
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) ≫
    Functor.whiskerLeft (HomotopyCategory.quotient _ (ComplexShape.up ℤ))
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f) ≫
    Functor.whiskerRight ((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).hom DerivedCategory.Qh ≫
    Functor.whiskerLeft (pullbackComplex f) (DerivedCategory.quotientCompQhIso _).hom

/-- The comparison `Lf^*(Q M) ⟶ Q(f^* M)` is an isomorphism for each K-flat complex `M`. -/
theorem isIso_derivedPullbackNatTrans_app
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K) :
    IsIso ((derivedPullbackNatTrans f).app K) := by
  have := DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat
    f K hK
  dsimp only [derivedPullbackNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

/-! ### The morphisms to the pullback of the total tensor product -/

section Comparisons

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The canonical morphism `K ⊗^L L ⟶ Tot(K ⊗ L)`, as a natural transformation of functors on pairs
of complexes of `O_Z`-modules. -/
def derivedToTensorNatTrans (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    DerivedCategory.Q.prod DerivedCategory.Q ⋙
        Functor.uncurry.obj
          (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf) ⟶
      totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf) ⋙
        DerivedCategory.Q where
  app KL := (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Z.sheaf).toTensor
    KL.1 KL.2
  naturality KL KL' g := by
    have h := (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Z.sheaf
      ).toTensor_naturality g.1 g.2
    rw [← Category.assoc] at h
    exact h.trans (congrArg
      ((DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct Z.sheaf).toTensor KL.1 KL.2 ≫
        DerivedCategory.Q.map ·)
      (totalComplexPair_map (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)
        g.1 g.2).symm)

/-- The functor `(K, L) ↦ Lf^*(K ⊗^L L)` on `D(O_Y) × D(O_Y)`. It is reducible since it only
abbreviates a composite of functors. -/
abbrev pullbackOfTensor :
    DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ⥤
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) :=
  Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Y.sheaf) ⋙
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f

/-- The functor `(K, L) ↦ Lf^* K ⊗^L Lf^* L` on `D(O_Y) × D(O_Y)`. It is reducible since it only
abbreviates a composite of functors. -/
abbrev tensorOfPullbacks :
    DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ×
        DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ⥤
      DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) :=
  (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).prod
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) ⋙
    Functor.uncurry.obj (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)

/-- The morphism `Lf^*(K ⊗^L L) ⟶ Lf^* Tot(K ⊗ L) ⟶ f^* Tot(K ⊗ L)`, natural in the complexes `K`
and `L`. -/
def leftComparison :
    DerivedCategory.Q.prod DerivedCategory.Q ⋙ pullbackOfTensor f ⟶
      totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) ⋙
        pullbackComplex f ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (derivedToTensorNatTrans Y)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) ≫
    Functor.whiskerLeft
      (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))
      (derivedPullbackNatTrans f)

/-- The morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* K ⊗^L f^* L ⟶ Tot(f^* K ⊗ f^* L) ≅ f^* Tot(K ⊗ L)`,
natural in the complexes `K` and `L`. -/
def rightComparison :
    DerivedCategory.Q.prod DerivedCategory.Q ⋙ tensorOfPullbacks f ⟶
      totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) ⋙
        pullbackComplex f ⋙ DerivedCategory.Q :=
  Functor.whiskerRight ((derivedPullbackNatTrans f).prod (derivedPullbackNatTrans f))
      (Functor.uncurry.obj
        (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)) ≫
    Functor.whiskerLeft ((pullbackComplex f).prod (pullbackComplex f))
        (derivedToTensorNatTrans X) ≫
      Functor.whiskerRight (pullbackTensorComplexNatIso f).inv DerivedCategory.Q

/-! ### The isomorphism for K-flat complexes -/

/-- For K-flat complexes `K` and `L`, the morphism `Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)` is an
isomorphism. -/
theorem isIso_leftComparison_app
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    IsIso ((leftComparison f).app (K, L)) := by
  have h : IsIso ((derivedPullbackNatTrans f).app
      ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        Y.sheaf)).obj (K, L))) :=
    isIso_derivedPullbackNatTrans_app f _ (kFlat_tensorComplex Y K L hK hL)
  dsimp only [leftComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, derivedToTensorNatTrans]
  rw [(DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    Y.sheaf).toTensor_eq_comparison K L hK hL]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ (Iso.isIso_hom _)) h

/-- For K-flat complexes `K` and `L`, the morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)` is an
isomorphism. -/
theorem isIso_rightComparison_app
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    IsIso ((rightComparison f).app (K, L)) := by
  have h₁ := isIso_derivedPullbackNatTrans_app f K hK
  have h₂ := isIso_derivedPullbackNatTrans_app f L hL
  have hKx := kFlat_modulePullback f K hK
  have hLx := kFlat_modulePullback f L hL
  have hpair : IsIso
      ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) := by
    rw [isIso_prod_iff]
    exact ⟨h₁, h₂⟩
  have hcx : IsIso ((pullbackTensorComplexNatIso f).inv.app (K, L)) :=
    ((pullbackTensorComplexNatIso f).app (K, L)).isIso_inv
  dsimp only [rightComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, derivedToTensorNatTrans, NatTrans.prod, Functor.prod_obj]
  rw [(DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct
    X.sheaf).toTensor_eq_comparison _ _ hKx hLx]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ hpair)
    (IsIso.comp_isIso' (Iso.isIso_hom _) (@Functor.map_isIso _ _ _ _ _ _ _ _ hcx))

/-- For K-flat complexes `K` and `L`, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` given by
the two isomorphisms with `f^* Tot(K ⊗ L)`. -/
def modelComparison
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    (pullbackOfTensor f).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      (tensorOfPullbacks f).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) :=
  haveI := isIso_leftComparison_app f K L hK hL
  haveI := isIso_rightComparison_app f K L hK hL
  asIso ((leftComparison f).app (K, L)) ≪≫ (asIso ((rightComparison f).app (K, L))).symm

/-- Let `e = l ≫ r⁻¹` and `e' = l' ≫ r'⁻¹` be isomorphisms. If `l` and `r` are natural for morphisms
`u`, `v` and `m`, then so is `e` for `u` and `v`. -/
private lemma hom_comp_inv_naturality {C : Type*} [Category C] {V V' W W' Z Z' : C}
    {e : V ≅ W} {e' : V' ≅ W'} {u : V ⟶ V'} {v : W ⟶ W'} {m : Z ⟶ Z'}
    {l : V ⟶ Z} {r : W ⟶ Z} {l' : V' ⟶ Z'} {r' : W' ⟶ Z'} [IsIso r] [IsIso r']
    (he : e.hom = l ≫ inv r) (he' : e'.hom = l' ≫ inv r')
    (hl : u ≫ l' = l ≫ m) (hr : v ≫ r' = r ≫ m) :
    u ≫ e'.hom = e.hom ≫ v := by
  have key : m ≫ inv r' = inv r ≫ v := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hr, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  rw [he, he', ← Category.assoc, hl, Category.assoc, key, Category.assoc]

/-- The comparison on K-flat representatives is natural in cochain maps between them. -/
theorem modelComparison_naturality
    {K K' L L' : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ}
    (a : K ⟶ K') (b : L ⟶ L')
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K)
    (hK' : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K')
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L)
    (hL' : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L') :
    (pullbackOfTensor f).map (DerivedCategory.Q.map a ×ₘ DerivedCategory.Q.map b) ≫
        (modelComparison f K' L' hK' hL').hom =
      (modelComparison f K L hK hL).hom ≫
        (tensorOfPullbacks f).map (DerivedCategory.Q.map a ×ₘ DerivedCategory.Q.map b) := by
  have := isIso_leftComparison_app f K L hK hL
  have := isIso_leftComparison_app f K' L' hK' hL'
  have := isIso_rightComparison_app f K' L' hK' hL'
  have := isIso_rightComparison_app f K L hK hL
  have he : (modelComparison f K L hK hL).hom =
      (leftComparison f).app (K, L) ≫ inv ((rightComparison f).app (K, L)) := rfl
  have he' : (modelComparison f K' L' hK' hL').hom =
      (leftComparison f).app (K', L') ≫ inv ((rightComparison f).app (K', L')) := rfl
  have hl : (pullbackOfTensor f).map (DerivedCategory.Q.map a ×ₘ DerivedCategory.Q.map b) ≫
        (leftComparison f).app (K', L') =
      (leftComparison f).app (K, L) ≫
        (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) ⋙
          pullbackComplex f ⋙ DerivedCategory.Q).map (a ×ₘ b) :=
    (leftComparison f).naturality (a ×ₘ b)
  have hr : (tensorOfPullbacks f).map (DerivedCategory.Q.map a ×ₘ DerivedCategory.Q.map b) ≫
        (rightComparison f).app (K', L') =
      (rightComparison f).app (K, L) ≫
        (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) ⋙
          pullbackComplex f ⋙ DerivedCategory.Q).map (a ×ₘ b) :=
    (rightComparison f).naturality (a ×ₘ b)
  exact hom_comp_inv_naturality he he' hl hr

/-! ### The isomorphism on the derived category -/

/-- The functor from the K-flat objects of the homotopy category of `O_Y`-modules to `D(O_Y)`. It is
reducible since it only abbreviates `kFlatQ` for the tensor product. -/
abbrev kFlatQY :=
  CochainComplex.KFlatBifunctor.kFlatQ
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)

/-- The functor from pairs of K-flat objects of the homotopy category to `D(O_Y) × D(O_Y)`. It is
reducible since it only abbreviates a product of functors. -/
abbrev kFlatQPair := (kFlatQY (Y := Y)).prod (kFlatQY (Y := Y))

/-- The quasi-isomorphisms between pairs of K-flat objects. It is reducible since it only
abbreviates a product of morphism properties. -/
abbrev kFlatQuasiIsoPair :=
  (CochainComplex.KFlatBifunctor.kFlatQuasiIso
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).prod
    (CochainComplex.KFlatBifunctor.kFlatQuasiIso
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))

/-- The category `D(O_Y) × D(O_Y)` is the localization of the pairs of K-flat objects at the
quasi-isomorphisms. -/
theorem kFlatQPair_isLocalization :
    (kFlatQPair (Y := Y)).IsLocalization (kFlatQuasiIsoPair (Y := Y)) := by
  have : (CochainComplex.KFlatBifunctor.kFlatQuasiIso
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).ContainsIdentities := by
    infer_instance
  exact Functor.IsLocalization.prod (kFlatQY (Y := Y)) _ (kFlatQY (Y := Y)) _

/-- The image in `D(O_Y) × D(O_Y)` of a pair of K-flat objects of the homotopy category is the image
of the underlying pair of complexes. -/
def kFlatQPairIso (M : (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ×
    (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory) :
    (kFlatQPair (Y := Y)).obj M ≅
      (DerivedCategory.Q.obj M.1.obj.as, DerivedCategory.Q.obj M.2.obj.as) :=
  ((DerivedCategory.quotientCompQhIso _).app M.1.obj.as).prod
    ((DerivedCategory.quotientCompQhIso _).app M.2.obj.as)

/-- The `Q` versus `Qh ∘ quotient` bridge is natural in a morphism of the homotopy category,
which is the class of any of its cochain representatives. -/
private theorem qh_map_comp_quotientCompQhIso_hom
    {M N : HomotopyCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)
      (ComplexShape.up ℤ)} (g : M ⟶ N) :
    DerivedCategory.Qh.map g ≫ (DerivedCategory.quotientCompQhIso _).hom.app N.as =
      (DerivedCategory.quotientCompQhIso _).hom.app M.as ≫ DerivedCategory.Q.map g.out := by
  have h := DerivedCategory.quotientCompQhIso_hom_naturality
    (C := AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) g.out
  rwa [HomotopyCategory.quotient_map_out] at h

/-- The bridge is natural: a homotopy class between K-flat objects is the class of a cochain
map, and the bridge is natural in cochain maps. -/
theorem kFlatQPairIso_naturality {M N : (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory ×
    (CochainComplex.KFlatBifunctor.kFlatObjects
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf)).FullSubcategory}
    (g : M ⟶ N) :
    (kFlatQPair (Y := Y)).map g ≫ (kFlatQPairIso N).hom =
      (kFlatQPairIso M).hom ≫
        (DerivedCategory.Q.map g.1.hom.out ×ₘ DerivedCategory.Q.map g.2.hom.out) := by
  apply Prod.ext
  · exact qh_map_comp_quotientCompQhIso_hom g.1.hom
  · exact qh_map_comp_quotientCompQhIso_hom g.2.hom

/-- The conjugate of an isomorphism by natural isomorphisms of its source and target is natural if
the isomorphism is. -/
lemma naturality_transport {C E : Type*} [Category C] [Category E]
    (F G : C ⥤ E) {Z₁ Z₂ Z₁' Z₂' : C} (e₁ : Z₁ ≅ Z₁') (e₂ : Z₂ ≅ Z₂')
    (a : F.obj Z₁' ≅ G.obj Z₁') (b : F.obj Z₂' ≅ G.obj Z₂')
    (u : Z₁ ⟶ Z₂) (v : Z₁' ⟶ Z₂') (hu : u ≫ e₂.hom = e₁.hom ≫ v)
    (hv : F.map v ≫ b.hom = a.hom ≫ G.map v) :
    F.map u ≫ (F.mapIso e₂ ≪≫ b ≪≫ (G.mapIso e₂).symm).hom =
      (F.mapIso e₁ ≪≫ a ≪≫ (G.mapIso e₁).symm).hom ≫ G.map u := by
  have hui : e₁.inv ≫ u = v ≫ e₂.inv := by
    apply (cancel_mono e₂.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hu, Iso.inv_hom_id_assoc]
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, hu, F.map_comp_assoc, reassoc_of% hv, ← G.map_comp, ← G.map_comp,
    hui]

/-- The isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`, natural in the pair of K-flat objects
`(K, L)` of the homotopy category. -/
def modelsComparison :
    kFlatQPair (Y := Y) ⋙ pullbackOfTensor f ≅
      kFlatQPair (Y := Y) ⋙ tensorOfPullbacks f :=
  NatIso.ofComponents
    (fun M ↦ (pullbackOfTensor f).mapIso (kFlatQPairIso M) ≪≫
      modelComparison f M.1.obj.as M.2.obj.as M.1.property M.2.property ≪≫
        ((tensorOfPullbacks f).mapIso (kFlatQPairIso M)).symm)
    (fun {M N} g ↦ by
      refine naturality_transport _ _ (kFlatQPairIso M) (kFlatQPairIso N)
        (modelComparison f M.1.obj.as M.2.obj.as M.1.property M.2.property)
        (modelComparison f N.1.obj.as N.2.obj.as N.1.property N.2.property)
        ((kFlatQPair (Y := Y)).map g) _ (kFlatQPairIso_naturality g) ?_
      exact modelComparison_naturality f g.1.hom.out g.2.hom.out
        M.1.property N.1.property M.2.property N.2.property)

attribute [local instance] kFlatQPair_isLocalization

/-- For a morphism `f : X ⟶ Y` of ringed spaces, the canonical isomorphism
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`, natural in `K` and `L` in `D(O_Y)`. See [Stacks, Tag 079U]. -/
@[stacks 079U]
def derivedPullbackTensorIso : pullbackOfTensor f ≅ tensorOfPullbacks f :=
  Localization.liftNatIso (kFlatQPair (Y := Y)) (kFlatQuasiIsoPair (Y := Y)) _ _ _ _
    (modelsComparison f)

end Comparisons

end Derived

end

end DCAG.Cohomology.DerivedPullbackTensor

end
