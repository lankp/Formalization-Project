/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorIsoCompositionLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatPairDescent
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.LeftComparisonAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackNatTransAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorIsoAlongAComposite

/-!
# The isomorphism of derived pullback and tensor product is compatible with composition

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. The isomorphisms
`Lh^*(K ⊗^L L) ≅ Lh^* K ⊗^L Lh^* L` for `f`, `g` and `f ≫ g` are compatible with the isomorphism
`Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_comp_app_of_kFlat`: the statement
  for K-flat complexes.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_comp`: the statement.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules.KFlatPullback (kFlat_modulePullback)
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

/-- A functor carries an equation `a ≫ b = c ≫ d ≫ e` of composites to the equation of their
images. -/
lemma map_comp_eq_of_comp_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B E U V : C} {a : A ⟶ B} {b : B ⟶ E} {p : A ⟶ U} {q : U ⟶ V} {r r' : V ⟶ E}
    (h : p ≫ q ≫ r' = a ≫ b) (hr : r = r') :
    F.map a ≫ F.map b = F.map p ≫ F.map q ≫ F.map r := by
  subst hr
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp, h]

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] DCAG.KFlat.modulePullback

section Transport

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- In the derived category, the isomorphism `f^* Tot(K ⊗ L) ≅ Tot(f^* K ⊗ f^* L)` for complexes is
compatible with composition. -/
theorem map_pullbackTensorComplexNatIso_comp
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    DerivedCategory.Q.map
          ((DCAG.PullbackTensorComposition.pullbackComplexCompIso f g).hom.app
            ((totalComplexPair
              (DCAG.SheafOfModules.Tensor.sheafTensor Z.sheaf)).obj (K, L))) ≫
        DerivedCategory.Q.map ((pullbackTensorComplexNatIso (f ≫ g)).hom.app (K, L)) =
      DerivedCategory.Q.map
          ((pullbackComplex f).map ((pullbackTensorComplexNatIso g).hom.app (K, L))) ≫
        DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).hom.app
            ((pullbackComplex g).obj K, (pullbackComplex g).obj L)) ≫
          DerivedCategory.Q.map
            ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf)).map
              ((DCAG.PullbackTensorComposition.pullbackComplexCompIso f g).hom.app K ×ₘ
                (DCAG.PullbackTensorComposition.pullbackComplexCompIso f g).hom.app L)) :=
  map_comp_eq_of_comp_eq DerivedCategory.Q
    (DCAG.PullbackTensorComposition.pullbackTensorComplexNatIso_comp f g K L)
    (totalComplexPair_map _ _ _)

end Transport

section Naturality

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The comparison `Lf^*(Q M) ⟶ Q(f^* M)` is natural at the isomorphism
`g^* Tot(K ⊗ L) ≅ Tot(g^* K ⊗ g^* L)`. -/
theorem derivedPullbackNatTrans_naturality_tensorComplex
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          (DerivedCategory.Q.map ((pullbackTensorComplexNatIso g).hom.app (K, L))) ≫
        (derivedPullbackNatTrans f).app
          ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).obj
            ((pullbackComplex g).obj K, (pullbackComplex g).obj L)) =
      (derivedPullbackNatTrans f).app
          ((pullbackComplex g).obj
            ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor Z.sheaf)).obj (K, L))) ≫
        DerivedCategory.Q.map
          ((pullbackComplex f).map ((pullbackTensorComplexNatIso g).hom.app (K, L))) :=
  (derivedPullbackNatTrans f).naturality _

end Naturality

section Composite

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For K-flat complexes `K` and `L` of `O_Z`-modules, the isomorphisms
`Lh^*(K ⊗^L L) ≅ Lh^* K ⊗^L Lh^* L` for `f`, `g` and `f ≫ g` are compatible with
`Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`. -/
theorem derivedPullbackTensorIso_comp_app_of_kFlat
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K)
    (hL : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z L) :
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom.app
          ((Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf)).obj
            (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) ≫
        (derivedPullbackTensorIso (f ≫ g)).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          ((derivedPullbackTensorIso g).hom.app
            (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) ≫
        (derivedPullbackTensorIso f).hom.app
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).obj
                (DerivedCategory.Q.obj K),
              (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).obj
                (DerivedCategory.Q.obj L)) ≫
          (Functor.uncurry.obj
                (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
              ((DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom.app
                  (DerivedCategory.Q.obj K) ×ₘ
                (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom.app
                  (DerivedCategory.Q.obj L)) := by
  exact (tensorComparison_comp_of_models
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom
    (derivedPullbackTensorIso g).hom (derivedPullbackTensorIso f).hom
    (derivedPullbackTensorIso (f ≫ g)).hom
    (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
    (mono_derivedTensor_map_derivedPullbackNatTrans_app f g K L hK hL)
    (mono_derivedToTensorNatTrans_app_pullbackComplex f g K L hK hL)
    (derivedPullbackCompIsoCanonical_hom_app_comp_derivedPullbackNatTrans f g K)
    (derivedPullbackCompIsoCanonical_hom_app_comp_derivedPullbackNatTrans f g L)
    (derivedPullbackCompIsoCanonical_hom_app_comp_derivedPullbackNatTrans f g
      ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor Z.sheaf)).obj (K, L)))
    (derivedPullbackNatTrans_naturality_tensorComplex f g K L)
    (derivedToTensorNatTrans_naturality_prod X
      ((DCAG.PullbackTensorComposition.pullbackComplexCompIso f g).hom.app K)
      ((DCAG.PullbackTensorComposition.pullbackComplexCompIso f g).hom.app L))
    (derivedPullbackTensorIso_hom_app_comp_derivedToTensor g K L hK hL : _)
    (derivedPullbackTensorIso_hom_app_comp_derivedToTensor f ((pullbackComplex g).obj K)
      ((pullbackComplex g).obj L) (kFlat_modulePullback g K hK)
      (kFlat_modulePullback g L hL) : _)
    (derivedPullbackTensorIso_hom_app_comp_derivedToTensor (f ≫ g) K L hK hL : _)
    (map_pullbackTensorComplexNatIso_comp f g K L) :)

/-- Let `t_h : Lh^*(K ⊗^L L) ≅ Lh^* K ⊗^L Lh^* L` be the isomorphism, natural in `K` and `L`. The
isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` followed by `t_{f ≫ g}` is `Lf^*(t_g) ≫ t_f` followed by the
isomorphism in each factor. -/
theorem derivedPullbackTensorIso_comp :
    Functor.whiskerLeft
          (Functor.uncurry.obj
            (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf))
          (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom ≫
        (derivedPullbackTensorIso (f ≫ g)).hom =
      Functor.whiskerRight (derivedPullbackTensorIso g).hom
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f) ≫
        Functor.whiskerLeft
            ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g).prod
              (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g))
            (derivedPullbackTensorIso f).hom ≫
          Functor.whiskerRight
            (NatTrans.prod
              (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom
              (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom)
            (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)) :=
  natTrans_ext_of_kFlat Z _ _ fun K L hK hL ↦
    derivedPullbackTensorIso_comp_app_of_kFlat f g K L hK hL

end Composite

end DCAG.Cohomology.DerivedPullbackTensor

end
