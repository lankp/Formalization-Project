/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/TensorPullCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorIsoAlongAComposite

/-!
# The isomorphism of derived pullback and tensor product and total tensor products

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For complexes `K` and `L` of
`O_Y`-modules, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` is compatible with the morphisms
to `f^* Tot(K ⊗ L)`. This is known for K-flat complexes, and the general case follows by K-flat
resolutions.

## Main results

* `derivedPullbackTensorIso_hom_app_comp_rightComparison_of_complexes`,
  `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_toTensor_comm`: the compatibility.

## References

* [Stacks Project, Tag 0FP0](https://stacks.math.columbia.edu/tag/0FP0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

/-- Suppose that three morphisms `a`, `b` and `c` with `a ≫ b = c` are mapped to morphisms `a'`,
`b'` and `c'` by commutative squares, and that the square of `c` starts with an epimorphism. Then
`a' ≫ b' = c'`. -/
private lemma eq_of_epi_squares {C : Type*} [Category C] {V V' W W' Z Z' : C}
    {m : V ⟶ V'} {n : W ⟶ W'} {k : Z ⟶ Z'}
    {a : V ⟶ W} {a' : V' ⟶ W'} {b : W ⟶ Z} {b' : W' ⟶ Z'} {c : V ⟶ Z} {c' : V' ⟶ Z'}
    (ha : m ≫ a' = a ≫ n) (hb : n ≫ b' = b ≫ k) (hc : m ≫ c' = c ≫ k) (hm : Epi m)
    (h : a ≫ b = c) : a' ≫ b' = c' := by
  have := hm
  apply (cancel_epi m).1
  rw [← Category.assoc, ha, Category.assoc, hb, ← Category.assoc, h, hc]

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]


/-- For complexes `K` and `L` of `O_Y`-modules, the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L`
followed by the morphism `Lf^* K ⊗^L Lf^* L ⟶ f^* Tot(K ⊗ L)` is the morphism
`Lf^*(K ⊗^L L) ⟶ f^* Tot(K ⊗ L)`. -/
theorem derivedPullbackTensorIso_hom_app_comp_rightComparison_of_complexes
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (rightComparison f).app (K, L) =
      (leftComparison f).app (K, L) := by
  obtain ⟨P, p, hP, -, hp, -⟩ :=
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.exists_kFlatResolution Y K
  obtain ⟨M, q, hM, -, hq, -⟩ :=
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.exists_kFlatResolution Y L
  have hpair : IsIso (DerivedCategory.Q.map p ×ₘ DerivedCategory.Q.map q) :=
    (isIso_prod_iff _ _).2
      ⟨(DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp,
        (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq⟩
  have hepi : Epi ((pullbackOfTensor f).map
      (DerivedCategory.Q.map p ×ₘ DerivedCategory.Q.map q)) :=
    inferInstance
  refine eq_of_epi_squares
    ((Functor.whiskerLeft (DerivedCategory.Q.prod DerivedCategory.Q)
      (derivedPullbackTensorIso f).hom).naturality (p ×ₘ q))
    ((rightComparison f).naturality (p ×ₘ q))
    ((leftComparison f).naturality (p ×ₘ q)) hepi
    (derivedPullbackTensorIso_hom_app_comp_rightComparison f P M hP hM)

/-- Let `K` and `L` be complexes of `O_Y`-modules. The composites `Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L
⟶ f^* K ⊗^L f^* L ⟶ Tot(f^* K ⊗ f^* L)` and `Lf^*(K ⊗^L L) ⟶ Lf^* Tot(K ⊗ L) ⟶ f^* Tot(K ⊗ L) ≅
Tot(f^* K ⊗ f^* L)` are equal. See [Stacks, Tag 0FP0]. -/
@[stacks 0FP0]
theorem derivedPullbackTensorIso_toTensor_comm
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) ≫
          (derivedToTensorNatTrans X).app
            ((pullbackComplex f).obj K, (pullbackComplex f).obj L) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          ((derivedToTensorNatTrans Y).app (K, L)) ≫
        (derivedPullbackNatTrans f).app
            ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).obj (K, L)) ≫
          DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).hom.app (K, L)) := by
  have hih : DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).inv.app (K, L)) ≫
      DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).hom.app (K, L)) = 𝟙 _ :=
    (DerivedCategory.Q.mapIso ((pullbackTensorComplexNatIso f).app (K, L))).inv_hom_id
  have hkey : (derivedPullbackTensorIso f).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        (Functor.uncurry.obj
              (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf)).map
            ((derivedPullbackNatTrans f).app K ×ₘ (derivedPullbackNatTrans f).app L) ≫
          (derivedToTensorNatTrans X).app
              ((pullbackComplex f).obj K, (pullbackComplex f).obj L) ≫
            DerivedCategory.Q.map ((pullbackTensorComplexNatIso f).inv.app (K, L)) =
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).map
          ((derivedToTensorNatTrans Y).app (K, L)) ≫
        (derivedPullbackNatTrans f).app
          ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).obj (K, L)) :=
    derivedPullbackTensorIso_hom_app_comp_rightComparison_of_complexes f K L
  exact comp_eq_of_comp_inv _ _ _ _ _ _ _ hih hkey

end DCAG.Cohomology.DerivedPullbackTensor

end

