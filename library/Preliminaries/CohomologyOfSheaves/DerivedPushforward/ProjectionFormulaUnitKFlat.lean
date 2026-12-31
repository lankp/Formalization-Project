/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaUnitKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitCoherence
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComplexCoherence

/-!
# Derived pullback is compatible with the right unit constraints

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The comparison
`Lf^*(K ⊗^L L) ⟶ Lf^* K ⊗^L Lf^* L` is compatible with an isomorphism `Lf^* O_Y ≅ O_X` and the right
unit constraints. For K-flat complexes this is the statement on complexes of modules.

## Main definitions

* `DCAG.Cohomology.DerivedProjectionFormula.derivedPullbackUnitIso`: the isomorphism
  `Lf^* O_Y ≅ O_X`.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.rightUnitorCoherence_unitObject`: the compatibility.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedProjectionFormula

open DCAG.Cohomology.DerivedPullbackTensor in
attribute [local instance] monoidalModules symmetricModules monoidalPreadditiveModules
  monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts abelianModulesSheafTensor liftMonoidal

attribute [local implicit_reducible] TopCat.Sheaf structureSheafRing
  DCAG.KFlat.modulePullback CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Two functors carry an isomorphism followed by its inverse to the identity. -/
private lemma map_map_inv_cancel {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) {A B : C} (e : A ⟶ B) [IsIso e] {Z : E}
    (k : G.obj (F.obj B) ⟶ Z) :
    G.map (F.map (inv e)) ≫ G.map (F.map e) ≫ k = k := by
  rw [← Category.assoc, ← G.map_comp, ← F.map_comp, IsIso.inv_hom_id, F.map_id, G.map_id,
    Category.id_comp]

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] in
open DCAG.Cohomology.DerivedPullbackTensor in
/-- The complex `f^* O_Y` in degree zero is K-flat. -/
private theorem kFlat_pullback_unit :
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat X
      ((pullbackComplex f).obj (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y))) :=
  DCAG.SheafOfModules.KFlatPullback.kFlat_modulePullback f _
    (DCAG.SheafOfModules.isKFlat_single_unit (AlgebraicGeometry.RingedSpace.toRingedSite Y).O)

open DCAG.Cohomology.DerivedPullbackTensor in
/-- The comparison `A ⊗^L K ≅ Tot(A ⊗ K)` for K-flat `K` is natural along `f^* O_Y ≅ O_X`. -/
private theorem comparisonRight_comp_whiskerLeft_epsilon
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ) :
    ((canonicalDerivedTensorProduct X.sheaf).comparisonRight A
          (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite X))
          (DCAG.SheafOfModules.isKFlat_single_unit
            (AlgebraicGeometry.RingedSpace.toRingedSite X).O)).hom ≫
        DerivedCategory.Q.map (A ◁ ε (pullbackComplex f)) =
      ((canonicalDerivedTensorProduct X.sheaf).tensor.obj (DerivedCategory.Q.obj A)).map
          (DerivedCategory.Q.map (ε (pullbackComplex f))) ≫
        ((canonicalDerivedTensorProduct X.sheaf).comparisonRight A
            ((pullbackComplex f).obj (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y)))
            (kFlat_pullback_unit f)).hom := by
  have h := (canonicalDerivedTensorProduct X.sheaf).comparisonRight_naturality (𝟙 A)
    (ε (pullbackComplex f))
    (DCAG.SheafOfModules.isKFlat_single_unit (AlgebraicGeometry.RingedSpace.toRingedSite X).O)
    (kFlat_pullback_unit f)
  rw [DerivedCategory.Q.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h
  exact h.symm

open DCAG.Cohomology.DerivedPullbackTensor in
/-- The canonical morphism `A ⊗^L f^* O_Y ⟶ Tot(A ⊗ f^* O_Y)` is given by the one for `O_X`, under
`f^* O_Y ≅ O_X`. -/
private theorem toTensor_pullback_unit_eq
    (A : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ) :
    (canonicalDerivedTensorProduct X.sheaf).toTensor A
        ((pullbackComplex f).obj (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y))) =
      ((canonicalDerivedTensorProduct X.sheaf).tensor.obj (DerivedCategory.Q.obj A)).map
          (DerivedCategory.Q.map (inv (ε (pullbackComplex f)))) ≫
        ((canonicalDerivedTensorProduct X.sheaf).comparisonRight A
              (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite X))
              (DCAG.SheafOfModules.isKFlat_single_unit
                (AlgebraicGeometry.RingedSpace.toRingedSite X).O)).hom ≫
          DerivedCategory.Q.map (A ◁ ε (pullbackComplex f)) := by
  rw [comparisonRight_comp_whiskerLeft_epsilon f A]
  exact ((canonicalDerivedTensorProduct X.sheaf).toTensor_eq_comparisonRight A _
      (kFlat_pullback_unit f)).trans
    (map_map_inv_cancel DerivedCategory.Q
      ((canonicalDerivedTensorProduct X.sheaf).tensor.obj (DerivedCategory.Q.obj A))
      (ε (pullbackComplex f)) _).symm

/-- A bracketing of a composite of four morphisms. -/
private lemma assoc_middle {C : Type*} [Category C] {A B D E Z : C} (a : A ⟶ B) (b : B ⟶ D)
    (c : D ⟶ E) (d : E ⟶ Z) : a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
  simp only [Category.assoc]

/-- A bracketing of a composite whose last factor is the image of a composite of three morphisms. -/
private lemma assoc_map_comp₃ {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {W V : D} {A B Z T : C} (a : W ⟶ V) (b : V ⟶ F.obj A) (c : A ⟶ B) (d : B ⟶ Z) (e : Z ⟶ T) :
    a ≫ b ≫ F.map (c ≫ d ≫ e) = (a ≫ b ≫ F.map c) ≫ F.map d ≫ F.map e := by
  simp only [F.map_comp, Category.assoc]

/-- The isomorphism `Tot(K ⊗ O_Z) ≅ K` is the right unit constraint of the category of complexes. -/
private lemma tensorComplexRightUnitorNatIso_app_hom (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    ((tensorComplexRightUnitorNatIso (AlgebraicGeometry.RingedSpace.toRingedSite Z)).app K).hom =
      (ρ_ K).hom := rfl

open DCAG.Cohomology.DerivedPullbackTensor in
/-- The right unit constraint of `D(O_X)` at `f^* K`, in terms of the right unit constraint of
complexes on `Y`. -/
private theorem whiskerUnit_comp_rightUnitor_q
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    ((canonicalDerivedTensorProduct X.sheaf).tensor.obj
            (DerivedCategory.Q.obj ((pullbackComplex f).obj K))).map
          (DerivedCategory.Q.map (inv (ε (pullbackComplex f)))) ≫
        (DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).hom.app
          (DerivedCategory.Q.obj ((pullbackComplex f).obj K)) =
      ((canonicalDerivedTensorProduct X.sheaf).toTensor ((pullbackComplex f).obj K)
            ((pullbackComplex f).obj (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y))))
              ≫
        DerivedCategory.Q.map
            (pullbackTensorComplexIsoOfIsIso f K
              (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y))).inv ≫
          DerivedCategory.Q.map ((pullbackComplex f).map (ρ_ K).hom) := by
  rw [derivedTensorRightUnitorNatIso_hom_app_q X ((pullbackComplex f).obj K),
    tensorComplexRightUnitorNatIso_app_hom X ((pullbackComplex f).obj K),
    pullbackTensorComplexIso_rightUnitor f K, toTensor_pullback_unit_eq f]
  exact assoc_map_comp₃ DerivedCategory.Q _ _ _ _ _

/-- The right unit constraint of the derived category is natural. -/
private lemma rightUnitor_naturality' (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {W W' : DerivedCategory
      (_root_.SheafOfModules.{u} (structureSheafRing Z))} (u : W ⟶ W') :
    (Functor.uncurry.obj (derivedTensorProductFunctor Z.sheaf)).map
          ((u ×ₘ 𝟙 (singleUnit Z)) : ((W, singleUnit Z) : _ × _) ⟶ (W', singleUnit Z)) ≫
        (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).hom.app W' =
      (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).hom.app W ≫ u :=
  DCAG.RingedSpace.derivedTensorRightUnitor_naturality Z u

/-- The uncurried bifunctor applied to a morphism whose first component is an identity is the
fixed-left-argument functor applied to the second component. -/
private lemma uncurry_map_id_prod {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D ⥤ E) (A : C) {B B' : D} (g : B ⟶ B') :
    (Functor.uncurry.obj F).map ((𝟙 A ×ₘ g) : ((A, B) : C × D) ⟶ (A, B')) =
      (F.obj A).map g := by
  rw [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]

/-- In a product category, `(1, g) ≫ (f, 1) = (f, g)`. -/
private lemma id_prod_comp_prod_id {C D : Type*} [Category C] [Category D] {A A' : C}
    {B B' : D} (a : A ⟶ A') (b : B ⟶ B') :
    ((𝟙 A ×ₘ b) : ((A, B) : C × D) ⟶ (A, B')) ≫ (a ×ₘ 𝟙 B') = (a ×ₘ b) := by
  rw [prod_comp, Category.id_comp, Category.comp_id]

/-- Splitting the second component of a morphism of a product category. -/
private lemma prod_split_right {C D : Type*} [Category C] [Category D] {A A' : C}
    {B B' B'' : D} (a : A ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    ((a ×ₘ (b ≫ b')) : ((A, B) : C × D) ⟶ (A', B'')) = (a ×ₘ b) ≫ (𝟙 A' ×ₘ b') := by
  rw [prod_comp, Category.comp_id]

/-- For a bifunctor `F`, the composite `F(A, b ≫ b') ≫ F(a, B'')` is `F(a, b) ≫ F(A', b')`. -/
private lemma uncurry_whisker_merge {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D ⥤ E) {A A' : C} {B B' B'' : D} (a : A ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    (Functor.uncurry.obj F).map ((𝟙 A ×ₘ (b ≫ b')) : ((A, B) : C × D) ⟶ (A, B'')) ≫
        (Functor.uncurry.obj F).map ((a ×ₘ 𝟙 B'') : ((A, B'') : C × D) ⟶ (A', B'')) =
      (Functor.uncurry.obj F).map ((a ×ₘ b) : ((A, B) : C × D) ⟶ (A', B')) ≫
        (F.obj A').map b' := by
  rw [← Functor.map_comp, id_prod_comp_prod_id, prod_split_right, Functor.map_comp,
    uncurry_map_id_prod]

/-- A component of the right unit constraint, as an isomorphism and as a morphism. -/
private lemma rightUnitor_app_hom (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (W : DerivedCategory
      (_root_.SheafOfModules.{u} (structureSheafRing Z))) :
    ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).app W).hom =
      (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).hom.app W := rfl

/-- For a complex `K`, the right unit constraint `K ⊗^L O_Z ⟶ K` is the canonical morphism to
`Tot(K ⊗ O_Z)`, followed by the right unit constraint of complexes. -/
private theorem rightUnitor_hom_app_q_toTensor (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).hom.app
        (DerivedCategory.Q.obj K) =
      (canonicalDerivedTensorProduct Z.sheaf).toTensor K
          (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Z)) ≫
        DerivedCategory.Q.map (ρ_ K).hom := by
  rw [derivedTensorRightUnitorNatIso_hom_app_q Z K, tensorComplexRightUnitorNatIso_app_hom Z K,
    (canonicalDerivedTensorProduct Z.sheaf).toTensor_eq_comparisonRight K _
      (DCAG.SheafOfModules.isKFlat_single_unit (AlgebraicGeometry.RingedSpace.toRingedSite Z).O)]

open DCAG.Cohomology.DerivedPullbackTensor in
/-- The morphism `Lf^*(K ⊗^L O_Y) ⟶ f^* Tot(K ⊗ O_Y)`, followed by the right unit constraint of
complexes, is the derived pullback of the right unit constraint followed by `Lf^* K ⟶ f^* K`. -/
private theorem leftComparison_comp_rho
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (leftComparison f).app (K, unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y)) ≫
        DerivedCategory.Q.map ((pullbackComplex f).map (ρ_ K).hom) =
      (derivedPullback f).map
          ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).hom.app
            (DerivedCategory.Q.obj K)) ≫
        (derivedPullbackNatTrans f).app K := by
  have hnat : (derivedPullback f).map (DerivedCategory.Q.map (ρ_ K).hom) ≫
        (derivedPullbackNatTrans f).app K =
      (derivedPullbackNatTrans f).app
          ((totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor Y.sheaf)).obj
            (K, unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y))) ≫
        DerivedCategory.Q.map ((pullbackComplex f).map (ρ_ K).hom) :=
    (derivedPullbackNatTrans f).naturality (ρ_ K).hom
  have hρ : (derivedPullback f).map
        ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).hom.app
          (DerivedCategory.Q.obj K)) =
      (derivedPullback f).map
          ((canonicalDerivedTensorProduct Y.sheaf).toTensor K
            (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y))) ≫
        (derivedPullback f).map (DerivedCategory.Q.map (ρ_ K).hom) := by
    rw [rightUnitor_hom_app_q_toTensor Y K]
    exact (derivedPullback f).map_comp _ _
  rw [hρ]
  dsimp only [leftComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, derivedToTensorNatTrans]
  simp only [Category.assoc]
  exact congrArg
    ((derivedPullback f).map ((canonicalDerivedTensorProduct Y.sheaf).toTensor K _) ≫ ·) hnat.symm

/-- The isomorphism `Lf^* O_Y ≅ f^* O_Y ≅ O_X`. The first isomorphism holds since `O_Y` is
K-flat. -/
def derivedPullbackUnitIso :
    (derivedPullback f).obj (singleUnit Y) ≅ singleUnit X :=
  (@asIso _ _ _ _ ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackNatTrans f).app
        (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y)))
      (DCAG.Cohomology.DerivedPullbackTensor.isIso_derivedPullbackNatTrans_app f _
        (DCAG.SheafOfModules.isKFlat_single_unit
          (AlgebraicGeometry.RingedSpace.toRingedSite Y).O))) ≪≫
    (DerivedCategory.Q.mapIso (@asIso _ _ _ _
      (ε (DCAG.Cohomology.DerivedPullbackTensor.pullbackComplex f)) inferInstance)).symm

open DCAG.Cohomology.DerivedPullbackTensor in
/-- The morphism of `derivedPullbackUnitIso` is a composite of two morphisms. -/
private lemma derivedPullbackUnitIso_hom :
    (derivedPullbackUnitIso f).hom =
      (derivedPullbackNatTrans f).app (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y)) ≫
        DerivedCategory.Q.map (inv (ε (pullbackComplex f))) := by
  dsimp only [derivedPullbackUnitIso, Iso.trans_hom, asIso_hom, Iso.symm_hom,
    Functor.mapIso_inv, asIso_inv]

open DCAG.Cohomology.DerivedPullbackTensor in
/-- The isomorphism `Lf^* O_Y ≅ O_X`, followed by the right unit constraint of `D(O_X)` and
`Lf^* K ⟶ f^* K`, in terms of the right unit constraint of complexes on `Y`. -/
private theorem whiskerUnit_rightUnitor_comp_natTrans
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
          ((𝟙 ((derivedPullback f).obj (DerivedCategory.Q.obj K)) ×ₘ
              (derivedPullbackUnitIso f).hom) :
            (((derivedPullback f).obj (DerivedCategory.Q.obj K),
                (derivedPullback f).obj (singleUnit Y)) : _ × _) ⟶
              ((derivedPullback f).obj (DerivedCategory.Q.obj K), singleUnit X)) ≫
        (DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).hom.app
            ((derivedPullback f).obj (DerivedCategory.Q.obj K)) ≫
          (derivedPullbackNatTrans f).app K =
      (rightComparison f).app (K, unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y)) ≫
        DerivedCategory.Q.map ((pullbackComplex f).map (ρ_ K).hom) := by
  have hnat := rightUnitor_naturality' X
    (W := (derivedPullback f).obj (DerivedCategory.Q.obj K))
    (W' := DerivedCategory.Q.obj ((pullbackComplex f).obj K))
    ((derivedPullbackNatTrans f).app K)
  rw [← hnat, derivedPullbackUnitIso_hom, ← Category.assoc, uncurry_whisker_merge,
    Category.assoc, whiskerUnit_comp_rightUnitor_q f K]
  dsimp only [rightComparison, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, derivedToTensorNatTrans, NatTrans.prod, Functor.prod_obj,
    pullbackTensorComplexNatIso_inv_app]
  apply assoc_middle

open DCAG.Cohomology.DerivedPullbackTensor in
/-- For a K-flat complex `K`, the comparison `Lf^*(K ⊗^L O_Y) ⟶ Lf^* K ⊗^L Lf^* O_Y`, followed by
`Lf^* O_Y ≅ O_X` and the right unit constraint, is the derived pullback of the right unit
constraint. -/
theorem rightUnitorCoherence_app_q_of_kFlat
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K) :
    (pullbackTensorComparison f).app (DerivedCategory.Q.obj K, singleUnit Y) ≫
        (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
          ((𝟙 ((derivedPullback f).obj (DerivedCategory.Q.obj K)) ×ₘ
              (derivedPullbackUnitIso f).hom) :
            (((derivedPullback f).obj (DerivedCategory.Q.obj K),
                (derivedPullback f).obj (singleUnit Y)) : _ × _) ⟶
              ((derivedPullback f).obj (DerivedCategory.Q.obj K), singleUnit X)) ≫
          ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).app
            ((derivedPullback f).obj (DerivedCategory.Q.obj K))).hom =
      (derivedPullback f).map
        ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).app
          (DerivedCategory.Q.obj K)).hom := by
  have := isIso_derivedPullbackNatTrans_app f K hK
  have hcmp : (pullbackTensorComparison f).app (DerivedCategory.Q.obj K, singleUnit Y) =
      (DCAG.Cohomology.DerivedPullbackTensor.modelComparison f K
        (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Y)) hK
        (DCAG.SheafOfModules.isKFlat_single_unit
          (AlgebraicGeometry.RingedSpace.toRingedSite Y).O)).hom :=
    pullbackTensorComparison_app_q_of_kFlat f K _ hK
      (DCAG.SheafOfModules.isKFlat_single_unit (AlgebraicGeometry.RingedSpace.toRingedSite Y).O)
  rw [rightUnitor_app_hom X, rightUnitor_app_hom Y, hcmp]
  refine (cancel_mono ((derivedPullbackNatTrans f).app K)).1 ?_
  dsimp only [modelComparison, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv]
  simp only [Category.assoc]
  rw [whiskerUnit_rightUnitor_comp_natTrans f K, IsIso.inv_hom_id_assoc]
  exact leftComparison_comp_rho f K

/-- Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For every `Z` in `D(O_Y)`, the
comparison `Lf^*(Z ⊗^L O_Y) ⟶ Lf^* Z ⊗^L Lf^* O_Y`, followed by `Lf^* O_Y ≅ O_X` and the right unit
constraint, is the derived pullback of the right unit constraint. -/
theorem rightUnitorCoherence_unitObject
    (Z : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    (pullbackTensorComparison f).app (Z, singleUnit Y) ≫
        (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).map
          ((𝟙 ((derivedPullback f).obj Z) ×ₘ (derivedPullbackUnitIso f).hom) :
            (((derivedPullback f).obj Z, (derivedPullback f).obj (singleUnit Y)) : _ × _) ⟶
              ((derivedPullback f).obj Z, singleUnit X)) ≫
          ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).app
            ((derivedPullback f).obj Z)).hom =
      (derivedPullback f).map
        ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).app Z).hom :=
  rightUnitorCoherence_of_kFlat f (derivedPullbackUnitIso f)
    (rightUnitorCoherence_app_q_of_kFlat f) Z

end DCAG.Cohomology.DerivedProjectionFormula

end
