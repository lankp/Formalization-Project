/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorLeftUnitor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Categories.Monoidal.BraidedLeftUnitality
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparisonBraiding
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitKFlat

/-!
# The isomorphism of derived pullback and tensor product is compatible with the unitors

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The isomorphisms
`Lf^*(K ⊗^L L) ≅ Lf^* K ⊗^L Lf^* L` and `Lf^* O_Y ≅ O_X` are compatible with the left and right
unitors of the derived tensor products.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.rightUnitorCoherence_canonical`: the compatibility with the
  right unitors.
* `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso_leftUnitor`: the compatibility
  with the left unitors.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/
@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  TopologicalSpace
open scoped CategoryTheory.Prod
open DCAG.SheafOfModules.DerivedMonoidal
open DCAG.DerivedTensor.RingedSite

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal CochainComplex.symmetricCategory

attribute [local implicit_reducible]
  DCAG.KFlat.modulePullback CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf
  TopCat.Sheaf TopCat.Presheaf.IsSheaf DCAG.SheafOfModules.Tensor.ringSheaf

section Bridge

variable (Z : RingedSpace.{u, u})
  [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The right unitor of the derived tensor product is natural. -/
theorem canonicalRightUnitorHom_naturality
    {G H : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (u : G ⟶ H) :
    canonicalWhiskerRight Z.sheaf u _ ≫ canonicalRightUnitorHom Z.sheaf H =
      canonicalRightUnitorHom Z.sheaf G ≫ u :=
  let := canonicalDerivedMonoidal Z.sheaf
  MonoidalCategory.rightUnitor_naturality u

/-- At a K-flat complex, the isomorphism `derivedTensorRightUnitorNatIso` is the right unitor of the
monoidal structure. -/
theorem derivedTensorRightUnitorNatIso_hom_app_eq_canonical_q
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Z K) :
    (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).hom.app
        (DerivedCategory.Q.obj K) =
      canonicalRightUnitorHom Z.sheaf (DerivedCategory.Q.obj K) := by
  rw [canonicalComparison_rightUnitor Z.sheaf K hK,
    DCAG.Cohomology.DerivedProjectionFormula.derivedTensorRightUnitorNatIso_hom_app_q Z K,
    (canonicalDerivedTensorProduct Z.sheaf).comparisonRight_eq_comparison K
      (unitComplex (AlgebraicGeometry.RingedSpace.toRingedSite Z)) hK
      (DCAG.SheafOfModules.isKFlat_single_unit (AlgebraicGeometry.RingedSpace.toRingedSite Z).O)]
  rfl

/-- The isomorphism `derivedTensorRightUnitorNatIso` is the right unitor of the monoidal structure
on `D(O_Z)`. -/
theorem derivedTensorRightUnitorNatIso_hom_app_eq_canonical
    (W : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)) :
    (DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).hom.app W =
      canonicalRightUnitorHom Z.sheaf W := by
  have hes := CochainComplex.KFlatBifunctor.kFlatQ_essSurj
    (DCAG.SheafOfModules.Tensor.sheafTensor Z.sheaf)
  set G := CochainComplex.KFlatBifunctor.kFlatQ
    (DCAG.SheafOfModules.Tensor.sheafTensor Z.sheaf)
  set M := G.objPreimage W
  have i : W ≅ DerivedCategory.Q.obj M.obj.as :=
    (G.objObjPreimageIso W).symm ≪≫ (DerivedCategory.quotientCompQhIso _).app _
  refine (cancel_mono i.hom).1
    (((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Z).hom.naturality i.hom).symm.trans ?_)
  rw [derivedTensorRightUnitorNatIso_hom_app_eq_canonical_q Z M.obj.as M.property]
  exact canonicalRightUnitorHom_naturality Z i.hom

end Bridge

section LeftUnitor

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.Cohomology.DerivedProjectionFormula (singleUnit derivedPullbackUnitIso)

/-- The inverse `Lf^* M ⊗^L Lf^* N ⟶ Lf^*(M ⊗^L N)` of the isomorphism is compatible with the
symmetries. -/
theorem derivedPullbackTensorIso_inv_braiding
    (M N : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    ((derivedPullbackTensorIso f).app (M, N)).inv ≫
        (derivedPullback f).map (canonicalBraidingHom Y.sheaf M N) =
      canonicalBraidingHom X.sheaf ((derivedPullback f).obj M)
          ((derivedPullback f).obj N) ≫
        ((derivedPullbackTensorIso f).app (N, M)).inv :=
  (Iso.inv_comp_eq _).2
    (((Iso.eq_comp_inv _).2 (derivedPullbackTensorIso_braiding f M N)).trans
      (Category.assoc _ _ _))

/-- The isomorphisms `Lf^* O_Y ≅ O_X` and `Lf^* M ⊗^L Lf^* O_Y ≅ Lf^*(M ⊗^L O_Y)` are compatible
with the right unitors. -/
theorem rightUnitorCoherence_canonical
    (W : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    canonicalRightUnitorHom X.sheaf ((derivedPullback f).obj W) =
      canonicalWhiskerLeft X.sheaf ((derivedPullback f).obj W)
          (derivedPullbackUnitIso f).inv ≫
        ((derivedPullbackTensorIso f).app (W, singleUnit Y)).inv ≫
          (derivedPullback f).map (canonicalRightUnitorHom Y.sheaf W) := by
  have hX : ∀ V : DerivedCategory
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X),
      ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso X).app V).hom =
        canonicalRightUnitorHom X.sheaf V :=
    derivedTensorRightUnitorNatIso_hom_app_eq_canonical X
  have hY : ∀ V : DerivedCategory
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y),
      ((DCAG.RingedSpace.derivedTensorRightUnitorNatIso Y).app V).hom =
        canonicalRightUnitorHom Y.sheaf V :=
    derivedTensorRightUnitorNatIso_hom_app_eq_canonical Y
  have h := DCAG.Cohomology.DerivedProjectionFormula.rightUnitorCoherence_unitObject f W
  rw [DCAG.Cohomology.DerivedProjectionFormula.uncurry_map_id_left, hX, hY] at h
  have h' : ((derivedPullbackTensorIso f).app (W, singleUnit Y)).hom ≫
      ((derivedTensorBifunctorOfSite X.sheaf).obj ((derivedPullback f).obj W)).map
          (derivedPullbackUnitIso f).hom ≫
        canonicalRightUnitorHom X.sheaf ((derivedPullback f).obj W) =
      (derivedPullback f).map (canonicalRightUnitorHom Y.sheaf W) := h
  simp only [canonicalWhiskerLeft]
  exact ((congrArg (fun g ↦ ((derivedTensorBifunctorOfSite X.sheaf).obj
        ((derivedPullback f).obj W)).map (derivedPullbackUnitIso f).inv ≫ g)
      ((Iso.inv_comp_eq _).2 h'.symm)).trans
    (Iso.inv_hom_id_assoc
      (((derivedTensorBifunctorOfSite X.sheaf).obj ((derivedPullback f).obj W)).mapIso
        (derivedPullbackUnitIso f))
      (canonicalRightUnitorHom X.sheaf ((derivedPullback f).obj W)))).symm

/-- For `M` in `D(O_Y)`, the isomorphisms `Lf^* O_Y ≅ O_X` and
`Lf^* O_Y ⊗^L Lf^* M ≅ Lf^*(O_Y ⊗^L M)` are compatible with the left unitors. -/
theorem derivedPullbackTensorIso_leftUnitor
    (M : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    canonicalLeftUnitorHom X.sheaf ((derivedPullback f).obj M) =
      canonicalWhiskerRight X.sheaf (derivedPullbackUnitIso f).inv
          ((derivedPullback f).obj M) ≫
        ((derivedPullbackTensorIso f).app (singleUnit Y, M)).inv ≫
          (derivedPullback f).map (canonicalLeftUnitorHom Y.sheaf M) :=
  @DCAG.CategoryTheory.Monoidal.left_unitality_of_braided
    _ _ (canonicalDerivedMonoidal Y.sheaf)
    (canonicalDerivedSymmetric Y.sheaf).toBraidedCategory
    _ _ (canonicalDerivedMonoidal X.sheaf)
    (canonicalDerivedSymmetric X.sheaf).toBraidedCategory
    (derivedPullback f) (derivedPullbackUnitIso f).symm
    (fun A B ↦ ((derivedPullbackTensorIso f).app (A, B)).symm)
    (derivedPullbackTensorIso_inv_braiding f) (rightUnitorCoherence_canonical f) M

end LeftUnitor

end DCAG.Cohomology.DerivedPullbackTensor

end
