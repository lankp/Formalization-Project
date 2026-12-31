/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackSingleUnit.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; joined; degree `0` as a case of
degree `q`; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceShiftedUnit
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit

/-!
# The derived pull-back of the structure sheaf

Let `f : X ⟶ Y` be a morphism of ringed topoi and `q` an integer. The complex `O_Y[-q]`, with `O_Y`
in degree `q`, is a K-flat complex of flat modules. So `Lf^*(O_Y[-q])` is the class of
`f^*(O_Y[-q])`, and `f^*O_Y ≅ O_X` gives `Lf^*(O_Y[-q]) ≅ O_X[-q]`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackSingleUnitIso`: `f^*(O_Y[-q]) ≅ O_X[-q]`.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackSingleUnitIso`:
  `Lf^*(O_Y[-q]) ≅ O_X[-q]`.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackUnitIsoGeneral`: `Lf^*O_Y ≅ O_X`.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules (singleUnitComplex isKFlat_singleUnitComplex isFlat_unit isFlat_of_isZero)
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex)
open DCAG.Sheaves.RingedToposModules (pullbackModulesObjUnitIso)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c'

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

section Flat

variable {Y : RingedTopos.{u, c', u}} [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The terms of the complex `O_Y[-q]` are flat. -/
theorem isFlat_singleUnitComplex_X (q j : ℤ) :
    SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) ((singleUnitComplex Y.O q).X j) := by
  by_cases hj : j = q
  · subst hj
    exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso _
      (HomologicalComplex.singleObjXSelf _ _ _).symm (isFlat_unit Y.O)
  · exact isFlat_of_isZero Y.O
      (HomologicalComplex.isZero_single_obj_X _ q _ j hj)

/-- The terms of the complex `O_Y[0]` are flat. -/
theorem isFlat_single_unit_X (j : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O)
      (((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (_root_.SheafOfModules.unit (ringSheaf Y.O))).X j) :=
  isFlat_singleUnitComplex_X 0 j

end Flat

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `f^*(O_Y[-q]) ≅ O_X[-q]` of complexes. -/
def pullbackSingleUnitIso (f : RingedToposHom X Y) (q : ℤ) :
    (pullbackComplex f).obj (singleUnitComplex Y.O q) ≅ singleUnitComplex X.O q :=
  (HomologicalComplex.singleMapHomologicalComplex f.toModulesHom.pullbackModules
      (ComplexShape.up ℤ) q).app _ ≪≫
    (HomologicalComplex.single _ (ComplexShape.up ℤ) q).mapIso
      (pullbackModulesObjUnitIso f.toModulesHom).symm

omit [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- In degree `q`, the isomorphism `f^*(O_Y[-q]) ≅ O_X[-q]` is `f^*O_Y ≅ O_X`. -/
@[reassoc]
lemma pullbackSingleUnitIso_hom_f_self (f : RingedToposHom X Y) (q : ℤ) :
    (pullbackSingleUnitIso f q).hom.f q ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q
          (_root_.SheafOfModules.unit (ringSheaf X.O))).hom =
      f.toModulesHom.pullbackModules.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q
          (_root_.SheafOfModules.unit (ringSheaf Y.O))).hom ≫
        (pullbackModulesObjUnitIso f.toModulesHom).inv := by
  simp [pullbackSingleUnitIso, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self]

variable [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] (f : RingedToposHom X Y)

/-- The isomorphism `Lf^*(O_Y[-q]) ≅ O_X[-q]`: the complex `O_Y[-q]` is K-flat with flat terms, and
`f^*(O_Y[-q]) ≅ O_X[-q]`. -/
def derivedPullbackSingleUnitIso (q : ℤ) :
    (derivedPullback f).obj (DerivedCategory.Q.obj (singleUnitComplex Y.O q)) ≅
      DerivedCategory.Q.obj (singleUnitComplex X.O q) :=
  flatPullbackIso f _ (isKFlat_singleUnitComplex Y.O q) (isFlat_singleUnitComplex_X q) ≪≫
    DerivedCategory.Q.mapIso (pullbackSingleUnitIso f q)

/-- The isomorphism `Lf^*O_Y ≅ O_X`. -/
def derivedPullbackUnitIsoGeneral :
    (derivedPullback f).obj ((DerivedCategory.singleFunctor _ 0).obj
        (_root_.SheafOfModules.unit (ringSheaf Y.O))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (_root_.SheafOfModules.unit (ringSheaf X.O)) :=
  derivedPullbackSingleUnitIso f 0

/-- The isomorphism `Lf^*O_Y ≅ O_X` is `Lf^*O_Y ≅ f^*(O_Y[0])` followed by
`f^*(O_Y[0]) ≅ O_X[0]`. -/
lemma derivedPullbackUnitIsoGeneral_hom :
    (derivedPullbackUnitIsoGeneral f).hom =
      (flatPullbackIso f _ (isKFlat_singleUnitComplex Y.O 0) (isFlat_singleUnitComplex_X 0)).hom ≫
        DerivedCategory.Q.map (pullbackSingleUnitIso f 0).hom := rfl

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
