/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWattsUnitor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.EilenbergWattsGeometricFactor
public import SchemeTheory.LimitsOfSchemes.Invertible

/-!
# Top-degree cohomology of `F ⊗ f^* M~`

In a top-degree base-change situation over an affine base `Spec R`,
`H^d(X', F ⊗ (f')^* M~) ≅ H^d(X', F) ⊗ M` for a quasi-coherent module `F`, naturally in `M`.

## Main definitions

* `DCAG.SheafOfModules.Invertible.tensorLeftFunctorObjUnitIso`: `F ⊗ 𝒪 ≅ F`.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.affineTopDegreeTensorCohomologyIso`: the isomorphism
  above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.TopDegreeBaseChange
open DCAG.Cohomology.AffineBase
open scoped ModuleCat.Algebra

universe v u w

noncomputable section

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The right unitor `F ⊗ 𝒪 ≅ F` of the sheafified tensor product. -/
def tensorLeftFunctorObjUnitIso (F : _root_.SheafOfModules.{w}
  (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (F))).obj
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
        ≅ F :=
  DCAG.SheafOfModules.Invertible.tensorLeftFunctorSwap O hO
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
        F ≪≫
    (DCAG.SheafOfModules.tensorLeftFunctorUnitIso O hO).app F

end DCAG.SheafOfModules.Invertible

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

variable (R : Type u) [CommRing R] (W : Over (Spec (CommRingCat.of R)))

/-- The module associated to `R` is the structure sheaf of `Spec R`. -/
def tildeFactorObjSelfIso :
    (tildeFactor R).obj (ModuleCat.of R R) ≅
      (show (Spec (CommRingCat.of R)).Modules from
        _root_.SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf) :=
  AlgebraicGeometry.tildeSelf (R := CommRingCat.of R)

/-- The pullback of the structure sheaf is the structure sheaf. -/
def pullbackFactorObjUnitIso :
    (pullbackFactor R W).obj
        (show (Spec (CommRingCat.of R)).Modules from
          _root_.SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf) ≅
      (show W.left.Modules from _root_.SheafOfModules.unit W.left.ringCatSheaf) :=
  AlgebraicGeometry.Scheme.Modules.pullbackUnitIso W.hom

/-- `F ⊗ 𝒪 ≅ F` for the functor `tensorFactor`. -/
def tensorFactorObjUnitIso (F : _root_.SheafOfModules.{u} W.left.ringCatSheaf) :
    (tensorFactor R W F).obj
      (show W.left.Modules from _root_.SheafOfModules.unit W.left.ringCatSheaf) ≅ F :=
  DCAG.SheafOfModules.Invertible.tensorLeftFunctorObjUnitIso W.left.presheaf
    (ringSheafCond W.left) F

/-- `F ⊗ (f')^* R~ ≅ F`. -/
def geometricFactorFormulaObjSelfIso (F : _root_.SheafOfModules.{u} W.left.ringCatSheaf) :
    (geometricFactorFormula R W F).obj (ModuleCat.of R R) ≅ (show W.left.Modules from F) :=
  (pullbackFactor R W ⋙ tensorFactor R W F).mapIso (tildeFactorObjSelfIso R) ≪≫
    (tensorFactor R W F).mapIso (pullbackFactorObjUnitIso R W) ≪≫
    tensorFactorObjUnitIso R W F

/-- `F ⊗ (f')^* R~ ≅ F` as quasi-coherent modules. -/
def geometricFactorObjSelfIso
    (F : (_root_.SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory) :
    (geometricFactor R W F).obj (ModuleCat.of R R) ≅ F :=
  (ObjectProperty.fullyFaithfulι
      (_root_.SheafOfModules.isQuasicoherent W.left.ringCatSheaf)).preimageIso
    (geometricFactorFormulaObjSelfIso R W F.obj)

section Cohomology

variable (d : ℕ)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

/-- The value at `R` of the functor `M ↦ H^d(X', F ⊗ (f')^* M~)` is `H^d(X', F)`. -/
def affineTopDegreeFunctorObjSelfIso
    (F : (_root_.SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory) :
    (affineTopDegreeFunctor R W d (geometricFactor R W F)).obj (ModuleCat.of R R) ≅
      (ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))).obj
        ((qcohCohomology W.left d).obj F) :=
  (qcohCohomology W.left d ⋙
    ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))).mapIso (geometricFactorObjSelfIso R W F)

/-- `H^d(X', F ⊗ (f')^* M~) ≅ H^d(X', F) ⊗ M`, naturally in the `R`-module `M`. -/
def affineTopDegreeTensorCohomologyIso
    (F : (_root_.SheafOfModules.isQuasicoherent W.left.ringCatSheaf).FullSubcategory)
    [QuasiCompact W.hom] [QuasiSeparated W.hom]
    (hvan : ∀ G : W.left.Modules, G.IsQuasicoherent →
      IsZero (((moduleGlobalSections W.left).rightDerivedPlus ((d : ℤ) + 1)).obj G)) :
    MonoidalCategory.tensorLeft
        ((ModuleCat.restrictScalars (algebraMap R Γ(W.left, ⊤))).obj
          ((qcohCohomology W.left d).obj F)) ≅
      affineTopDegreeFunctor R W d (geometricFactor R W F) :=
  (MonoidalCategory.curriedTensor (ModuleCat.{u} R)).mapIso
      (affineTopDegreeFunctorObjSelfIso R W d F).symm ≪≫
    affineTopDegreeTensorIso R W F d hvan

end Cohomology

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra

noncomputable section

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation

end
