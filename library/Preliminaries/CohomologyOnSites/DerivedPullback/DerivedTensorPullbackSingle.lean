/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedTensorPullbackSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a shorter construction from one
K-flat resolution; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleLeftComplex

/-!
# The derived tensor product of a module with a derived pull-back

Let `f : X ⟶ Y` be a morphism of ringed topoi, `𝒢` an `O_X`-module and `ℱ` an `O_Y`-module. If the
functor `𝒩 ↦ 𝒢 ⊗ f^*𝒩` is left exact, then `𝒢 ⊗^L Lf^*ℱ ≅ (𝒢 ⊗ f^*ℱ)[0]`.

For the proof let `P ⟶ ℱ` be a quasi-isomorphism from a K-flat complex of flat modules. Then `f^*P`
is K-flat and represents `Lf^*ℱ`, so `𝒢 ⊗^L Lf^*ℱ` is the class of `𝒢 ⊗ f^*P`. The exact functor
`𝒩 ↦ 𝒢 ⊗ f^*𝒩` preserves the quasi-isomorphism `P ⟶ ℱ`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedTensorPullbackSingleIso`: the isomorphism.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe u c c'

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X : RingedTopos.{u, c, u}} {Y : RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  (f : RingedToposHom X Y)
  (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)

/-- The functor `𝒩 ↦ 𝒢 ⊗ f^*𝒩`. -/
abbrev tensorPullback (G : SheafOfModules.{u} (ringSheaf X.O)) :
    SheafOfModules.{u} (ringSheaf Y.O) ⥤ SheafOfModules.{u} (ringSheaf X.O) :=
  f.toModulesHom.pullbackModules ⋙ (sheafTensor X.O).obj G

omit [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] in
/-- The functor `𝒩 ↦ 𝒢 ⊗ f^*𝒩` is right exact. -/
theorem preservesFiniteColimits_tensorPullback (G : SheafOfModules.{u} (ringSheaf X.O)) :
    PreservesFiniteColimits (tensorPullback f G) := by
  have := DCAG.SheafOfModules.preservesFiniteColimits_sheafTensorObj X.O G
  have : PreservesColimitsOfSize.{0, 0} f.toModulesHom.pullbackModules :=
    (RingedToposHom.pullbackAdjPushforwardModules f).leftAdjoint_preservesColimits
  exact comp_preservesFiniteColimits _ _

/-- The isomorphism `𝒢 ⊗^L Lf^*P ≅ 𝒢 ⊗ f^*P` for a K-flat complex `P` of flat modules. -/
def derivedTensorPullbackIso (G : SheafOfModules.{u} (ringSheaf X.O))
    {P : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ}
    (hP : CochainComplex.KFlatBifunctor.KFlat (sheafTensor Y.O) P)
    (hP' : ∀ i : ℤ, SheafOfModules.IsFlat.{u, c', u, u} (O := Y.O) (P.X i)) :
    (TX.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj G)).obj
        ((derivedPullback f).obj (DerivedCategory.Q.obj P)) ≅
      DerivedCategory.Q.obj
        (((tensorPullback f G).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  (TX.tensor.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app G)).app _ ≪≫
    (TX.tensor.obj _).mapIso (flatPullbackIso f P hP hP') ≪≫
    TX.comparisonRight _ _ (kFlat_pullbackComplex' f P hP hP') ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapBifunctorSingleLeftIso _ G _ ≪≫
      (Functor.mapHomologicalComplexCompIso (F := f.toModulesHom.pullbackModules)
        (G := (sheafTensor X.O).obj G) (H := tensorPullback f G) (Iso.refl _)
          (ComplexShape.up ℤ)).app P)

/-- **The isomorphism `𝒢 ⊗^L Lf^*ℱ ≅ (𝒢 ⊗ f^*ℱ)[0]`**, if `𝒩 ↦ 𝒢 ⊗ f^*𝒩` is left exact. -/
def derivedTensorPullbackSingleIso (G : SheafOfModules.{u} (ringSheaf X.O))
    [PreservesFiniteLimits (tensorPullback f G)] (F : SheafOfModules.{u} (ringSheaf Y.O)) :
    (TX.tensor.obj ((DerivedCategory.singleFunctor _ 0).obj G)).obj
        ((derivedPullback f).obj ((DerivedCategory.singleFunctor _ 0).obj F)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((tensorPullback f G).obj F) :=
  have h := DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution Y.O
    ((CochainComplex.singleFunctor _ 0).obj F)
  let s := h.choose_spec.choose
  have hs : QuasiIso s := h.choose_spec.choose_spec.2.2.1
  have := preservesFiniteColimits_tensorPullback f G
  have : IsIso (DerivedCategory.Q.map s) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hs
  have : IsIso (DerivedCategory.Q.map
      (((tensorPullback f G).mapHomologicalComplex (ComplexShape.up ℤ)).map s)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
      (HomologicalComplex.quasiIso_map_of_preservesHomology s _)
  (TX.tensor.obj _).mapIso ((derivedPullback f).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app F ≪≫
        (asIso (DerivedCategory.Q.map s)).symm)) ≪≫
    derivedTensorPullbackIso f TX G h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1 ≪≫
    asIso (DerivedCategory.Q.map
      (((tensorPullback f G).mapHomologicalComplex (ComplexShape.up ℤ)).map s)) ≪≫
    DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (tensorPullback f G) _ 0).app F) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app ((tensorPullback f G).obj F)).symm

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
