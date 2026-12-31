/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorRaisedRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Pullback
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Descent
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorLocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.FaithfullyFlatDescent
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import Preliminaries.Topology.Separation.IsolatedPoint

/-!
# The tensor product commutes with restriction to an object
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct

universe u v w z

namespace DCAG.SheafOfModules.TensorRaised

open DCAG.SheafOfModules.UliftTensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The restriction of presheaves of modules to an object. -/
noncomputable abbrev presheafRestrictionRaised (O : Cᵒᵖ ⥤ CommRingCat.{w}) (V : C) :
    PresheafOfModules.{z} (O ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{z} (((Over.forget V).op ⋙ O) ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.pushforward.{z} (F := Over.forget V)
    (𝟙 (((Over.forget V).op ⋙ O) ⋙ forget₂ CommRingCat.{w} RingCat.{w}))

/-- The tensor product of presheaves of modules commutes with restriction to an object. -/
noncomputable def presheafTensorRestrictIso (O : Cᵒᵖ ⥤ CommRingCat.{w}) (V : C)
    (A B : PresheafOfModules.{z} (O ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules.tensorObj (O := (Over.forget V).op ⋙ O)
        ((presheafRestrictionRaised.{u, v, w, z} O V).obj A)
        ((presheafRestrictionRaised.{u, v, w, z} O V).obj B) ≅
      (presheafRestrictionRaised.{u, v, w, z} O V).obj
        (PresheafOfModules.tensorObj (O := O) A B) :=
  PresheafOfModules.isoMk (fun _ ↦ Iso.refl _)
    (by intro X Y f; exact ModuleCat.tensor_ext fun x y ↦ rfl)

/-- The tensor product of sheaves of modules commutes with restriction to an object. -/
noncomputable def tensorOverRaisedIso (R : Sheaf J CommRingCat.{w}) (V : C)
    [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify (J.over V) AddCommGrpCat.{z}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{z}]
    (A B : SheafOfModules.{z} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := J)) R)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{max u v, v, w, z, z} (R.over V)).obj (A.over V)).obj
        (B.over V) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} R).obj A).obj B).over V :=
  let L := presheafRestrictionRaised.{u, v, w, z} R.obj V
  let TAB : PresheafOfModules.{z} (R.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) :=
    PresheafOfModules.tensorObj (O := R.obj) A.val B.val
  let η :=
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).unit.app TAB
  haveI := isLocallyInjective_sheafificationForgetAdjunction_unit_app R TAB
  haveI := isLocallySurjective_sheafificationForgetAdjunction_unit_app R TAB
  isoOfLocallyBijective
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction (R.over V)).unit.app
      (PresheafOfModules.tensorObj (O := (Over.forget V).op ⋙ R.obj)
        (L.obj A.val) (L.obj B.val)))
    (L.map η)
    (isLocallyInjective_sheafificationForgetAdjunction_unit_app _ _)
    (isLocallySurjective_sheafificationForgetAdjunction_unit_app _ _)
    (Presheaf.isLocallyInjective_whisker (J.over V) J (Over.forget V)
      ((PresheafOfModules.toPresheaf _).map η))
    (Presheaf.isLocallySurjective_whisker (J.over V) J (Over.forget V)
      ((PresheafOfModules.toPresheaf _).map η))
    (presheafTensorRestrictIso.{u, v, w, z} R.obj V A.val B.val)

end DCAG.SheafOfModules.TensorRaised
