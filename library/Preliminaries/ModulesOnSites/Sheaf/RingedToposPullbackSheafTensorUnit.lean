/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackSheafTensorUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictBifunctor
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackRightUnitality
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.TensorUnit
import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence

/-!
# The right unitor and the isomorphism `F ⊗ O ≅ F`

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace DCAG.SheafOfModules.Strict

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})

attribute [local instance] monoidalUnderlyingRingSheaf

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The counits of the two adjunctions of sheafification agree. -/
private lemma sheafificationAdjunction_counit_app
    (F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).counit.app F =
      (DCAG.SheafOfModules.Tensor.sheafification O).map
          ((DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso O).hom.app F) ≫
        (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).counit.app F := by
  simp [DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction, Adjunction.ofNatIsoRight]

/-- The right unitor of the strict monoidal structure is the isomorphism `F ⊗ O ≅ F`. -/
theorem rightUnitor_hom_eq_sheafTensorUnitIsoFreeSections
    (F : _root_.SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf O))) :
    (ρ_ F).hom = (DCAG.SheafOfModules.sheafTensorUnitIsoFreeSections O F).hom := by
  refine (congrArg Iso.hom (DCAG.SheafOfModules.rightUnitor_eq_tensorSheafRightUnitor O.obj
    (isSheaf_ringPresheaf O) F)).trans ?_
  refine (congrArg (_ ≫ ·) (sheafificationAdjunction_counit_app O F)).trans ?_
  exact ((DCAG.SheafOfModules.Tensor.sheafification O).map_comp_assoc _ _ _).symm

end DCAG.SheafOfModules.Strict

namespace DCAG.SheafOfModules.RingedToposPullback

open AlgebraicGeometry DCAG.Sheaves.RingedToposModules

universe v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y)

attribute [local instance] Strict.monoidalUnderlyingRingSheaf

/-- The pullback of `F ⊗ O_D ≅ F` is `f^* F ⊗ O_C ≅ f^* F`, after `f^*(F ⊗ O_D) ≅ f^* F ⊗ f^* O_D`.
-/
theorem pullbackModules_map_sheafTensorUnitIsoFreeSections
    (F : _root_.SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :
    f.pullbackModules.map (DCAG.SheafOfModules.sheafTensorUnitIsoFreeSections Y.O F).hom =
      (DCAG.SheafOfModules.pullbackTensorIso f).hom.app
          (F, _root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj (f.pullbackModules.obj F)).map
            (pullbackModulesObjUnitIso f).inv ≫
          (DCAG.SheafOfModules.sheafTensorUnitIsoFreeSections X.O
            (f.pullbackModules.obj F)).hom := by
  have h := rightUnitality f F
  rw [Strict.rightUnitor_hom_eq_sheafTensorUnitIsoFreeSections,
    Strict.rightUnitor_hom_eq_sheafTensorUnitIsoFreeSections,
    Strict.whiskerLeft_eq_tensorSheafBifunctor_map, CategoryTheory.Functor.map_id,
    NatTrans.id_app, Category.id_comp] at h
  exact h

end DCAG.SheafOfModules.RingedToposPullback
