/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackSheafTensorUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackRightUnitality

/-!
# The right unitor of the strict structure is the unit law of `⊗_O`, and its pullback

Let `O` be a sheaf of commutative rings on a site, with sections in a universe `w` independent of
the two universes of the site. The right unitor `F ⊗ O ≅ F` of the strict monoidal structure
`DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf` (the structure of Tag 01CA whose tensor
product is the tensor product sheaf on the nose) is the unit law
`DCAG.SheafOfModules.sheafTensorUnitIsoFreeSections` of the tensor bifunctor of Tag 06YM: both
are the sheafification of the presheaf right unitor followed by the counit of sheafification.

For a morphism of ringed topoi this reads the right-unitality coherence of Tag 03EL,
`DCAG.SheafOfModules.RingedToposPullback.rightUnitality`, at the tensor bifunctor of Tag 06YM.

## Main results

* `DCAG.SheafOfModules.Strict.rightUnitor_hom_eq_sheafTensorUnitIsoFreeSections`.
* `DCAG.SheafOfModules.RingedToposPullback.pullbackModules_map_sheafTensorUnitIsoFreeSections`.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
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
/-- The counit of `DCAG.SheafOfModules.Tensor.sheafificationAdjunction` is the counit of
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction` after the identification
`DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso` of the two right adjoints. -/
private lemma sheafificationAdjunction_counit_app
    (F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).counit.app F =
      (DCAG.SheafOfModules.Tensor.sheafification O).map
          ((DCAG.SheafOfModules.Tensor.forgetCompRestrictScalarsIdIso O).hom.app F) ≫
        (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction O).counit.app F := by
  simp [DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction, Adjunction.ofNatIsoRight]

/-- **The right unitor of the strict monoidal structure is the unit law of `⊗_O`**, at a free
universe of the sections: `ρ_F` is `DCAG.SheafOfModules.sheafTensorUnitIsoFreeSections O F`. -/
theorem rightUnitor_hom_eq_sheafTensorUnitIsoFreeSections
    (F : _root_.SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf O))) :
    (ρ_ F).hom = (DCAG.SheafOfModules.sheafTensorUnitIsoFreeSections O F).hom := by
  refine (congrArg Iso.hom (DCAG.SheafOfModules.rightUnitor_eq_tensorSheafRightUnitor O.obj
    (TensorEncodings.isSheaf_structureRingPresheaf O) F)).trans ?_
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

/-- **The right-unitality coherence of Tag 03EL for the unit law of `⊗_O`**:
`f^*(F ⊗ O_D ≅ F)` is the comparison of Tag 03EL followed by `f^*F ⊗ ν` for the unit comparison
`ν : f^*O_D ≅ O_C` and by the unit law of `f^*F`. This is
`DCAG.SheafOfModules.RingedToposPullback.rightUnitality` read at the tensor bifunctor of
Tag 06YM. -/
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

end
