/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroTensorFreeModuleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessFreeModuleUniverse
public import Preliminaries.ModulesOnSites.Presheaf.SliceCoproductTensor
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Extension by zero and the tensor product, for independent universes

Let `(C, O)` be a ringed site and `U` an object. Then `j_{U!}(G ⊗ F|_U) ≅ j_{U!}(G) ⊗ F` for a sheaf
of modules `G` on the slice over `U` and a sheaf of modules `F`. The modules lie in a universe that
contains the morphisms of `C`.

## Main definitions

* `DCAG.Sites.ExtensionByZero.FreeModuleUniverse.restrictionTensorIso`: this isomorphism.

## References

* [Stacks Project, Tag 0E8I](https://stacks.math.columbia.edu/tag/0E8I)
* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero.FreeModuleUniverse

universe a w v u

open DCAG.Sites.OverModules
open AlgebraicGeometry (RingedSite)
open DCAG.SheafOfModules.Tensor (ringSheaf sheafification sheafificationIso)
open AlgebraicGeometry.SheafOfModules.PresheafOfModules (tensorRight)
open DCAG.SheafOfModules.TensorColimits (tensorCommIso
  tensorSheafificationIsoGeneral)

/-! ### Tensoring and sheafification, at a free module universe -/

section SheafLevel

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}]
  [HasWeakSheafify J AddCommGrpCat.{a}]

/-- The sheafification of presheaves of modules over the presheaf of rings of `O`. -/
noncomputable abbrev sheafifyModules (O : Sheaf J CommRingCat.{w}) :
    PresheafOfModules.{a} (ringSheaf O).obj ⥤
      SheafOfModules.{a} (ringSheaf O) :=
  PresheafOfModules.sheafification.{a} (R := ringSheaf O)
    (𝟙 (ringSheaf O).obj)

/-- The functors `F ⊗ -` and `- ⊗ F` are isomorphic. -/
noncomputable def tensorLeftIsoSheafTensorRight (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{a} (ringSheaf O)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, a, a} O).obj F ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F :=
  NatIso.ofComponents
    (fun A => (sheafification O).mapIso ((tensorCommIso J O F.val).app A.val)) (by
      intro A B morphism
      exact (((sheafification O).map_comp _ _).symm.trans
        (congrArg (sheafification O).map
          ((tensorCommIso J O F.val).hom.naturality morphism.val))).trans
        ((sheafification O).map_comp _ _))

/-- The functor `- ⊗ F` commutes with sheafification. -/
noncomputable def tensorSheafificationIso (O : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{a} (ringSheaf O)) :
    sheafifyModules J O ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F ≅
      tensorRight (O := O.obj) F.val ⋙ sheafifyModules J O :=
  Functor.isoWhiskerLeft _ (tensorLeftIsoSheafTensorRight J O F).symm ≪≫
    (tensorSheafificationIsoGeneral J O F).symm ≪≫
    Functor.isoWhiskerRight (tensorCommIso J O F.val) _

end SheafLevel

/-! ### Extension by zero commutes with tensoring -/

section Sheaf

variable (X : RingedSite.{u, v, w}) (U : X.C) [UnivLE.{v, a}]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{a}]
  [HasWeakSheafify X.J AddCommGrpCat.{a}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{a}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{a}]

/-- Extension by zero of presheaves of modules from the slice over `U`, the left adjoint of
restriction. -/
noncomputable abbrev presheafExtendByZero :
    PresheafOfModules.{a} ((ringSheaf X.O).over U).obj ⥤
      PresheafOfModules.{a} (ringSheaf X.O).obj :=
  haveI := SheafOfModules.presheafOverRestriction_of_univLE.{a, w, v, u}
    (ringSheaf X.O) U
  PresheafOfModules.pullback.{a} (F := Over.forget U)
    (𝟙 ((ringSheaf X.O).over U) :
      (ringSheaf X.O).over U ⟶ (ringSheaf X.O).over U).hom

/-- The functor `- ⊗ G` on sheaves of modules on the slice site over `U`. -/
noncomputable abbrev sliceSheafTensorRight
    (G : SheafOfModules.{a} ((ringSheaf X.O).over U)) :
    SheafOfModules.{a} ((ringSheaf X.O).over U) ⥤
      SheafOfModules.{a} ((ringSheaf X.O).over U) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor (X.O.over U)).flip.obj G

/-- Extension by zero of sheaves of modules from the slice site over `U`. -/
@[sga "4 XVII 5.1.1" "partial"]
noncomputable abbrev extendByZero :
    SheafOfModules.{a} ((ringSheaf X.O).over U) ⥤
      SheafOfModules.{a} (ringSheaf X.O) :=
  haveI := SheafOfModules.sheafOverRestriction_of_univLE.{a, w, v, u}
    (ringSheaf X.O) U
  SheafOfModules.pullback.{a} (F := Over.forget U)
    (𝟙 ((ringSheaf X.O).over U))

/-- The isomorphism `j_{U!}(G) ⊗ F ≅ j_{U!}(G ⊗ F|_U)`, natural in `G`. -/
@[stacks 0E8I "for independent universes"]
noncomputable def restrictionTensorIso
    (F : SheafOfModules.{a} (ringSheaf X.O)) :
    extendByZero.{a} X U ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor X.O).flip.obj F ≅
      sliceSheafTensorRight.{a} X U (F.over U) ⋙ extendByZero.{a} X U := by
  haveI := SheafOfModules.sheafOverRestriction_of_univLE.{a, w, v, u}
    (ringSheaf X.O) U
  haveI := SheafOfModules.presheafOverRestriction_of_univLE.{a, w, v, u}
    (ringSheaf X.O) U
  let R := ringSheaf X.O
  let I := SheafOfModules.forget.{a} (R.over U)
  let P := presheafExtendByZero.{a} X U
  let S := sheafifyModules.{a} X.J X.O
  let S' := sheafifyModules.{a} (X.J.over U) (X.O.over U)
  let T := tensorRight (O := X.O.obj) F.val
  let T' := tensorRight (O := (X.O.over U).obj) (F.over U).val
  let β : P ≅ extensionFunctor.{v, u, w, a} R.obj U :=
    presheafPullbackIsoExtension.{a, w, v, u} R.obj U
  let γ : P ⋙ T ≅ T' ⋙ P :=
    Functor.isoWhiskerRight β T ≪≫ extensionTensorIso X.O.obj U F.val ≪≫
      Functor.isoWhiskerLeft T' β.symm
  let δ : S ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor X.O).flip.obj F ≅ T ⋙ S :=
    tensorSheafificationIso.{a} X.J X.O F
  let ε : S' ⋙ extendByZero.{a} X U ≅ P ⋙ S :=
    SheafOfModules.sheafificationCompPullback (𝟙 ((ringSheaf X.O).over U))
  exact Functor.isoWhiskerRight
      (SheafOfModules.pullbackIso (𝟙 ((ringSheaf X.O).over U)))
      ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).flip.obj F) ≪≫
    Functor.isoWhiskerLeft I (Functor.isoWhiskerLeft P δ) ≪≫
    Functor.isoWhiskerLeft I (Functor.isoWhiskerRight γ S) ≪≫
    Functor.isoWhiskerLeft I (Functor.isoWhiskerLeft T' ε.symm) ≪≫
    Functor.isoWhiskerLeft I (Functor.isoWhiskerLeft T'
      (Functor.isoWhiskerRight (sheafificationIso (X.O.over U)) (extendByZero.{a} X U)))

end Sheaf

end DCAG.Sites.ExtensionByZero.FreeModuleUniverse

end
