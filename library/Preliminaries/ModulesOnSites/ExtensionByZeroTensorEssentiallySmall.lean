/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroTensorEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionPreservesInjectivesEssentiallySmall
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionTensor
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits

/-!
# Extension by zero and the tensor product, for an essentially small site

Let `(C, O)` be a ringed site whose category is essentially small and `U` an object. Then `j_{U!}(G
⊗ F|_U) ≅ j_{U!}(G) ⊗ F` for a sheaf of modules `G` on the slice over `U` and a sheaf of modules
`F`.

## Main definitions

* `DCAG.Sites.ExtensionByZero.OfEssentiallySmall.restrictionTensorIso`: this isomorphism.

## References

* [Stacks Project, Tag 0E8I](https://stacks.math.columbia.edu/tag/0E8I)
* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace DCAG.Sites.ExtensionByZero.OfEssentiallySmall

universe u c

open DCAG.Sites.OverModules
open AlgebraicGeometry (RingedSite)
open DCAG.SheafOfModules.Tensor (ringSheaf)
open AlgebraicGeometry.SheafOfModules.PresheafOfModules (tensorRight)
open DCAG.SheafOfModules.TensorColimits (tensorCommIso tensorSheafificationIsoGeneral)

attribute [local instance] Classical.decEq

/-! ### Tensoring and sheafification, at independent universes for the site -/

section SheafLevel

variable {C : Type c} [Category.{u} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify J AddCommGrpCat.{u}]

/-- The sheafification of presheaves of modules over the presheaf of rings of `O`. -/
noncomputable abbrev sheafifyModules (O : Sheaf J CommRingCat.{u}) :
    PresheafOfModules.{u} (ringSheaf O).obj ⥤
      SheafOfModules.{u} (ringSheaf O) :=
  PresheafOfModules.sheafification.{u} (R := ringSheaf O)
    (𝟙 (ringSheaf O).obj)

/-- The functors `F ⊗ -` and `- ⊗ F` are isomorphic. -/
noncomputable def tensorLeftIsoSheafTensorRight (O : Sheaf J CommRingCat.{u})
    (F : SheafOfModules.{u} (ringSheaf O)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} O).obj F ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F :=
  NatIso.ofComponents
    (fun A => (DCAG.SheafOfModules.Tensor.sheafification O).mapIso
      ((tensorCommIso J O F.val).app A.val))
    fun f => ((Functor.isoWhiskerRight (tensorCommIso J O F.val)
      (DCAG.SheafOfModules.Tensor.sheafification O)).hom.naturality f.val)

/-- The functor `- ⊗ F` is the objectwise tensor product with `F`, followed by sheafification. -/
noncomputable def sheafifyTensorRightIsoSheafTensorRight (O : Sheaf J CommRingCat.{u})
    (F : SheafOfModules.{u} (ringSheaf O)) :
    SheafOfModules.forget _ ⋙ presheafTensorRight (O := O.obj) F.val ⋙ sheafifyModules J O ≅
      (DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} O).flip.obj F :=
  NatIso.ofComponents (fun _ => (DCAG.SheafOfModules.Tensor.sheafificationIso O).app _)
    fun f => (DCAG.SheafOfModules.Tensor.sheafificationIso O).hom.naturality
      ((presheafTensorRight (O := O.obj) F.val).map f.val)

/-- The functor `- ⊗ F` commutes with sheafification. -/
noncomputable def tensorSheafificationIso (O : Sheaf J CommRingCat.{u})
    (F : SheafOfModules.{u} (ringSheaf O)) :
    sheafifyModules J O ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj F ≅
      presheafTensorRight (O := O.obj) F.val ⋙ sheafifyModules J O :=
  Functor.isoWhiskerLeft _ (tensorLeftIsoSheafTensorRight J O F).symm ≪≫
    (tensorSheafificationIsoGeneral J O F).symm ≪≫
    Functor.isoWhiskerRight (tensorCommIso J O F.val) _

end SheafLevel

/-! ### Extension by zero commutes with tensoring -/

section Tensor

variable {C : Type c} [Category.{u} C] [EssentiallySmall.{u} C]

/-- Extension by zero of presheaves of modules from the slice over `U`, the left adjoint of
restriction. -/
noncomputable abbrev presheafExtendByZero (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})
    (U : C) :
    PresheafOfModules.{u} (R.over U).obj ⥤ PresheafOfModules.{u} R.obj :=
  haveI := presheafRestrictionSheafIsRightAdjoint J R U
  PresheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 (R.over U) : R.over U ⟶ R.over U).hom

/-- Extension by zero of presheaves of modules is given by direct sums over the morphisms to `U`. -/
noncomputable def presheafExtendByZeroIsoExtension (J : GrothendieckTopology C)
    (R : Sheaf J RingCat.{u}) (U : C) :
    presheafExtendByZero J R U ≅ FormulaExtension.extensionFunctor R.obj U :=
  haveI := presheafRestrictionSheafIsRightAdjoint J R U
  Adjunction.leftAdjointUniq (PresheafOfModules.pullbackPushforwardAdjunction _)
    (FormulaExtension.extensionAdjunction R.obj U)

end Tensor

section Sheaf

variable (X : RingedSite.{c, u, u}) [EssentiallySmall.{u} X.C] (U : X.C)
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]

/-- The functor `- ⊗ G` on sheaves of modules on the slice site over `U`. -/
noncomputable abbrev sliceSheafTensorRight
    (G : SheafOfModules.{u} ((ringSheaf X.O).over U)) :
    SheafOfModules.{u} ((ringSheaf X.O).over U) ⥤
      SheafOfModules.{u} ((ringSheaf X.O).over U) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor (X.O.over U)).flip.obj G

/-- Extension by zero of sheaves of modules from the slice site over `U`. -/
@[sga "4 XVII 5.1.1" "partial"]
noncomputable abbrev extendByZero :
    SheafOfModules.{u} ((ringSheaf X.O).over U) ⥤
      SheafOfModules.{u} (ringSheaf X.O) :=
  haveI := sheafRestrictionIsRightAdjoint X.J (ringSheaf X.O) U
  SheafOfModules.pullback.{u} (F := Over.forget U)
    (𝟙 ((ringSheaf X.O).over U))

/-- The isomorphism `j_{U!}(G) ⊗ F ≅ j_{U!}(G ⊗ F|_U)`, natural in `G`. -/
@[stacks 0E8I "for an essentially small site"]
noncomputable def restrictionTensorIso
    (F : SheafOfModules.{u} (ringSheaf X.O)) :
    extendByZero X U ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor X.O).flip.obj F ≅
      sliceSheafTensorRight X U (F.over U) ⋙ extendByZero X U := by
  haveI := sheafRestrictionIsRightAdjoint X.J (ringSheaf X.O) U
  haveI := presheafRestrictionSheafIsRightAdjoint X.J (ringSheaf X.O) U
  let R := ringSheaf X.O
  let I := SheafOfModules.forget.{u} (R.over U)
  let P := presheafExtendByZero X.J R U
  let S := sheafifyModules X.J X.O
  let S' := sheafifyModules (X.J.over U) (X.O.over U)
  let T := presheafTensorRight (O := X.O.obj) F.val
  let T' := presheafTensorRight (O := (X.O.over U).obj) (F.over U).val
  let β : P ≅ FormulaExtension.extensionFunctor R.obj U :=
    presheafExtendByZeroIsoExtension X.J R U
  let γ : P ⋙ T ≅ T' ⋙ P :=
    Functor.isoWhiskerRight β T ≪≫ FormulaExtension.extensionTensorIso X.O.obj U F.val ≪≫
      Functor.isoWhiskerLeft T' β.symm
  let δ : S ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor X.O).flip.obj F ≅ T ⋙ S :=
    tensorSheafificationIso X.J X.O F
  let ε : S' ⋙ extendByZero X U ≅ P ⋙ S :=
    SheafOfModules.sheafificationCompPullback (𝟙 ((ringSheaf X.O).over U))
  exact Functor.isoWhiskerRight
      (SheafOfModules.pullbackIso (𝟙 ((ringSheaf X.O).over U)))
      ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).flip.obj F) ≪≫
    Functor.isoWhiskerLeft I (Functor.isoWhiskerLeft P δ) ≪≫
    Functor.isoWhiskerLeft I (Functor.isoWhiskerRight γ S) ≪≫
    Functor.isoWhiskerLeft I (Functor.isoWhiskerLeft T' ε.symm) ≪≫
    Functor.isoWhiskerRight
      (sheafifyTensorRightIsoSheafTensorRight (X.J.over U) (X.O.over U) (F.over U))
      (extendByZero X U)

end Sheaf

end DCAG.Sites.ExtensionByZero.OfEssentiallySmall

end
