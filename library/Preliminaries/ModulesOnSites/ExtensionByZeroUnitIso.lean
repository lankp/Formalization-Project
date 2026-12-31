/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroUnitIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Limits.Lattice
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.ExtensionByZeroTensor
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism

/-!
# Restriction of the extension by zero, over a subterminal object

Let `(C, O)` be a ringed site with binary products and `U` an object for which `V ⟶ U × V` is an
isomorphism for every `V` over `U`, such as an open subset of a topological space. Then `j^* j_* =
id` and `j^* j_! = id` for the slice over `U`.

## Main definitions

* `DCAG.SheafOfModules.ExtensionByZero.restrictionPushforwardAdjunction`: the adjunction of `j^*`
  and `j_*`.

## Main results

* `DCAG.SheafOfModules.ExtensionByZero.isIso_restrictionPushforwardAdjunction_counit`: the counit
  `j^* j_* ⟶ id` is an isomorphism.
* `DCAG.SheafOfModules.ExtensionByZero.isIso_extensionByZeroAdjunction_unit`: the unit `id ⟶ j^*
  j_!` is an isomorphism.

## References

* [Stacks Project, Tag 03DI](https://stacks.math.columbia.edu/tag/03DI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

namespace DCAG.SheafOfModules.ExtensionByZero

universe u

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

/-- For open subsets `V ⊆ U` of a topological space, `V ⟶ U × V` is an isomorphism. -/
instance isIso_forgetAdjStar_unit_opens {T : Type u} [TopologicalSpace T] (U : Opens T) :
    IsIso (Over.forgetAdjStar U).unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro W
  exact ⟨Over.homMk (prod.snd : U ⨯ W.left ⟶ W.left) (Subsingleton.elim _ _),
    Over.OverMorphism.ext (Subsingleton.elim _ _), Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

section Generic

variable {C : Type u} [Category.{u} C] [HasBinaryProducts C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} (x : C)

/-- The functor `V ↦ x × V` on the slice over `x` is continuous. -/
instance isContinuous_forget_comp_star :
    (Over.forget x ⋙ Over.star x).IsContinuous (J.over x) (J.over x) :=
  Functor.isContinuous_comp _ _ _ J _

/-- The morphisms of sheaves of rings of `j_*` and `j^*` compose to the identity, up to the unit `V
⟶ x × V`. -/
lemma pushforwardOver_comp_eq [IsIso (Over.forgetAdjStar x).unit] :
    (𝟙 (R.over x) ≫ ((Over.forget x).sheafPushforwardContinuous RingCat.{u} (J.over x) J).map
        (_root_.SheafOfModules.pushforwardOver (R := R) x)) ≫
      (Functor.sheafPushforwardContinuousNatTrans (asIso (Over.forgetAdjStar x).unit).hom
        RingCat.{u} (J.over x) (J.over x)).app (R.over x) = 𝟙 _ := by
  ext1
  refine NatTrans.ext (funext fun y => ?_)
  have h : ((Over.forgetAdjStar x).unit.app y.unop).left ≫
      (prod.snd : x ⨯ y.unop.left ⟶ y.unop.left) = 𝟙 _ := by
    rw [Over.forgetAdjStar_unit_app_left]
    exact prod.lift_snd _ _
  exact (R.obj.map_comp _ _).symm.trans ((congrArg (fun f => R.obj.map f.op) h).trans
    (R.obj.map_id _))

/-- The composite `j^* j_*` is the identity, if `V ⟶ x × V` is an isomorphism for every `V` over
`x`. -/
noncomputable def pushforwardOverRestrictIso [IsIso (Over.forgetAdjStar x).unit] :
    _root_.SheafOfModules.pushforward.{u} (_root_.SheafOfModules.pushforwardOver (R := R) x) ⋙
      _root_.SheafOfModules.pushforward.{u} (𝟙 (R.over x)) ≅ 𝟭 _ :=
  _root_.SheafOfModules.pushforwardComp (𝟙 (R.over x))
      (_root_.SheafOfModules.pushforwardOver (R := R) x) ≪≫
    _root_.SheafOfModules.pushforwardNatIso _ (asIso (Over.forgetAdjStar x).unit) ≪≫
    _root_.SheafOfModules.pushforwardCongr (pushforwardOver_comp_eq x) ≪≫
    _root_.SheafOfModules.pushforwardId _

end Generic

variable (X : RingedSite.{u, u, u}) (U : X.C) [HasBinaryProducts X.C]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction to the slice site over `U` is left adjoint to the pushforward `j_*`. -/
@[ega "IV 11.9.17" "more general", sga "4 IV 14.2" "j^* ⊣ j_*"]
noncomputable def restrictionPushforwardAdjunction :
    _root_.SheafOfModules.overFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) U ⊣
      _root_.SheafOfModules.pushforward.{u}
        (_root_.SheafOfModules.pushforwardOver
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U) :=
  _root_.SheafOfModules.overPushforwardOverAdj U

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The counit `j^* j_* ⟶ id` is an isomorphism, if `V ⟶ U × V` is one for every `V` over `U`. -/
theorem isIso_restrictionPushforwardAdjunction_counit [IsIso (Over.forgetAdjStar U).unit] :
    IsIso (restrictionPushforwardAdjunction X U).counit :=
  (restrictionPushforwardAdjunction X U).isIso_counit_of_iso
    (pushforwardOverRestrictIso (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) U)

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(X.J.over U).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The unit `id ⟶ j^* j_!` is an isomorphism, if `V ⟶ U × V` is one for every `V` over `U`. -/
theorem isIso_extensionByZeroAdjunction_unit [IsIso (Over.forgetAdjStar U).unit] :
    IsIso (extensionByZeroAdjunction X U).unit := by
  have := isIso_restrictionPushforwardAdjunction_counit X U
  exact (Adjunction.Triple.isIso_unit_iff_isIso_counit
    ⟨extensionByZeroAdjunction X U, restrictionPushforwardAdjunction X U⟩).2 inferInstance

end DCAG.SheafOfModules.ExtensionByZero
