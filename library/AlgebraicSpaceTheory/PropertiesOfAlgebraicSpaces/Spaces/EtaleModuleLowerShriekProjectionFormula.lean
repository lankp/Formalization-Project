/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModuleLowerShriekProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackSlice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackTensorSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtale
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallInternalHomPushforward
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorIsoSections
public import SchemeTheory.Descent.LocalProperties.Regular
public meta import Preliminaries.HomologicalAlgebra.HEqCongr

/-!
# The projection formula for extension by zero along an étale morphism

For an étale morphism `a : X' ⟶ X` of algebraic spaces, the projection map
`AlgebraicGeometry.Space.etaleModuleLowerShriekProjectionMap` is built from the compatibility of
pullback with tensor products for the morphism of small étale ringed topoi, read on étale
restrictions `a^*M = M|_{X'}` through
`AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback`.

## Main results

* `DerivedPullbackOfToposHom.pullbackTensorIsoOfIso_inv_val_app_toSheafify_pushforward`, in the
  namespace `DCAG.Cohomology`: the generic statement, for a morphism of ringed topoi whose pullback
  is identified with a pushforward compatibly with the units `m ↦ 1 ⊗ m` of extension of scalars.
* `AlgebraicGeometry.Space.etaleModulePullback_restrFun_hom_existsUnique`: morphisms of restricted
  modules over a slice of `X'` are morphisms over the slice of `X` at the composite chart.
* `AlgebraicGeometry.Space.isIso_etaleModuleLowerShriekProjectionMap`: the projection map
  `a_!(A ⊗ a^*M) ⟶ a_!A ⊗ M` is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.SheafOfModules
open DCAG.PresheafOfModules.InternalHom

/-- Equality of two terms that are heterogeneously equal to the two sides of an equality. -/
private theorem eq_of_heq_of_eq_of_heq {α β : Sort _} {x y : α} {a b : β} (h₁ : HEq x a)
    (h : a = b) (h₂ : HEq b y) : x = y :=
  eq_of_heq (h₁.trans ((heq_of_eq h).trans h₂))

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

universe c u

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf

variable {X Y : RingedTopos.{u, c, u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  (f : AlgebraicGeometry.RingedToposHom X Y)

omit [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] in
/-- If the inverse image along `f` is identified with the pushforward along a continuous functor
`F`, compatibly with an isomorphism `ε : f⁻¹ ≅ F_*` on the units `m ↦ 1 ⊗ m` of extension of
scalars, then the inverse of the comparison `f^*(M ⊗ N) ≅ f^*M ⊗ f^*N` sends the class of `x ⊗ y`
over `U` to the class of `x ⊗ y` over `F U`. -/
theorem pullbackTensorIsoOfIso_inv_val_app_toSheafify_pushforward
    (F : X.C ⥤ Y.C) [F.IsContinuous X.J Y.J]
    (ε : f.toRingedToposModulesHom.toToposHom.inverseImage ≅
      F.sheafPushforwardContinuous (Type u) X.J Y.J)
    (φ : (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⟶
      (F.sheafPushforwardContinuous RingCat.{u} X.J Y.J).obj
        ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (e₁ : f.toModulesHom.pullbackModules ≅ f.toRingedToposModulesHom.pullbackModules)
    (he₁ : e₁ = eqToIso (congrArg (fun g : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y ↦
      g.pullbackModules)
        (AlgebraicGeometry.RingedToposHom.toModulesHom_eq_toRingedToposModulesHom f)))
    (e : f.toRingedToposModulesHom.pullbackModules ≅ _root_.SheafOfModules.pushforward.{u} φ)
    (he : ∀ (G : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
      (U : X.Cᵒᵖ)
      (m : ((inverseImageModules f.toRingedToposModulesHom.toToposHom
        ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).obj G).val.obj U),
      (e.hom.app G).val.app U (((DCAG.SheafOfModules.RingedToposPullback.structureAdjunction
          f.toRingedToposModulesHom).unit.app
          ((inverseImageModules f.toRingedToposModulesHom.toToposHom
            ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).obj G)).val.app U m) =
        (ε.hom.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) G)).hom.app
          U m)
    (A M : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) (U : X.Cᵒᵖ)
    (x : ((_root_.SheafOfModules.pushforward.{u} φ).obj A).val.obj U)
    (y : ((_root_.SheafOfModules.pushforward.{u} φ).obj M).val.obj U) :
    ((pullbackTensorIsoOfIso f (e₁ ≪≫ e)).inv.app
          (A, M)).val.app U
      (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction X.O).unit.app
          (((_root_.SheafOfModules.pushforward.{u} φ).obj A).val ⊗
            ((_root_.SheafOfModules.pushforward.{u} φ).obj M).val)).app U (x ⊗ₜ y)) =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction Y.O).unit.app
          (A.val ⊗ M.val)).app (F.op.obj U) (x ⊗ₜ y) :=
  open RingedToposPullback in
  tensorIsoOfNatIsoRight_trans_eqToIso_pullbackTensorIso_inv_val_app_toSheafify_pushforward
    (AlgebraicGeometry.RingedToposHom.toModulesHom_eq_toRingedToposModulesHom f) e₁ he₁ F ε φ e he
    (pullbackTensorIsoUncurried f) rfl A M U x y

omit [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)] in
/-- Under the hypotheses of `pullbackTensorIsoOfIso_inv_val_app_toSheafify_pushforward`, the
transported comparison satisfies `AlgebraicGeometry.RingedSite.PushforwardTensorCompat`. -/
theorem pushforwardTensorCompat_pullbackTensorIsoOfIso
    (F : X.C ⥤ Y.C) [F.IsContinuous X.J Y.J]
    (ε : f.toRingedToposModulesHom.toToposHom.inverseImage ≅
      F.sheafPushforwardContinuous (Type u) X.J Y.J)
    (φ : (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⟶
      (F.sheafPushforwardContinuous RingCat.{u} X.J Y.J).obj
        ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (e₁ : f.toModulesHom.pullbackModules ≅ f.toRingedToposModulesHom.pullbackModules)
    (he₁ : e₁ = eqToIso (congrArg (fun g : DCAG.Sheaves.RingedToposModules.RingedToposHom X Y ↦
      g.pullbackModules)
        (AlgebraicGeometry.RingedToposHom.toModulesHom_eq_toRingedToposModulesHom f)))
    (e : f.toRingedToposModulesHom.pullbackModules ≅ _root_.SheafOfModules.pushforward.{u} φ)
    (he : ∀ (G : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
      (U : X.Cᵒᵖ)
      (m : ((inverseImageModules f.toRingedToposModulesHom.toToposHom
        ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).obj G).val.obj U),
      (e.hom.app G).val.app U (((DCAG.SheafOfModules.RingedToposPullback.structureAdjunction
          f.toRingedToposModulesHom).unit.app
          ((inverseImageModules f.toRingedToposModulesHom.toToposHom
            ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).obj G)).val.app U m) =
        (ε.hom.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) G)).hom.app
          U m) :
    AlgebraicGeometry.RingedSite.PushforwardTensorCompat (X := X.toRingedSite)
      (Y := Y.toRingedSite) (u := F) φ (pullbackTensorIsoOfIso f (e₁ ≪≫ e)) :=
  ⟨fun A M U s t ↦ by
    have key := pullbackTensorIsoOfIso_inv_val_app_toSheafify_pushforward f F ε φ e₁ he₁ e he
      A M (op U) s t
    exact eq_of_heq_of_eq_of_heq (by heq_congr) key (by heq_congr)⟩

end DCAG.Cohomology.DerivedPullbackOfToposHom

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS}

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

/-- `AlgebraicGeometry.Space.modulePullbackIsoEtaleModulePullback_unit_app` on sections. -/
private theorem modulePullbackIsoEtaleModulePullback_unit_app_val_app (a : X' ⟶ X)
    (ha : IsEtale B S hS a.hom)
    (G : Modules.{u, u} B S hS X.1 X.2) (U : (SmallEtale B S hS X'.1)ᵒᵖ)
    (m : ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
      (smallEtaleRingedToposHom B S hS a).toToposHom
      (structureRingSheaf B S hS X)).obj G).val.obj U) :
    ((modulePullbackIsoEtaleModulePullback B S hS a ha).hom.app G).val.app U
        (((extendScalarsFSharpAdjunction B S hS a).unit.app
          ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
            (smallEtaleRingedToposHom B S hS a).toToposHom
            (structureRingSheaf B S hS X)).obj G)).val.app U m) =
      ((etaleModuleInverseImageIsoRestrictionTransport B S hS a ha).hom.app G).val.app U m :=
  modulePullbackIsoEtaleModulePullback_unit_app B S hS a ha G U m

/-- The comparison of pullback with étale restriction on the unit `m ↦ 1 ⊗ m` of extension of
scalars: the comparison of the pullback of modules with étale restriction sends the unit of a
section `m` of the inverse image to the comparison of the inverse image with étale restriction,
applied to `m`. -/
theorem modulePullbackIsoEtaleModulePullback_hom_app_structureAdjunction_unit (a : X' ⟶ X)
    (ha : IsEtale B S hS a.hom)
    (G : SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O)))
    (U : (SmallEtale B S hS X'.1)ᵒᵖ)
    (m : ((inverseImageModules
      (smallEtaleRingedToposHom B S hS a).toRingedToposModulesHom.toToposHom
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O))).obj
        G).val.obj U) :
    ((modulePullbackIsoEtaleModulePullback B S hS a ha).hom.app G).val.app U
      (((DCAG.SheafOfModules.RingedToposPullback.structureAdjunction
          (smallEtaleRingedToposHom B S hS a).toRingedToposModulesHom).unit.app
          ((inverseImageModules
            (smallEtaleRingedToposHom B S hS a).toRingedToposModulesHom.toToposHom
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O))).obj
              G)).val.app U m) =
      ((smallToposMorphismTypeUInverseImageIso B S hS a ha).hom.app
        (Sheaf.moduleSheaf.{u, u, u + 1}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedTopos B S hS X).O)) G)).hom.app
          U m :=
  modulePullbackIsoEtaleModulePullback_unit_app_val_app a ha G U m

/-- Morphisms of restricted modules on a chart. For an étale `a : X' ⟶ X` and a chart `U` of `X'`,
every morphism `(a^*M)|_U ⟶ (a^*K)|_U` of restricted modules is, section by section, a unique
morphism `M|_{aU} ⟶ K|_{aU}` over the slice at the composite chart. -/
theorem etaleModulePullback_restrFun_hom_existsUnique (a : X' ⟶ X) (ha : IsEtale B S hS a.hom)
    (U : (smallEtaleRingedSite B S hS X'.1 X'.2).C) (M K : Modules.{u, u} B S hS X.1 X.2)
    (ψ : (restrFun (smallEtaleRingedSite B S hS X'.1 X'.2).O.obj U).obj
        (RingedSite.valOf (smallEtaleRingedSite B S hS X'.1 X'.2)
          ((etaleModulePullback B S hS a ha).obj M)) ⟶
      (restrFun (smallEtaleRingedSite B S hS X'.1 X'.2).O.obj U).obj
        (RingedSite.valOf (smallEtaleRingedSite B S hS X'.1 X'.2)
          ((etaleModulePullback B S hS a ha).obj K))) :
    ∃! α : (restrFun (smallEtaleRingedSite B S hS X.1 X.2).O.obj
          ((ringedSitePostcomp B S hS a ha).obj U)).obj
          (RingedSite.valOf (smallEtaleRingedSite B S hS X.1 X.2) M) ⟶
        (restrFun (smallEtaleRingedSite B S hS X.1 X.2).O.obj
          ((ringedSitePostcomp B S hS a ha).obj U)).obj
          (RingedSite.valOf (smallEtaleRingedSite B S hS X.1 X.2) K),
      ∀ {T : (smallEtaleRingedSite B S hS X'.1 X'.2).C} (q : T ⟶ U)
        (y : (RingedSite.valOf (smallEtaleRingedSite B S hS X'.1 X'.2)
          ((etaleModulePullback B S hS a ha).obj M)).obj (op T)),
        sectionOfRestr (smallEtaleRingedSite B S hS X'.1 X'.2).O.obj
            (RingedSite.valOf (smallEtaleRingedSite B S hS X'.1 X'.2)
              ((etaleModulePullback B S hS a ha).obj K)) U q
            ((ψ.app (op (Over.mk q))).hom
              (restrSection (smallEtaleRingedSite B S hS X'.1 X'.2).O.obj
                (RingedSite.valOf (smallEtaleRingedSite B S hS X'.1 X'.2)
                  ((etaleModulePullback B S hS a ha).obj M))
                U q y)) =
          sectionOfRestr (smallEtaleRingedSite B S hS X.1 X.2).O.obj
            (RingedSite.valOf (smallEtaleRingedSite B S hS X.1 X.2) K)
            ((ringedSitePostcomp B S hS a ha).obj U) ((ringedSitePostcomp B S hS a ha).map q)
            ((α.app (op (Over.mk ((ringedSitePostcomp B S hS a ha).map q)))).hom
              (restrSection (smallEtaleRingedSite B S hS X.1 X.2).O.obj
                (RingedSite.valOf (smallEtaleRingedSite B S hS X.1 X.2) M)
                ((ringedSitePostcomp B S hS a ha).obj U) ((ringedSitePostcomp B S hS a ha).map q)
                y)) := by
  let e := overPostcompModuleEquivalence B S hS a ha U
  let ψs : e.functor.obj (M.over ((ringedSitePostcomp B S hS a ha).obj U)) ⟶
      e.functor.obj (K.over ((ringedSitePostcomp B S hS a ha).obj U)) := ⟨ψ⟩
  have hβ : e.functor.map (e.functor.preimage ψs) = ψs := e.functor.map_preimage ψs
  refine ⟨(e.functor.preimage ψs).val, fun {T} q y ↦ ?_, fun α' hα' ↦ ?_⟩
  · exact (congrArg (fun f : e.functor.obj (M.over ((ringedSitePostcomp B S hS a ha).obj U)) ⟶
      e.functor.obj (K.over ((ringedSitePostcomp B S hS a ha).obj U)) ↦
        (f.val.app (op (Over.mk q))).hom y) hβ).symm
  · let β' : M.over ((ringedSitePostcomp B S hS a ha).obj U) ⟶
        K.over ((ringedSitePostcomp B S hS a ha).obj U) := ⟨α'⟩
    refine congrArg SheafOfModules.Hom.val (e.functor.map_injective (a₁ := β') ?_)
    rw [hβ]
    refine SheafOfModules.hom_ext (_root_.PresheafOfModules.hom_ext fun W ↦
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
    exact (hα' W.unop.hom x).symm

/-- For `a : X' ⟶ X` étale, the comparison `a^*(M ⊗ N) ≅ a^*M ⊗ a^*N`, transported to étale
restrictions `a^*M = M|_{X'}`, is the identity on sheafified local pure tensors. -/
theorem pushforwardTensorCompat_etaleModulePullback (a : X' ⟶ X) (ha : IsEtale B S hS a.hom) :
    @RingedSite.PushforwardTensorCompat (smallEtaleRingedSite B S hS X'.1 X'.2)
      (smallEtaleRingedSite B S hS X.1 X.2) _ _ _ _ (smallEtalePostcomp B S hS a ha)
      (smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS a ha)
      (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O)))
      (DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackTensorIsoOfIso
        (smallEtaleRingedToposHom B S hS a)
        (pullbackModulesIsoModulePullback B S hS a ≪≫
          modulePullbackIsoEtaleModulePullback B S hS a ha)) :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.pushforwardTensorCompat_pullbackTensorIsoOfIso
    (smallEtaleRingedToposHom B S hS a)
    (smallEtalePostcomp B S hS a ha) (smallToposMorphismTypeUInverseImageIso B S hS a ha) _
    _ (pullbackModulesIsoModulePullback_eq_eqToIso a)
    (modulePullbackIsoEtaleModulePullback B S hS a ha)
    (modulePullbackIsoEtaleModulePullback_hom_app_structureAdjunction_unit a ha)

/-- For `a : X' ⟶ X` étale, morphisms of restricted modules over a slice of `X'` come from unique
morphisms over the slice of `X` at the composite chart. -/
theorem pushforwardSliceUnique_etaleModulePullback (a : X' ⟶ X) (ha : IsEtale B S hS a.hom) :
    @RingedSite.PushforwardSliceUnique (smallEtaleRingedSite B S hS X'.1 X'.2)
      (smallEtaleRingedSite B S hS X.1 X.2) (smallEtalePostcomp B S hS a ha)
      (smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS a ha)
      (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O))) := by
  refine @RingedSite.PushforwardSliceUnique.mk _ _ _
    (smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS a ha) _ (fun U M K ψ ↦ ?_)
  obtain ⟨α, hα, huniq⟩ := etaleModulePullback_restrFun_hom_existsUnique a ha U M K ψ
  exact ⟨α, fun q y ↦ eq_of_heq_of_eq_of_heq (by heq_congr) (hα q y) (by heq_congr),
    fun α' h' ↦ huniq α' fun q y ↦
      eq_of_heq_of_eq_of_heq (by heq_congr) (h' q y) (by heq_congr)⟩

/-- The projection formula for extension by zero along an étale morphism. For an étale `a : X' ⟶ X`
of algebraic spaces, the projection map `a_!(A ⊗ a^*M) ⟶ a_!A ⊗ M` is an isomorphism: its transpose
is the map `a^*H(M, K) ⟶ H(a^*M, a^*K)` for the internal Hom `H`, which is invertible on sections
over every chart. -/
theorem isIso_etaleModuleLowerShriekProjectionMap (a : X' ⟶ X) (ha : IsEtale B S hS a.hom)
    (A : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X'))
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :
    IsIso (etaleModuleLowerShriekProjectionMap a ha A M) := by
  have : EssentiallySmall.{u} (smallEtaleRingedSite B S hS X.1 X.2).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS X.1)
    infer_instance
  have : EssentiallySmall.{u} (smallEtaleRingedSite B S hS X'.1 X'.2).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS X'.1)
    infer_instance
  exact PullbackInternalHom.isIso_leftAdjointProjectionMap_of_isIso_pullbackHomMap
    (etaleModuleLowerShriekAdjunction B S hS a ha) _ _ _
    (RingedSite.internalHomSheafSmallBifunctor (smallEtaleRingedSite B S hS X.1 X.2))
    (RingedSite.internalHomSheafSmallBifunctor (smallEtaleRingedSite B S hS X'.1 X'.2))
    (fun P ↦ RingedSite.internalHomSheafSmallAdjunction _ P)
    (fun P ↦ RingedSite.internalHomSheafSmallAdjunction _ P) A M
    (@RingedSite.isIso_pullbackHomMap_internalHomSheafSmall (smallEtaleRingedSite B S hS X'.1 X'.2)
      (smallEtaleRingedSite B S hS X.1 X.2) _ _ _ _ _ _ (smallEtalePostcomp B S hS a ha)
      (smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS a ha)
      (𝟙 ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O))) _
      (pushforwardTensorCompat_etaleModulePullback a ha)
      (pushforwardSliceUnique_etaleModulePullback a ha) M)

end AlgebraicGeometry.Space
