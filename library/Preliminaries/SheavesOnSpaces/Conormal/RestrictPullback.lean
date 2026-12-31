/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/RestrictPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pullback of sheaves of modules to an open subspace

Let `X` be a ringed space with an open subset `U` and the inclusion `ι : U ⟶ X`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.moduleRestrict`: the restriction of sheaves of modules to `U`.
* `AlgebraicGeometry.RingedSpace.moduleRestrictAdjunction`: it is left adjoint to `ι_*`.
* `AlgebraicGeometry.RingedSpace.modulePullbackRestrictIso`: it is isomorphic to `ι^*`.

## Main results

* `AlgebraicGeometry.RingedSpace.modulePullback_ofRestrict_preservesFiniteLimits`: `ι^*` is left
  exact.
* `AlgebraicGeometry.RingedSpace.restrictHom_comp_ofRestrict`: for `i : Z ⟶ X` and `V = i⁻¹(U)`,
  the square of `V ⟶ U` and `i` commutes.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction

namespace AlgebraicGeometry.RingedSpace

universe u

/-- A morphism of sheaves of modules is an isomorphism if it is one on all sections. -/
theorem _root_.CategoryTheory.SheafOfModules.isIso_of_isIso_toPresheaf_app {C : Type*}
    [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} (φ : M ⟶ N)
    (h : ∀ W, IsIso (((PresheafOfModules.toPresheaf _).map φ.val).app W)) : IsIso φ := by
  rwa [← isIso_iff_of_reflects_iso _ (SheafOfModules.forget.{u} R ⋙
    PresheafOfModules.toPresheaf _), NatTrans.isIso_iff_isIso_app]

attribute [local instance] isContinuous_restrictOpensInclusion

section Restrict

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- The identity of `𝒪_X|_U`, as a morphism to the pushforward of `𝒪_X` along `W ↦ ι(W)`. -/
def moduleRestrictData :
    structureSheafRing (X.restrict U.isOpenEmbedding) ⟶
      ((restrictOpensInclusion X U).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
        (Opens.grothendieckTopology X.carrier)).obj (structureSheafRing X) :=
  𝟙 _

/-- The restriction of sheaves of modules to `U`. -/
def moduleRestrict :
    SheafOfModules.{u} (structureSheafRing X) ⥤
      SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding)) :=
  SheafOfModules.pushforward (moduleRestrictData X U)

/-- The functor `W ↦ ι(W)` on open subsets is left adjoint to `V ↦ ι⁻¹(V)`. -/
def restrictOpensAdjunction :
    restrictOpensInclusion X U ⊣ opensMap (X.ofRestrict U.isOpenEmbedding) :=
  U.isOpenEmbedding.isOpenMap.adjunction

/-- The morphism `𝒪_X ⟶ ι_* 𝒪_U` is given by restriction along `ι(ι⁻¹(V)) ≤ V`. -/
theorem counit_whiskerRight_eq_structureSheafHom_ofRestrict :
    Functor.whiskerRight (NatTrans.op (restrictOpensAdjunction X U).counit)
        (structureSheafRing X).obj =
      (structureSheafHom (X.ofRestrict U.isOpenEmbedding)).hom ≫
        (opensMap (X.ofRestrict U.isOpenEmbedding)).op.whiskerLeft
          (moduleRestrictData X U).hom := by
  ext1
  funext _
  rfl

/-- The composition of two restriction maps of a presheaf is a restriction map. -/
private theorem map_comp_eq_map {C : Type*} [Category C] {T : Type*} [TopologicalSpace T]
    (F : (Opens T)ᵒᵖ ⥤ C) {A B D : (Opens T)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D) :
    F.map f ≫ F.map g = F.map h := by
  rw [← F.map_comp]
  exact congrArg F.map (Subsingleton.elim _ _)

/-- The restriction of `𝒪_X` from `ι(W)` to `ι(ι⁻¹(ι(W)))` and back is the identity. -/
theorem moduleRestrictData_whiskerLeft_structureSheafHom_comp :
    (moduleRestrictData X U).hom ≫
      (restrictOpensInclusion X U).op.whiskerLeft
          (structureSheafHom (X.ofRestrict U.isOpenEmbedding)).hom ≫
        Functor.whiskerRight (NatTrans.op (restrictOpensAdjunction X U).unit)
          (structureSheafRing (X.restrict U.isOpenEmbedding)).obj = 𝟙 _ := by
  ext1
  funext _
  exact (map_comp_eq_map (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}) _ _ _).trans
    (CategoryTheory.Functor.map_id _ _)

/-- The restriction to `U` is left adjoint to `ι_*`. -/
@[sga "4 IV 13.4" "special case", sga "4 Vbis 1.3.6" "special case"]
def moduleRestrictAdjunction :
    moduleRestrict X U ⊣ modulePushforward (X.ofRestrict U.isOpenEmbedding) :=
  SheafOfModules.pushforwardPushforwardAdj (restrictOpensAdjunction X U) (moduleRestrictData X U)
    (structureSheafHom (X.ofRestrict U.isOpenEmbedding))
    (counit_whiskerRight_eq_structureSheafHom_ofRestrict X U)
    (moduleRestrictData_whiskerLeft_structureSheafHom_comp X U)

/-- The isomorphism between `ι^*` and the restriction to `U`. -/
def modulePullbackRestrictIso :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ moduleRestrict X U :=
  Adjunction.leftAdjointUniq (modulePullbackPushforwardAdjunction _) (moduleRestrictAdjunction X U)

/-- The isomorphism `ι^* M ≅ M|_U` is compatible with the units of the adjunctions. -/
theorem unit_modulePullbackRestrictIso_hom_app (M : SheafOfModules.{u} (structureSheafRing X)) :
    (modulePullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding)).unit.app M ≫
        (modulePushforward (X.ofRestrict U.isOpenEmbedding)).map
          ((modulePullbackRestrictIso X U).hom.app M) =
      (moduleRestrictAdjunction X U).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

/-- The isomorphism `ι^* M ≅ M|_U` is compatible with the counits of the adjunctions. -/
theorem modulePullbackRestrictIso_hom_app_counit
    (N : SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding))) :
    (modulePullbackRestrictIso X U).hom.app
          ((modulePushforward (X.ofRestrict U.isOpenEmbedding)).obj N) ≫
        (moduleRestrictAdjunction X U).counit.app N =
      (modulePullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding)).counit.app N :=
  Adjunction.leftAdjointUniq_hom_app_counit _ _ N

/-- The restriction to `U` preserves zero morphisms. -/
instance moduleRestrict_preservesZeroMorphisms :
    (moduleRestrict X U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The restriction to `U` is left exact. -/
instance moduleRestrict_preservesFiniteLimits :
    PreservesFiniteLimits (moduleRestrict X U) := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  exact ⟨isLimitOfReflects (SheafOfModules.forget _)
    (PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun W ↦
      isLimitOfPreserves (SheafOfModules.evaluation (structureSheafRing X)
        (op ((restrictOpensInclusion X U).obj W.unop))) hc)⟩

/-- For an open subset `W` of `U`, the inclusion `W ≤ ι⁻¹(ι(W))` is an isomorphism. -/
instance isIso_restrictOpensAdjunction_unit_app
    (W : Opens (X.restrict U.isOpenEmbedding).carrier) :
    IsIso ((restrictOpensAdjunction X U).unit.app W) := by
  refine ⟨homOfLE ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rintro x ⟨y, hy, he⟩
  exact (Subtype.ext he.symm : x = y) ▸ hy

/-- The counit `(ι_* N)|_U ⟶ N` is given on abelian presheaves by restriction along `W ≤ ι⁻¹(ι(W))`.
-/
theorem moduleRestrictAdjunction_counit_toPresheaf_app
    (N : SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding)))
    (W : (Opens (X.restrict U.isOpenEmbedding).carrier)ᵒᵖ) :
    ((PresheafOfModules.toPresheaf _).map
        ((moduleRestrictAdjunction X U).counit.app N).val).app W =
      ((PresheafOfModules.toPresheaf _).obj N.val).map
        ((restrictOpensAdjunction X U).unit.app W.unop).op :=
  rfl

/-- The counit `(ι_* N)|_U ⟶ N` is an isomorphism. -/
instance isIso_moduleRestrictAdjunction_counit_app
    (N : SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding))) :
    IsIso ((moduleRestrictAdjunction X U).counit.app N) :=
  SheafOfModules.isIso_of_isIso_toPresheaf_app _ fun W ↦ by
    rw [moduleRestrictAdjunction_counit_toPresheaf_app]
    exact ((PresheafOfModules.toPresheaf _).obj N.val).map_isIso
      ((restrictOpensAdjunction X U).unit.app W.unop).op

/-- The morphism `ι^* M ⟶ M|_U` is an isomorphism. -/
instance isIso_modulePullbackRestrictIso_hom_app (M : SheafOfModules.{u} (structureSheafRing X)) :
    IsIso ((modulePullbackRestrictIso X U).hom.app M) :=
  inferInstanceAs (IsIso ((modulePullbackRestrictIso X U).app M).hom)

/-- The counit `ι^*(ι_* N) ⟶ N` is an isomorphism. -/
instance isIso_modulePullbackPushforwardAdjunction_counit_app_ofRestrict
    (N : SheafOfModules.{u} (structureSheafRing (X.restrict U.isOpenEmbedding))) :
    IsIso ((modulePullbackPushforwardAdjunction
      (X.ofRestrict U.isOpenEmbedding)).counit.app N) := by
  rw [← modulePullbackRestrictIso_hom_app_counit X U N]
  infer_instance

/-- The unit `𝒪_X ⟶ ι_*(𝒪_X|_U)` is the morphism given by `ι`. -/
theorem moduleRestrictAdjunction_unit_app_unit :
    (moduleRestrictAdjunction X U).unit.app (SheafOfModules.unit (structureSheafRing X)) =
      structureSheafModuleHom (X.ofRestrict U.isOpenEmbedding) :=
  rfl

/-- The morphism `ι^* 𝒪_X ⟶ 𝒪_U` is the isomorphism `ι^* 𝒪_X ≅ 𝒪_X|_U`. -/
theorem modulePullbackUnitToUnit_ofRestrict :
    modulePullbackUnitToUnit (X.ofRestrict U.isOpenEmbedding) =
      (modulePullbackRestrictIso X U).hom.app (SheafOfModules.unit (structureSheafRing X)) :=
  ((modulePullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding)).homEquiv
      _ _).injective
    ((homEquiv_modulePullbackUnitToUnit _).trans
      (((moduleRestrictAdjunction_unit_app_unit X U).symm.trans
        (unit_modulePullbackRestrictIso_hom_app X U _).symm).trans
          (Adjunction.homEquiv_unit _ _ _ _).symm))

/-- The morphism `ι^* 𝒪_X ⟶ 𝒪_U` is an isomorphism. -/
instance isIso_modulePullbackUnitToUnit_ofRestrict :
    IsIso (modulePullbackUnitToUnit (X.ofRestrict U.isOpenEmbedding)) := by
  rw [modulePullbackUnitToUnit_ofRestrict]
  exact isIso_modulePullbackRestrictIso_hom_app X U _

/-- The functor `ι^*` preserves zero morphisms. -/
instance modulePullback_ofRestrict_preservesZeroMorphisms :
    (modulePullback (X.ofRestrict U.isOpenEmbedding)).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (modulePullbackRestrictIso X U).symm

/-- The functor `ι^*` is left exact. -/
instance modulePullback_ofRestrict_preservesFiniteLimits :
    PreservesFiniteLimits (modulePullback (X.ofRestrict U.isOpenEmbedding)) :=
  preservesFiniteLimits_of_natIso (modulePullbackRestrictIso X U).symm

end Restrict

section Square

variable {Z X : RingedSpace.{u, u}}

/-- For a morphism `i : Z ⟶ X`, two ways to restrict the image of a section of `𝒪_X` over `A` to
`B'` agree: through `B ≤ i⁻¹(A)` and through `A' ≤ A`. -/
theorem hom_c_app_comp_map_eq (i : Z ⟶ X) {A A' : (Opens X.carrier)ᵒᵖ} (f : A ⟶ A')
    {B B' : (Opens Z.carrier)ᵒᵖ} (p : (Opens.map i.hom.base).op.obj A ⟶ B) (p' : B ⟶ B')
    (q : (Opens.map i.hom.base).op.obj A' ⟶ B') :
    i.hom.c.app A ≫ Z.presheaf.map p ≫ Z.presheaf.map p' =
      X.presheaf.map f ≫ i.hom.c.app A' ≫ Z.presheaf.map q := by
  rw [← Category.assoc (X.presheaf.map f), i.hom.c.naturality f, Category.assoc,
    map_comp_eq_map _ p p' (p ≫ p')]
  exact congrArg _ (map_comp_eq_map _ _ q _).symm

/-- For `i : Z ⟶ X` and `V = i⁻¹(U)`, the compositions `V ⟶ U ⟶ X` and `V ⟶ Z ⟶ X` are equal. -/
theorem restrictHom_comp_ofRestrict (i : Z ⟶ X) (U : Opens X.carrier) :
    restrictHom i U ≫ X.ofRestrict U.isOpenEmbedding =
      Z.ofRestrict ((Opens.map i.hom.base).obj U).isOpenEmbedding ≫ i := by
  symm
  refine SheafedSpace.ext _ _ rfl (NatTrans.ext (funext fun A ↦ ?_))
  exact hom_c_app_comp_map_eq i (U.isOpenEmbedding.isOpenMap.adjunction.counit.app A.unop).op
    _ _ _

end Square

end AlgebraicGeometry.RingedSpace
