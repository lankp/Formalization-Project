/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence

/-!
# The pushforward of sheaves of modules preserves limits

Let `v` be a continuous functor of sites. The universes of the sites and of the modules are
independent.

## Main results

* `SheafOfModules.preservesLimitsOfSize_pushforward`: the pushforward of sheaves of modules along
  `v` preserves small limits.
* `CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat`: the morphisms of
  abelian presheaves inverted by sheafification are the locally bijective ones, in every universe
  that contains the site.

## References

* [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD)
* [Stacks Project, Tag 04BA](https://stacks.math.columbia.edu/tag/04BA)
* [Stacks Project, Tag 03DB](https://stacks.math.columbia.edu/tag/03DB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.GrothendieckTopology

/-- Abelian presheaves have a sheafification, in every universe that contains the site. -/
public theorem hasSheafify_addCommGrpCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [UnivLE.{max u v, w}] :
    HasSheafify J AddCommGrpCat.{w} :=
  have : UnivLE.{u, w} := @UnivLE.trans.{u, max u v, w} univLE_max.{u, v} ‹_›
  have : UnivLE.{v, w} := @UnivLE.trans.{v, max u v, w} univLE_max.{v, u} ‹_›
  hasSheafify_addCommGrpCat_of_essentiallySmall J

/-! ### Morphisms inverted by sheafification -/

section LocallyBijective

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [UnivLE.{max u v, w}]

open GrothendieckTopology.Plus in
/-- The map to the plus construction of a presheaf of types is locally injective, for values
in any `Type w` with `max u v ≤ w`. -/
public theorem isLocallyInjective_toPlus_of_univLE (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallyInjective J (J.toPlus P) where
  equalizerSieve_mem {X} a b h := by
    rw [toPlus_eq_mk, toPlus_eq_mk, eq_mk_iff_exists] at h
    obtain ⟨W, h₁, h₂, eq⟩ := h
    exact J.superset_covering (fun Y f hf => congr_fun (congr_arg Subtype.val eq) ⟨Y, f, hf⟩) W.2

open GrothendieckTopology.Plus in
/-- The map to the plus construction of a presheaf of types is locally surjective, for values
in any `Type w` with `max u v ≤ w`. -/
@[sga "3 IV 4.3.11" "more general", sga "3 IV 4.3.12" "ℓ_R : R → LR is covering"]
public theorem isLocallySurjective_toPlus_of_univLE (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallySurjective J (J.toPlus P) where
  imageSieve_mem a := by
    obtain ⟨S, a, rfl⟩ := exists_rep a
    refine J.superset_covering (fun Y f hf => ⟨a.1 ⟨Y, f, hf⟩, ?_⟩) S.2
    rw [toPlus_eq_mk, res_mk_eq_mk_pullback, eq_mk_iff_exists]
    refine ⟨S.pullback f, homOfLE le_top, 𝟙 _, ?_⟩
    ext ⟨Z, g, hg⟩
    simpa using!
      a.2 { fst.hf := hf, snd.hf := S.1.downward_closed hf g, r.g₁ := g, r.g₂ := 𝟙 Z, .. }

/-- The plus-plus map `J.toSheafify` is the composite of the two `J.toPlus` maps it is defined
to be, with the second one rewritten by `GrothendieckTopology.plusMap_toPlus`. -/
public theorem toPlus_comp_toPlus (P : Cᵒᵖ ⥤ Type w) :
    J.toPlus P ≫ J.toPlus (J.plusObj P) = J.toSheafify P :=
  congrArg (fun m => J.toPlus P ≫ m) (J.plusMap_toPlus P).symm

/-- The plus-plus sheafification map of a presheaf of types is locally injective, for values in
any `Type w` with `max u v ≤ w`. -/
public theorem isLocallyInjective_toSheafify_type_of_univLE (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallyInjective J (J.toSheafify P) :=
  have := isLocallyInjective_toPlus_of_univLE J P
  have := isLocallyInjective_toPlus_of_univLE J (J.plusObj P)
  (Presheaf.isLocallyInjective_iff_of_fac J (toPlus_comp_toPlus J P)).2 inferInstance

/-- The plus-plus sheafification map of a presheaf of types is locally surjective, for values in
any `Type w` with `max u v ≤ w`. -/
public theorem isLocallySurjective_toSheafify_type_of_univLE (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallySurjective J (J.toSheafify P) :=
  have := isLocallySurjective_toPlus_of_univLE J P
  have := isLocallySurjective_toPlus_of_univLE J (J.plusObj P)
  have h : Presheaf.IsLocallySurjective J (J.toPlus P ≫ J.toPlus (J.plusObj P)) := inferInstance
  toPlus_comp_toPlus J P ▸ h

/-- Sheafification of `AddCommGrpCat.{w}`-valued presheaves commutes with the forgetful functor
to types, under `max u v ≤ w`. -/
public theorem preservesSheafification_forget_addCommGrpCat :
    J.PreservesSheafification (forget AddCommGrpCat.{w}) :=
  have : ∀ Y : C, PreservesColimitsOfShape (J.Cover Y)ᵒᵖ (forget AddCommGrpCat.{w}) := fun _ => by
    have : PreservesFilteredColimitsOfSize.{max u v, max u v} (forget AddCommGrpCat.{w}) :=
      preservesFilteredColimitsOfSize_of_univLE.{w, w, max u v, max u v} _
    infer_instance
  instPreservesSheafification J (forget AddCommGrpCat.{w})

/-- The morphisms of abelian presheaves inverted by sheafification are the locally bijective ones,
in every universe that contains the site. -/
public theorem wEqualsLocallyBijective_addCommGrpCat :
    J.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  have := hasSheafify_addCommGrpCat.{w} J
  have := preservesSheafification_forget_addCommGrpCat.{w} J
  have : ∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{w},
      Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P) := fun P => by
    have := isLocallyInjective_toSheafify_type_of_univLE J (P ⋙ forget AddCommGrpCat.{w})
    rw [← Presheaf.isLocallyInjective_forget_iff, ← sheafComposeIso_hom_fac,
      ← toSheafify_plusPlusIsoSheafify_hom]
    infer_instance
  have : ∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{w},
      Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P) := fun P => by
    have := isLocallySurjective_toSheafify_type_of_univLE J (P ⋙ forget AddCommGrpCat.{w})
    rw [Presheaf.isLocallySurjective_iff_whisker_forget, ← sheafComposeIso_hom_fac,
      ← toSheafify_plusPlusIsoSheafify_hom]
    infer_instance
  apply WEqualsLocallyBijective.mk'

end LocallyBijective

end CategoryTheory.GrothendieckTopology

namespace SheafOfModules

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {v : C ⥤ D}
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} [v.IsContinuous J K]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  (φ : S ⟶ (v.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- The forgetful functor from sheaves of modules to abelian sheaves preserves small limits. -/
public noncomputable instance preservesLimitsOfSize_toSheaf :
    PreservesLimitsOfSize.{w, w} (toSheaf.{w} R) :=
  have : PreservesLimitsOfSize.{w, w} (toSheaf.{w} R ⋙ sheafToPresheaf K AddCommGrpCat.{w}) :=
    comp_preservesLimits (SheafOfModules.forget.{w} R) (PresheafOfModules.toPresheaf R.obj)
  preservesLimits_of_reflects_of_preserves _ (sheafToPresheaf K AddCommGrpCat.{w})

/-- The pushforward of sheaves of modules along a continuous functor preserves small limits. -/
@[sga "4 IV 13.6" "more general"]
public noncomputable instance preservesLimitsOfSize_pushforward :
    PreservesLimitsOfSize.{w, w} (pushforward.{w} φ) := by
  have hr : ReflectsLimitsOfSize.{w, w} (toSheaf.{w} S) := reflectsLimits_of_reflectsIsomorphisms
  have hv : PreservesLimitsOfSize.{w, w}
      (v.sheafPushforwardContinuous AddCommGrpCat.{w} J K) := ⟨fun {_T} _ => inferInstance⟩
  have : PreservesLimitsOfSize.{w, w} (pushforward.{w} φ ⋙ toSheaf.{w} S) :=
    preservesLimits_of_natIso
      (F := toSheaf.{w} R ⋙ v.sheafPushforwardContinuous AddCommGrpCat.{w} J K) (Iso.refl _)
  exact preservesLimits_of_reflects_of_preserves _ (toSheaf.{w} S)

/-- The pushforward of sheaves of modules along a continuous functor preserves finite limits. -/
@[ega "0 4.2.1" "more general", sga "4 IV 13.6" "more general"]
public instance preservesFiniteLimits_pushforward :
    PreservesFiniteLimits (pushforward.{w} φ) := by
  refine ⟨fun I _ _ => ?_⟩
  have hr : ReflectsLimitsOfShape I (toSheaf.{w} S) := reflectsLimitsOfShape_of_reflectsIsomorphisms
  have : PreservesLimitsOfShape I (pushforward.{w} φ ⋙ toSheaf.{w} S) :=
    preservesLimitsOfShape_of_natIso
      (F := toSheaf.{w} R ⋙ v.sheafPushforwardContinuous AddCommGrpCat.{w} J K) (Iso.refl _)
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (toSheaf.{w} S)

end SheafOfModules
