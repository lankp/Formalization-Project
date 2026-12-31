/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/ObjectwiseFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.ModulesOnSites.Flat

/-!
# A presheaf of modules with flat sections is flat

## Main definitions

* `AlgebraicGeometry.SheafOfModules.PresheafOfModules.sectionTensorRight`: the functor `N ↦ N ⊗ M`
  on modules.

## Main results

* `AlgebraicGeometry.SheafOfModules.PresheafOfModules.isFlat_of_objectwise_flat`: a presheaf of
  modules is flat if its sections over every object are flat.

## References

* [Stacks Project, Tag 03ES](https://stacks.math.columbia.edu/tag/03ES)
* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe v u w z

namespace AlgebraicGeometry.SheafOfModules.PresheafOfModules

variable {C : Type u} [Category.{v} C]

/-- The functor `N ↦ N ⊗ M` on `R`-modules, for a ring in an arbitrary universe. -/
noncomputable def sectionTensorRight (R : Type w) [CommRing R] (M : ModuleCat.{z} R) :
    ModuleCat.{z} R ⥤ ModuleCat.{z} R where
  obj N := ModuleCat.of R (N ⊗[R] M)
  map f := ModuleCat.ofHom (f.hom.rTensor M)
  map_id N := by ext x y; rfl
  map_comp f g := by ext x y; rfl

/-- The functor `N ↦ N ⊗ M` is additive. -/
private lemma sectionTensorRight_additive (R : Type w) [CommRing R] (M : ModuleCat.{z} R) :
    (sectionTensorRight R M).Additive :=
  ⟨ModuleCat.hom_ext (LinearMap.rTensor_add M _ _)⟩

/-- The functor `N ↦ N ⊗ M` is exact if `M` is flat. -/
private lemma sectionTensorRight_exact (R : Type w) [CommRing R] (M : ModuleCat.{z} R)
    [Module.Flat R M] :
    PreservesFiniteLimits (sectionTensorRight R M) ∧
      PreservesFiniteColimits (sectionTensorRight R M) := by
  have := sectionTensorRight_additive R M
  refine ((Functor.exact_tfae (sectionTensorRight R M)).out 2 4).mp fun S hS => ?_
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact Module.Flat.rTensor_exact M hS

/-- Tensoring presheaves of modules on the right with `F` is, objectwise, tensoring modules
with the sections of `F`. -/
private noncomputable def evaluationTensorRightIso (O : Cᵒᵖ ⥤ CommRingCat.{w})
    (F : _root_.PresheafOfModules.{z} (ringPresheaf O)) (U : Cᵒᵖ) :
    tensorRight F ⋙ _root_.PresheafOfModules.evaluation _ U ≅
      _root_.PresheafOfModules.evaluation _ U ⋙ sectionTensorRight (O.obj U) (F.obj U) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- A presheaf of modules is flat if its sections over every object are flat. -/
@[stacks 03ES]
theorem isFlat_of_objectwise_flat {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    (F : _root_.PresheafOfModules.{z} (ringPresheaf O))
    (hF : ∀ U : Cᵒᵖ, Module.Flat ((ringPresheaf O).obj U) (F.obj U)) :
    IsFlat F := by
  have key (U : Cᵒᵖ) :
      PreservesFiniteLimits (tensorRight F ⋙ _root_.PresheafOfModules.evaluation _ U) ∧
        PreservesFiniteColimits (tensorRight F ⋙ _root_.PresheafOfModules.evaluation _ U) := by
    have : Module.Flat (O.obj U) (F.obj U) := hF U
    obtain ⟨h₁, h₂⟩ := sectionTensorRight_exact (O.obj U) (F.obj U)
    exact ⟨preservesFiniteLimits_of_natIso (evaluationTensorRightIso O F U).symm,
      preservesFiniteColimits_of_natIso (evaluationTensorRightIso O F U).symm⟩
  rw [IsFlat, exactFunctor_iff]
  refine ⟨⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩, ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩⟩
  · apply preservesLimit_of_preserves_limit_cone (limit.isLimit K)
    apply _root_.PresheafOfModules.evaluationJointlyReflectsLimits
    intro U
    have := (key U).1
    exact (isLimitOfPreserves _ (limit.isLimit K)).ofIsoLimit
      (Functor.mapConeMapCone (limit.cone K)).symm
  · apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
    apply _root_.PresheafOfModules.evaluationJointlyReflectsColimits
    intro U
    have := (key U).2
    exact (isColimitOfPreserves _ (colimit.isColimit K)).ofIsoColimit
      (Functor.mapCoconeMapCocone (colimit.cocone K)).symm

end AlgebraicGeometry.SheafOfModules.PresheafOfModules

end
