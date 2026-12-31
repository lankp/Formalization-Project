/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/AffinePushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria

/-!
# Flatness of affine direct images

* `AlgebraicGeometry.isFlatOver_pushforward_iff`: for an affine morphism `f : X ⟶ Y` over `S`, a
  quasi-coherent module on `X` is flat over `S` if and only if its direct image is.

## References

* [Stacks Project, Tag 0FLM](https://stacks.math.columbia.edu/tag/0FLM)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- For `f : X ⟶ Y` and `g : Y ⟶ S`, the structures of `Γ(S, V)`-module on `Γ(f_* F, W) = Γ(F,
f⁻¹(W))` given by `g` and by `f ≫ g` are equal. -/
private theorem module_compHom_appLE_pushforward {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    (F : X.Modules) (W : Y.Opens) (V : S.Opens) (hWV : W ≤ g ⁻¹ᵁ V) :
    Module.compHom Γ((Scheme.Modules.pushforward f).obj F, W) (g.appLE V W hWV).hom =
      Module.compHom Γ(F, f ⁻¹ᵁ W) ((f ≫ g).appLE V (f ⁻¹ᵁ W) fun _ hx => hWV hx).hom := by
  refine Module.ext' _ _ fun a m => ?_
  have h : g.appLE V W hWV ≫ f.app W = (f ≫ g).appLE V (f ⁻¹ᵁ W) fun _ hx => hWV hx := by
    rw [← Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun k => k.hom a • (show Γ(F, f ⁻¹ᵁ W) from m)) h

/-- The sections of `f_* F` over `W` are flat over `Γ(S, V)` if and only if the sections of `F` over
`f⁻¹(W)` are. -/
private theorem flat_pushforward_sections_iff {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    (F : X.Modules) (W : Y.Opens) (V : S.Opens) (hWV : W ≤ g ⁻¹ᵁ V) :
    @Module.Flat Γ(S, V) Γ((Scheme.Modules.pushforward f).obj F, W) _ _
        (Module.compHom _ (g.appLE V W hWV).hom) ↔
      @Module.Flat Γ(S, V) Γ(F, f ⁻¹ᵁ W) _ _
        (Module.compHom _ ((f ≫ g).appLE V (f ⁻¹ᵁ W) fun _ hx => hWV hx).hom) :=
  Iff.of_eq (congrArg (fun m : Module Γ(S, V) Γ(F, f ⁻¹ᵁ W) => @Module.Flat _ _ _ _ m)
    (module_compHom_appLE_pushforward f g F W V hWV))

/-- **Stacks 0FLM.** Let `f : X ⟶ Y` be an affine morphism of schemes over `S`. A quasi-coherent
module on `X` is flat over `S` if and only if its direct image is. -/
@[stacks 0FLM]
public theorem isFlatOver_pushforward_iff {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent] :
    IsFlatOver (f ≫ g).toLRSHom.toShHom F ↔
      IsFlatOver g.toLRSHom.toShHom ((Scheme.Modules.pushforward f).obj F) := by
  refine ⟨fun hflat => ?_, fun hflat => ?_⟩
  · have hcrit := ((isFlatOver_tfae (f ≫ g) F).out 1 2).mp hflat
    refine ((isFlatOver_tfae g ((Scheme.Modules.pushforward f).obj F)).out 1 2).mpr ?_
    intro W hW V hV hWV
    exact (flat_pushforward_sections_iff f g F W V hWV).2
      (hcrit (f ⁻¹ᵁ W) (hW.preimage f) V hV fun _ hx => hWV hx)
  · have hcrit := ((isFlatOver_tfae g ((Scheme.Modules.pushforward f).obj F)).out 1 4).mp hflat
    refine ((isFlatOver_tfae (f ≫ g) F).out 1 4).mpr ?_
    obtain ⟨J, V, hVcover, hVaff, hcrit⟩ := hcrit
    refine ⟨J, V, hVcover, hVaff, fun j => ?_⟩
    obtain ⟨I, W, hWcover, hWaff, hWflat⟩ := hcrit j
    refine ⟨I, fun i => f ⁻¹ᵁ W i, ?_, fun i => (hWaff i).preimage f, fun i => ?_⟩
    · calc (⨆ i, f ⁻¹ᵁ W i) = f ⁻¹ᵁ (⨆ i, W i) := by ext x; simp
        _ = f ⁻¹ᵁ (g ⁻¹ᵁ V j) := congrArg (fun Z : Y.Opens => f ⁻¹ᵁ Z) hWcover
        _ = (f ≫ g) ⁻¹ᵁ V j := rfl
    · have hWV : W i ≤ g ⁻¹ᵁ V j := (le_iSup W i).trans hWcover.le
      exact (flat_pushforward_sections_iff f g F (W i) (V j) hWV).1
        (hWflat i)

end AlgebraicGeometry

end
