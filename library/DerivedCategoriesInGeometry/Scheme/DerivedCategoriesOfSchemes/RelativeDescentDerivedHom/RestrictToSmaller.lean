/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentDerivedHom/RestrictToSmaller.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem

/-!
# Restriction of derived morphism sets to a smaller quasi-compact open

This file contains the second part of
`StacksFrontier.AlgebraicGeometry.Perfect.RelativeDescentDerivedHom`: the comparison morphisms of
derived pullbacks around squares of two-step factorisations of morphisms of ringed spaces and of
schemes, and the restriction of the system of derived morphism sets of a relative descent
situation along an inclusion `V₀ ≤ U₀` of quasi-compact opens of the fixed stage.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)
open DCAG.Cohomology.DerivedPushforwardAssociativity (derivedPullbackCompIsoCanonical_assoc
  derivedPullbackIdIso derivedPullbackCompIsoCanonical_id_comp)

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{v, u} I)

attribute [local implicit_reducible] restrict

variable (K₀ L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))
variable (U₀ : D.X₀.left.Opens) (hU₀ : IsCompact (U₀ : Set D.X₀.left))
variable (V₀ : D.X₀.left.Opens) (hV₀ : IsCompact (V₀ : Set D.X₀.left)) (hVU : V₀ ≤ U₀)

/-! ### Restriction to a smaller quasi-compact open of the fixed stage -/

/-- The canonical morphism `Vᵢ = Sᵢ ×_{S₀} V₀ ⟶ Uᵢ = Sᵢ ×_{S₀} U₀`, the base change along
`f_{i0}` of the inclusion `V₀ ⟶ U₀` of quasi-compact opens of `X₀`. -/
def restrictToLarger (i : D.LaterIndex) :
    (D.restrict V₀ hV₀).schemeAt i ⟶ (D.restrict U₀ hU₀).schemeAt i :=
  pullback.lift ((D.restrict V₀ hV₀).toFixedStage i ≫ D.X₀.left.homOfLE hVU)
    (pullback.snd (V₀.ι ≫ D.X₀.hom) (D.baseMap i))
    (by
      change ((D.restrict V₀ hV₀).toFixedStage i ≫ D.X₀.left.homOfLE hVU) ≫ U₀.ι ≫ D.X₀.hom =
        pullback.snd (V₀.ι ≫ D.X₀.hom) (D.baseMap i) ≫ D.baseMap i
      rw [Category.assoc, ← Category.assoc (D.X₀.left.homOfLE hVU), Scheme.homOfLE_ι]
      exact pullback.condition)

/-- The inclusion `Vᵢ ⟶ Uᵢ` lies over the inclusion `V₀ ⟶ U₀`. -/
theorem restrictToLarger_comp_toFixedStage (i : D.LaterIndex) :
    D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i ≫ (D.restrict U₀ hU₀).toFixedStage i =
      (D.restrict V₀ hV₀).toFixedStage i ≫ D.X₀.left.homOfLE hVU :=
  pullback.lift_fst _ _ _

/-- The inclusion `Vᵢ ⟶ Uᵢ` is a morphism over `Sᵢ`. -/
theorem restrictToLarger_comp_snd (i : D.LaterIndex) :
    D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i ≫ pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i) =
      pullback.snd (V₀.ι ≫ D.X₀.hom) (D.baseMap i) :=
  pullback.lift_snd _ _ _

/-- The inclusions `Vᵢ ⟶ Uᵢ ⟶ Xᵢ` compose to the inclusion `Vᵢ ⟶ Xᵢ`. -/
theorem restrictToLarger_comp_restrictToAmbient (i : D.LaterIndex) :
    D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i ≫ D.restrictToAmbient U₀ hU₀ i =
      D.restrictToAmbient V₀ hV₀ i := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i, ← Category.assoc,
      D.restrictToLarger_comp_toFixedStage U₀ hU₀ V₀ hV₀ hVU i, Category.assoc,
      Scheme.homOfLE_ι, D.restrictToAmbient_comp_toFixedStage V₀ hV₀ i]
  · rw [Category.assoc, D.restrictToAmbient_comp_snd U₀ hU₀ i,
      D.restrictToLarger_comp_snd U₀ hU₀ V₀ hV₀ hVU i, D.restrictToAmbient_comp_snd V₀ hV₀ i]

/-- The smaller restricted stage is an open subscheme of the larger one. -/
instance isOpenImmersion_restrictToLarger (i : D.LaterIndex) :
    IsOpenImmersion (D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i) := by
  have : IsOpenImmersion
      (D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i ≫ D.restrictToAmbient U₀ hU₀ i) := by
    rw [D.restrictToLarger_comp_restrictToAmbient U₀ hU₀ V₀ hV₀ hVU i]
    infer_instance
  exact IsOpenImmersion.of_comp _ (D.restrictToAmbient U₀ hU₀ i)

/-- If `f ≫ a = b` for open immersions, the range of `f` is the preimage under `a` of the range
of `b`, given as `W`. -/
private theorem opensRange_eq_preimage_of_comp_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (a : Y ⟶ Z) [IsOpenImmersion a] (b : X ⟶ Z) [IsOpenImmersion b]
    (hfab : f ≫ a = b) (W : Z.Opens) (hb : b.opensRange = W) :
    f.opensRange = a ⁻¹ᵁ W := by
  have key : a ''ᵁ f.opensRange = W := by
    subst hfab hb
    rw [Scheme.Hom.opensRange_comp]
  simpa only [Scheme.Hom.preimage_image_eq] using congrArg (a ⁻¹ᵁ ·) key

/-- The smaller restricted stage is the preimage of `V₀` in `Uᵢ`. -/
theorem opensRange_restrictToLarger (i : D.LaterIndex) :
    (D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i).opensRange =
      (D.restrict U₀ hU₀).toFixedStage i ⁻¹ᵁ U₀.ι ⁻¹ᵁ V₀ := by
  rw [opensRange_eq_preimage_of_comp_eq _ (D.restrictToAmbient U₀ hU₀ i) _
    (D.restrictToLarger_comp_restrictToAmbient U₀ hU₀ V₀ hV₀ hVU i) _
    (D.opensRange_restrictToAmbient V₀ hV₀ i)]
  exact congrArg (fun m ↦ m ⁻¹ᵁ V₀) (D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i)

/-- The canonical morphism `V = S ×_{S₀} V₀ ⟶ U = S ×_{S₀} U₀`, the base change along `f₀` of
the inclusion `V₀ ⟶ U₀` of quasi-compact opens of `X₀`. -/
def restrictToLargerLimit : (D.restrict V₀ hV₀).limitScheme ⟶ (D.restrict U₀ hU₀).limitScheme :=
  pullback.lift ((D.restrict V₀ hV₀).limitToFixedStage ≫ D.X₀.left.homOfLE hVU)
    (pullback.snd (V₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)))
    (by
      change ((D.restrict V₀ hV₀).limitToFixedStage ≫ D.X₀.left.homOfLE hVU) ≫ U₀.ι ≫ D.X₀.hom =
        pullback.snd (V₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) ≫
          D.descent.limitCone.π.app (op D.descent.base)
      rw [Category.assoc, ← Category.assoc (D.X₀.left.homOfLE hVU), Scheme.homOfLE_ι]
      exact pullback.condition)

/-- The inclusion `V ⟶ U` lies over the inclusion `V₀ ⟶ U₀`. -/
theorem restrictToLargerLimit_comp_limitToFixedStage :
    D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫ (D.restrict U₀ hU₀).limitToFixedStage =
      (D.restrict V₀ hV₀).limitToFixedStage ≫ D.X₀.left.homOfLE hVU :=
  pullback.lift_fst _ _ _

/-- The inclusion `V ⟶ U` is a morphism over `S`. -/
theorem restrictToLargerLimit_comp_snd :
    D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫
        pullback.snd (U₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) =
      pullback.snd (V₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) :=
  pullback.lift_snd _ _ _

/-- The inclusions `V ⟶ U ⟶ X` compose to the inclusion `V ⟶ X`. -/
theorem restrictToLargerLimit_comp_restrictToAmbientLimit :
    D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫ D.restrictToAmbientLimit U₀ hU₀ =
      D.restrictToAmbientLimit V₀ hV₀ := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToAmbientLimit_comp_limitToFixedStage U₀ hU₀, ← Category.assoc,
      D.restrictToLargerLimit_comp_limitToFixedStage U₀ hU₀ V₀ hV₀ hVU, Category.assoc,
      Scheme.homOfLE_ι, D.restrictToAmbientLimit_comp_limitToFixedStage V₀ hV₀]
  · rw [Category.assoc, D.restrictToAmbientLimit_comp_snd U₀ hU₀,
      D.restrictToLargerLimit_comp_snd U₀ hU₀ V₀ hV₀ hVU, D.restrictToAmbientLimit_comp_snd V₀ hV₀]

/-- The smaller restricted limit is an open subscheme of the larger one. -/
instance isOpenImmersion_restrictToLargerLimit :
    IsOpenImmersion (D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU) := by
  have : IsOpenImmersion
      (D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫ D.restrictToAmbientLimit U₀ hU₀) := by
    rw [D.restrictToLargerLimit_comp_restrictToAmbientLimit U₀ hU₀ V₀ hV₀ hVU]
    infer_instance
  exact IsOpenImmersion.of_comp _ (D.restrictToAmbientLimit U₀ hU₀)

/-- The smaller restricted limit is the preimage of `V₀` in `U`. -/
theorem opensRange_restrictToLargerLimit :
    (D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU).opensRange =
      (D.restrict U₀ hU₀).limitToFixedStage ⁻¹ᵁ U₀.ι ⁻¹ᵁ V₀ := by
  rw [opensRange_eq_preimage_of_comp_eq _ (D.restrictToAmbientLimit U₀ hU₀) _
    (D.restrictToLargerLimit_comp_restrictToAmbientLimit U₀ hU₀ V₀ hV₀ hVU) _
    (D.opensRange_restrictToAmbientLimit V₀ hV₀)]
  exact congrArg (fun m ↦ m ⁻¹ᵁ V₀) (D.restrictToAmbientLimit_comp_limitToFixedStage U₀ hU₀)

/-- The inclusions `Vᵢ ⟶ Uᵢ` are compatible with the transition morphisms. -/
theorem restrictToLarger_transition {i j : D.LaterIndex} (hij : i.1 ≤ j.1) :
    (D.restrict V₀ hV₀).transition hij ≫ D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i =
      D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU j ≫ (D.restrict U₀ hU₀).transition hij := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToLarger_comp_toFixedStage U₀ hU₀ V₀ hV₀ hVU i,
      ← Category.assoc, (D.restrict V₀ hV₀).transition_comp_toFixedStage hij, Category.assoc,
      (D.restrict U₀ hU₀).transition_comp_toFixedStage hij,
      D.restrictToLarger_comp_toFixedStage U₀ hU₀ V₀ hV₀ hVU j]
  · change _ ≫ pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i) =
      _ ≫ pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i)
    rw [Category.assoc, D.restrictToLarger_comp_snd U₀ hU₀ V₀ hV₀ hVU i, Category.assoc,
      show (D.restrict U₀ hU₀).transition hij ≫ pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i) =
          pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap j) ≫
            D.descent.system.map (homOfLE hij).op from pullback.lift_snd _ _ _,
      ← Category.assoc, D.restrictToLarger_comp_snd U₀ hU₀ V₀ hV₀ hVU j]
    exact pullback.lift_snd _ _ _

/-- The inclusions `Vᵢ ⟶ Uᵢ` and `V ⟶ U` are compatible with the projections from the limit. -/
theorem restrictToLarger_projection (i : D.LaterIndex) :
    (D.restrict V₀ hV₀).projection i ≫ D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i =
      D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫ (D.restrict U₀ hU₀).projection i := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToLarger_comp_toFixedStage U₀ hU₀ V₀ hV₀ hVU i,
      ← Category.assoc, (D.restrict V₀ hV₀).projection_comp_toFixedStage i, Category.assoc,
      (D.restrict U₀ hU₀).projection_comp_toFixedStage i,
      D.restrictToLargerLimit_comp_limitToFixedStage U₀ hU₀ V₀ hV₀ hVU]
  · change _ ≫ pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i) =
      _ ≫ pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i)
    rw [Category.assoc, D.restrictToLarger_comp_snd U₀ hU₀ V₀ hV₀ hVU i, Category.assoc,
      show (D.restrict U₀ hU₀).projection i ≫ pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i) =
          pullback.snd (U₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) ≫
            D.descent.limitCone.π.app (op i.1) from pullback.lift_snd _ _ _,
      ← Category.assoc, D.restrictToLargerLimit_comp_snd U₀ hU₀ V₀ hV₀ hVU]
    exact pullback.lift_snd _ _ _

end AlgebraicGeometry.RelativeDescentSituation

end
