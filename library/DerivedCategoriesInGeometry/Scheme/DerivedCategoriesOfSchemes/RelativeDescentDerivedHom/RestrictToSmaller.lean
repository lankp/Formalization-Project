/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentDerivedHom/RestrictToSmaller.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem

/-!
# Restriction to a smaller open in the relative descent situation

Let `V₀ ⊆ U₀` be quasi-compact opens of `X₀` in the relative descent situation. The morphisms
`V_i ⟶ U_i` and `V ⟶ U` are open immersions that commute with the transition morphisms and the
projections.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.restrictToLarger`: the morphism `V_i ⟶ U_i`.
* `AlgebraicGeometry.RelativeDescentSituation.restrictToLargerLimit`: the morphism `V ⟶ U`.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.opensRange_restrictToLarger`,
  `AlgebraicGeometry.RelativeDescentSituation.opensRange_restrictToLargerLimit`: their ranges are
  the preimages of `V₀`.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{v, u} I)

attribute [local implicit_reducible] restrict

variable (K₀ L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))
variable (U₀ : D.X₀.left.Opens) (hU₀ : IsCompact (U₀ : Set D.X₀.left))
variable (V₀ : D.X₀.left.Opens) (hV₀ : IsCompact (V₀ : Set D.X₀.left)) (hVU : V₀ ≤ U₀)

/-! ### Restriction to a smaller quasi-compact open -/

/-- The morphism `V_i = S_i ×_{S₀} V₀ ⟶ U_i = S_i ×_{S₀} U₀`. -/
def restrictToLarger (i : D.LaterIndex) :
    (D.restrict V₀ hV₀).schemeAt i ⟶ (D.restrict U₀ hU₀).schemeAt i :=
  pullback.lift ((D.restrict V₀ hV₀).toFixedStage i ≫ D.X₀.left.homOfLE hVU)
    (pullback.snd (V₀.ι ≫ D.X₀.hom) (D.baseMap i))
    (by
      change ((D.restrict V₀ hV₀).toFixedStage i ≫ D.X₀.left.homOfLE hVU) ≫ U₀.ι ≫ D.X₀.hom =
        pullback.snd (V₀.ι ≫ D.X₀.hom) (D.baseMap i) ≫ D.baseMap i
      rw [Category.assoc, ← Category.assoc (D.X₀.left.homOfLE hVU), Scheme.homOfLE_ι]
      exact pullback.condition)

/-- The morphism `V_i ⟶ U_i` lies over `V₀ ⟶ U₀`. -/
theorem restrictToLarger_comp_toFixedStage (i : D.LaterIndex) :
    D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i ≫ (D.restrict U₀ hU₀).toFixedStage i =
      (D.restrict V₀ hV₀).toFixedStage i ≫ D.X₀.left.homOfLE hVU :=
  pullback.lift_fst _ _ _

/-- The morphism `V_i ⟶ U_i` is a morphism over `S_i`. -/
theorem restrictToLarger_comp_snd (i : D.LaterIndex) :
    D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i ≫ pullback.snd (U₀.ι ≫ D.X₀.hom) (D.baseMap i) =
      pullback.snd (V₀.ι ≫ D.X₀.hom) (D.baseMap i) :=
  pullback.lift_snd _ _ _

/-- The morphisms `V_i ⟶ U_i ⟶ X_i` compose to `V_i ⟶ X_i`. -/
theorem restrictToLarger_comp_restrictToAmbient (i : D.LaterIndex) :
    D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i ≫ D.restrictToAmbient U₀ hU₀ i =
      D.restrictToAmbient V₀ hV₀ i := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i, ← Category.assoc,
      D.restrictToLarger_comp_toFixedStage U₀ hU₀ V₀ hV₀ hVU i, Category.assoc,
      Scheme.homOfLE_ι, D.restrictToAmbient_comp_toFixedStage V₀ hV₀ i]
  · rw [Category.assoc, D.restrictToAmbient_comp_snd U₀ hU₀ i,
      D.restrictToLarger_comp_snd U₀ hU₀ V₀ hV₀ hVU i, D.restrictToAmbient_comp_snd V₀ hV₀ i]

/-- The morphism `V_i ⟶ U_i` is an open immersion. -/
instance isOpenImmersion_restrictToLarger (i : D.LaterIndex) :
    IsOpenImmersion (D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i) := by
  have : IsOpenImmersion
      (D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i ≫ D.restrictToAmbient U₀ hU₀ i) := by
    rw [D.restrictToLarger_comp_restrictToAmbient U₀ hU₀ V₀ hV₀ hVU i]
    infer_instance
  exact IsOpenImmersion.of_comp _ (D.restrictToAmbient U₀ hU₀ i)

/-- Let `f ≫ a = b` for open immersions. The range of `f` is the preimage under `a` of the range of
`b`. -/
private theorem opensRange_eq_preimage_of_comp_eq {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (a : Y ⟶ Z) [IsOpenImmersion a] (b : X ⟶ Z) [IsOpenImmersion b]
    (hfab : f ≫ a = b) (W : Z.Opens) (hb : b.opensRange = W) :
    f.opensRange = a ⁻¹ᵁ W := by
  have key : a ''ᵁ f.opensRange = W := by
    subst hfab hb
    rw [Scheme.Hom.opensRange_comp]
  simpa only [Scheme.Hom.preimage_image_eq] using congrArg (a ⁻¹ᵁ ·) key

/-- The range of `V_i ⟶ U_i` is the preimage of `V₀`. -/
theorem opensRange_restrictToLarger (i : D.LaterIndex) :
    (D.restrictToLarger U₀ hU₀ V₀ hV₀ hVU i).opensRange =
      (D.restrict U₀ hU₀).toFixedStage i ⁻¹ᵁ U₀.ι ⁻¹ᵁ V₀ := by
  rw [opensRange_eq_preimage_of_comp_eq _ (D.restrictToAmbient U₀ hU₀ i) _
    (D.restrictToLarger_comp_restrictToAmbient U₀ hU₀ V₀ hV₀ hVU i) _
    (D.opensRange_restrictToAmbient V₀ hV₀ i)]
  exact congrArg (fun m ↦ m ⁻¹ᵁ V₀) (D.restrictToAmbient_comp_toFixedStage U₀ hU₀ i)

/-- The morphism `V = S ×_{S₀} V₀ ⟶ U = S ×_{S₀} U₀`. -/
def restrictToLargerLimit : (D.restrict V₀ hV₀).limitScheme ⟶ (D.restrict U₀ hU₀).limitScheme :=
  pullback.lift ((D.restrict V₀ hV₀).limitToFixedStage ≫ D.X₀.left.homOfLE hVU)
    (pullback.snd (V₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)))
    (by
      change ((D.restrict V₀ hV₀).limitToFixedStage ≫ D.X₀.left.homOfLE hVU) ≫ U₀.ι ≫ D.X₀.hom =
        pullback.snd (V₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) ≫
          D.descent.limitCone.π.app (op D.descent.base)
      rw [Category.assoc, ← Category.assoc (D.X₀.left.homOfLE hVU), Scheme.homOfLE_ι]
      exact pullback.condition)

/-- The morphism `V ⟶ U` lies over `V₀ ⟶ U₀`. -/
theorem restrictToLargerLimit_comp_limitToFixedStage :
    D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫ (D.restrict U₀ hU₀).limitToFixedStage =
      (D.restrict V₀ hV₀).limitToFixedStage ≫ D.X₀.left.homOfLE hVU :=
  pullback.lift_fst _ _ _

/-- The morphism `V ⟶ U` is a morphism over `S`. -/
theorem restrictToLargerLimit_comp_snd :
    D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫
        pullback.snd (U₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) =
      pullback.snd (V₀.ι ≫ D.X₀.hom) (D.descent.limitCone.π.app (op D.descent.base)) :=
  pullback.lift_snd _ _ _

/-- The morphisms `V ⟶ U ⟶ X` compose to `V ⟶ X`. -/
theorem restrictToLargerLimit_comp_restrictToAmbientLimit :
    D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫ D.restrictToAmbientLimit U₀ hU₀ =
      D.restrictToAmbientLimit V₀ hV₀ := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToAmbientLimit_comp_limitToFixedStage U₀ hU₀, ← Category.assoc,
      D.restrictToLargerLimit_comp_limitToFixedStage U₀ hU₀ V₀ hV₀ hVU, Category.assoc,
      Scheme.homOfLE_ι, D.restrictToAmbientLimit_comp_limitToFixedStage V₀ hV₀]
  · rw [Category.assoc, D.restrictToAmbientLimit_comp_snd U₀ hU₀,
      D.restrictToLargerLimit_comp_snd U₀ hU₀ V₀ hV₀ hVU, D.restrictToAmbientLimit_comp_snd V₀ hV₀]

/-- The morphism `V ⟶ U` is an open immersion. -/
instance isOpenImmersion_restrictToLargerLimit :
    IsOpenImmersion (D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU) := by
  have : IsOpenImmersion
      (D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU ≫ D.restrictToAmbientLimit U₀ hU₀) := by
    rw [D.restrictToLargerLimit_comp_restrictToAmbientLimit U₀ hU₀ V₀ hV₀ hVU]
    infer_instance
  exact IsOpenImmersion.of_comp _ (D.restrictToAmbientLimit U₀ hU₀)

/-- The range of `V ⟶ U` is the preimage of `V₀`. -/
theorem opensRange_restrictToLargerLimit :
    (D.restrictToLargerLimit U₀ hU₀ V₀ hV₀ hVU).opensRange =
      (D.restrict U₀ hU₀).limitToFixedStage ⁻¹ᵁ U₀.ι ⁻¹ᵁ V₀ := by
  rw [opensRange_eq_preimage_of_comp_eq _ (D.restrictToAmbientLimit U₀ hU₀) _
    (D.restrictToLargerLimit_comp_restrictToAmbientLimit U₀ hU₀ V₀ hV₀ hVU) _
    (D.opensRange_restrictToAmbientLimit V₀ hV₀)]
  exact congrArg (fun m ↦ m ⁻¹ᵁ V₀) (D.restrictToAmbientLimit_comp_limitToFixedStage U₀ hU₀)

/-- The morphisms `V_i ⟶ U_i` commute with the transition morphisms. -/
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

/-- The morphisms `V_i ⟶ U_i` and `V ⟶ U` commute with the projections. -/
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
