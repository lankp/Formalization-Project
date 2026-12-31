/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/BaseChangeFunctorial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.SectionRingBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.SituationData
public import SchemeTheory.LimitsOfSchemes.RestrictSections

/-!
# Compatibility of base change with restriction

Let `𝒜` and `𝒜'` be quasi-coherent graded algebras on `S` and `S'`, with a homomorphism `g^* 𝒜 ⟶ 𝒜'`
for a morphism `g : S' ⟶ S`. The homomorphisms `𝒜(W) ⟶ 𝒜'(W')` for `W' ≤ g⁻¹ W` are compatible with
restriction in `W` and in `W'`.

## Main results

* `pieceSectionHom_target_le`: restriction from `W₂` to `W₁` followed by `𝒜_n(W₁) ⟶ 𝒜'_n(W')` is
  `𝒜_n(W₂) ⟶ 𝒜'_n(W')`.
* `pieceSectionHom_source_le`: the map `𝒜_n(W) ⟶ 𝒜'_n(W₂')` followed by restriction to `W₁'` is
  `𝒜_n(W) ⟶ 𝒜'_n(W₁')`.
* `sectionRingBaseChange_sectionRingRestrict`: on elements: restriction from `W₂` to `W₁` followed
  by `𝒜(W₁) ⟶ 𝒜'(W')` is `𝒜(W₂) ⟶ 𝒜'(W')`.
* `sectionRingRestrict_sectionRingBaseChange`: on elements: `𝒜(W) ⟶ 𝒜'(W₂')` followed by restriction
  to `W₁'` is `𝒜(W) ⟶ 𝒜'(W₁')`.
* `gradedBaseChange_comp_gradedRestrict`: restriction from `W₂` to `W₁` followed by `𝒜(W₁) ⟶ 𝒜'(W')`
  is `𝒜(W₂) ⟶ 𝒜'(W')`.
* `gradedRestrict_comp_gradedBaseChange`: the homomorphism `𝒜(W) ⟶ 𝒜'(W₂')` followed by restriction
  to `W₁'` is `𝒜(W) ⟶ 𝒜'(W₁')`.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum

universe u

namespace DCAG.RelativeProj.Situation

variable {s s' : Situation.{u}} (g : s'.base ⟶ s.base)
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)

/-! ### The degreewise components are functorial in each open -/

/-- Restriction from `W₂` to `W₁` followed by `𝒜_n(W₁) ⟶ 𝒜'_n(W')` is `𝒜_n(W₂) ⟶ 𝒜'_n(W')`. -/
theorem pieceSectionHom_target_le (n : ℕ) {W₁ W₂ : s.base.Opens} (h₁₂ : W₁ ≤ W₂)
    (W' : s'.base.Opens) (h₁ : W' ≤ g ⁻¹ᵁ W₁) (h₂ : W' ≤ g ⁻¹ᵁ W₂)
    (a : s.sectionPieces W₂ n) :
    pieceSectionHom g Φ n W₁ W' h₁
        ((s.algebra.piece (n : ℤ)).val.map (homOfLE h₁₂).op a)
      = pieceSectionHom g Φ n W₂ W' h₂ a :=
  (pieceSectionHom_apply g Φ n W₁ W' h₁ _).trans
    ((congrArg (fun z ↦ (Φ.app (n : ℤ)).val.app (op W') z)
        (DCAG.AlgebraicGeometry.ModuleLimits.pullbackSection_target_le g
          (s.algebra.piece (n : ℤ)) h₁₂ W' h₂ h₁ a)).trans
      (pieceSectionHom_apply g Φ n W₂ W' h₂ a).symm)

/-- The map `𝒜_n(W) ⟶ 𝒜'_n(W₂')` followed by restriction to `W₁'` is `𝒜_n(W) ⟶ 𝒜'_n(W₁')`. -/
theorem pieceSectionHom_source_le (n : ℕ) (W : s.base.Opens)
    {W₁' W₂' : s'.base.Opens} (h' : W₁' ≤ W₂') (h₂ : W₂' ≤ g ⁻¹ᵁ W) (h₁ : W₁' ≤ g ⁻¹ᵁ W)
    (a : s.sectionPieces W n) :
    (s'.algebra.piece (n : ℤ)).val.map (homOfLE h').op (pieceSectionHom g Φ n W W₂' h₂ a)
      = pieceSectionHom g Φ n W W₁' h₁ a := by
  refine Eq.trans ?_ (pieceSectionHom_apply g Φ n W W₁' h₁ a).symm
  refine Eq.trans (congrArg ((s'.algebra.piece (n : ℤ)).val.map (homOfLE h').op)
    (pieceSectionHom_apply g Φ n W W₂' h₂ a)) ?_
  refine ((PresheafOfModules.naturality_apply (Φ.app (n : ℤ)).val (homOfLE h').op
    (Scheme.Modules.pullbackSection g (s.algebra.piece (n : ℤ)) W W₂' h₂ a)).symm).trans ?_
  exact congrArg (fun z ↦ (Φ.app (n : ℤ)).val.app (op W₁') z)
    (DCAG.AlgebraicGeometry.ModuleLimits.pullbackSection_shrink g
      (s.algebra.piece (n : ℤ)) W W₂' W₁' h₂ h' h₁ a)

/-! ### Functoriality of the base change of section rings -/

/-- On elements: restriction from `W₂` to `W₁` followed by `𝒜(W₁) ⟶ 𝒜'(W')` is `𝒜(W₂) ⟶ 𝒜'(W')`. -/
theorem sectionRingBaseChange_sectionRingRestrict {W₁ W₂ : s.base.Opens} (h₁₂ : W₁ ≤ W₂)
    (W' : s'.base.Opens) (h₁ : W' ≤ g ⁻¹ᵁ W₁) (h₂ : W' ≤ g ⁻¹ᵁ W₂) (x : s.sectionRing W₂) :
    sectionRingBaseChange g Φ W₁ W' h₁ (sectionRingRestrict s W₁ W₂ h₁₂ x)
      = sectionRingBaseChange g Φ W₂ W' h₂ x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of n a =>
      exact (congrArg (fun z : s.sectionRing W₁ ↦ sectionRingBaseChange g Φ W₁ W' h₁ z)
          ((sectionRingStructure s).restrict_of W₁ W₂ h₁₂ n a)).trans
        ((sectionRingBaseChange_of g Φ W₁ W' h₁ n _).trans
          ((congrArg (DirectSum.of (s'.sectionPieces W') n)
              (pieceSectionHom_target_le g Φ n h₁₂ W' h₁ h₂ a)).trans
            (sectionRingBaseChange_of g Φ W₂ W' h₂ n a).symm))
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- On elements: `𝒜(W) ⟶ 𝒜'(W₂')` followed by restriction to `W₁'` is `𝒜(W) ⟶ 𝒜'(W₁')`. -/
theorem sectionRingRestrict_sectionRingBaseChange (W : s.base.Opens)
    {W₁' W₂' : s'.base.Opens} (h' : W₁' ≤ W₂') (h₂ : W₂' ≤ g ⁻¹ᵁ W) (h₁ : W₁' ≤ g ⁻¹ᵁ W)
    (x : s.sectionRing W) :
    sectionRingRestrict s' W₁' W₂' h' (sectionRingBaseChange g Φ W W₂' h₂ x)
      = sectionRingBaseChange g Φ W W₁' h₁ x := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | of n a =>
      exact (congrArg (fun z : s'.sectionRing W₂' ↦ sectionRingRestrict s' W₁' W₂' h' z)
          (sectionRingBaseChange_of g Φ W W₂' h₂ n a)).trans
        (((sectionRingStructure s').restrict_of W₁' W₂' h' n _).trans
          ((congrArg (DirectSum.of (s'.sectionPieces W₁') n)
              (pieceSectionHom_source_le g Φ n W h' h₂ h₁ a)).trans
            (sectionRingBaseChange_of g Φ W W₁' h₁ n a).symm))
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-! ### Functoriality of the base change of graded rings -/

/-- Restriction from `W₂` to `W₁` followed by `𝒜(W₁) ⟶ 𝒜'(W')` is `𝒜(W₂) ⟶ 𝒜'(W')`. -/
theorem gradedBaseChange_comp_gradedRestrict {W₁ W₂ : s.base.Opens} (h₁₂ : W₁ ≤ W₂)
    (W' : s'.base.Opens) (h₁ : W' ≤ g ⁻¹ᵁ W₁) (h₂ : W' ≤ g ⁻¹ᵁ W₂) :
    (gradedBaseChange g Φ W₁ W' h₁).comp (s.gradedRestrict h₁₂)
      = gradedBaseChange g Φ W₂ W' h₂ :=
  DFunLike.ext _ _ fun x ↦
    sectionRingBaseChange_sectionRingRestrict g Φ h₁₂ W' h₁ h₂ x

/-- The homomorphism `𝒜(W) ⟶ 𝒜'(W₂')` followed by restriction to `W₁'` is `𝒜(W) ⟶ 𝒜'(W₁')`. -/
theorem gradedRestrict_comp_gradedBaseChange (W : s.base.Opens)
    {W₁' W₂' : s'.base.Opens} (h' : W₁' ≤ W₂') (h₂ : W₂' ≤ g ⁻¹ᵁ W) (h₁ : W₁' ≤ g ⁻¹ᵁ W) :
    (s'.gradedRestrict h').comp (gradedBaseChange g Φ W W₂' h₂)
      = gradedBaseChange g Φ W W₁' h₁ :=
  DFunLike.ext _ _ fun x ↦
    sectionRingRestrict_sectionRingBaseChange g Φ W h' h₂ h₁ x

end DCAG.RelativeProj.Situation

end
