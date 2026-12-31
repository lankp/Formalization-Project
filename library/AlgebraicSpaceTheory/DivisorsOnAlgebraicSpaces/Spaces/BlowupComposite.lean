/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupDivisorPullback
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSummands

/-!
# The composite of two blowups of an algebraic space

Let `Z` and `Y` be closed subspaces of an algebraic space `X`, `b : X' ⟶ X` the blowup of `X` in `Z`
and `b' : X'' ⟶ X'` the blowup of `X'` in `b⁻¹(Y)`. Then `b' ≫ b` is the blowup of `X` in `Z + Y`,
the closed subspace defined by the product of the two ideal sheaves.

## Main results

* `AlgebraicGeometry.Space.existsUnique_lift_comp_of_isBlowupAlong`: the unique lift through
  `b' ≫ b`.
* `AlgebraicGeometry.Space.isBlowupAlong_comp_of_isBlowupAlong'`: the composite is the blowup of `X`
  in `Z + Y`.

## References

* [Stacks Project, Tag 085Y](https://stacks.math.columbia.edu/tag/085Y)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
* [Stacks Project, Tag 085X](https://stacks.math.columbia.edu/tag/085X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X X' X'' : AlgebraicSpaces B S hS}

/-- The inverse image of `Z + Y` is an effective Cartier divisor if and only if the sum of the
inverse images of `Z` and `Y` is. -/
private theorem isPullbackDefined_sum_iff {V : AlgebraicSpaces B S hS} (f : V ⟶ X)
    (Z Y : ClosedSubspaces B S hS X.1) :
    IsPullbackDefined B S hS f (sumClosedSubspaces B S hS X Z Y) ↔
      IsEffectiveCartierDivisor B S hS V (sumClosedSubspaces B S hS V
        (preimageClosedSubspace f Z) (preimageClosedSubspace f Y)) := by
  exact Eq.to_iff (congrArg (IsEffectiveCartierDivisor B S hS V)
    (preimage_sumClosedSubspaces B S hS f Z Y))

/-- Let `b` be a blowup of `X` in `Z` and `b'` a blowup in `b⁻¹(Y)`. Every morphism `W ⟶ X` along
which the inverse image of `Z + Y` is an effective Cartier divisor factors uniquely through
`b' ≫ b`. -/
theorem existsUnique_lift_comp_of_isBlowupAlong
    {Z Y : ClosedSubspaces B S hS X.1} {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    {b' : X'' ⟶ X'}
    (hb' : IsBlowupAlong B S hS
      ⟨Y.1.preimage b.hom, isClosedSubspace_preimage B S hS b.hom Y.1 X.2 X'.2 Y.2⟩ b')
    {W : AlgebraicSpaces B S hS} (w : W ⟶ X)
    (hw : IsPullbackDefined B S hS w (sumClosedSubspaces B S hS X Z Y)) :
    ∃! l : W ⟶ X'', l ≫ (b' ≫ b) = w := by
  have hwsplit := (isPullbackDefined_sum_iff w Z Y).1 hw
  have hwZ : IsPullbackDefined B S hS w Z :=
    isEffectiveCartierDivisor_left_of_sumClosedSubspaces B S hS W _ _ hwsplit
  have hwY : IsPullbackDefined B S hS w Y :=
    isEffectiveCartierDivisor_right_of_sumClosedSubspaces B S hS W _ _ hwsplit
  obtain ⟨f₁, hf₁, hf₁u⟩ := hb.existsUnique_lift w hwZ
  have heq : (Y.1.preimage b.hom).preimage f₁.hom = Y.1.preimage w.hom := by
    rw [← Subfunctor.preimage_comp Y.1 f₁.hom b.hom,
      ← ObjectProperty.FullSubcategory.comp_hom, hf₁]
  have hf₁Y' : IsPullbackDefined B S hS f₁
      ⟨Y.1.preimage b.hom, isClosedSubspace_preimage B S hS b.hom Y.1 X.2 X'.2 Y.2⟩ :=
    isEffectiveCartierDivisor_of_subfunctor_eq heq hwY
  obtain ⟨f₂, hf₂, hf₂u⟩ := hb'.existsUnique_lift f₁ hf₁Y'
  refine ⟨f₂, show f₂ ≫ b' ≫ b = w by rw [← Category.assoc, hf₂, hf₁], ?_⟩
  intro l hl
  have hl' : l ≫ b' ≫ b = w := hl
  have hlb : l ≫ b' = f₁ :=
    hf₁u (l ≫ b') (show (l ≫ b') ≫ b = w by rw [Category.assoc]; exact hl')
  exact hf₂u l hlb

/-- Let `b'` be a blowup in `b⁻¹(Y)` along which the inverse image of `b⁻¹(Z)` is an effective
Cartier divisor. Then so is the inverse image of `Z + Y` along `b' ≫ b`. -/
theorem isPullbackDefined_comp_of_isBlowupAlong
    {Z Y : ClosedSubspaces B S hS X.1} {b : X' ⟶ X}
    {b' : X'' ⟶ X'}
    (hb' : IsBlowupAlong B S hS
      ⟨Y.1.preimage b.hom, isClosedSubspace_preimage B S hS b.hom Y.1 X.2 X'.2 Y.2⟩ b')
    (hZ : IsPullbackDefined B S hS b'
      ⟨Z.1.preimage b.hom, isClosedSubspace_preimage B S hS b.hom Z.1 X.2 X'.2 Z.2⟩) :
    IsPullbackDefined B S hS (b' ≫ b) (sumClosedSubspaces B S hS X Z Y) := by
  have h := (isPullbackDefined_sum_iff b' (preimageClosedSubspace b Z)
    (preimageClosedSubspace b Y)).2
    (isEffectiveCartierDivisor_sumClosedSubspaces B S hS X'' _ _ hZ hb'.isPullbackDefined)
  replace h := (congrArg (IsPullbackDefined B S hS b')
    (preimage_sumClosedSubspaces B S hS b Z Y).symm).mp h
  refine isEffectiveCartierDivisor_of_subfunctor_eq (D' :=
    ⟨((sumClosedSubspaces B S hS X Z Y).1.preimage b.hom).preimage b'.hom, _⟩) ?_ h
  exact Subfunctor.preimage_comp (sumClosedSubspaces B S hS X Z Y).1 b'.hom b.hom

/-- Let `b` be a blowup of `X` in `Z` and `b'` a blowup in `b⁻¹(Y)` along which the inverse image of
`b⁻¹(Z)` is an effective Cartier divisor. Then `b' ≫ b` is a blowup of `X` in `Z + Y`. -/
theorem isBlowupAlong_comp_of_isBlowupAlong
    {Z Y : ClosedSubspaces B S hS X.1} {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    {b' : X'' ⟶ X'}
    (hb' : IsBlowupAlong B S hS
      ⟨Y.1.preimage b.hom, isClosedSubspace_preimage B S hS b.hom Y.1 X.2 X'.2 Y.2⟩ b')
    (hZ : IsPullbackDefined B S hS b'
      ⟨Z.1.preimage b.hom, isClosedSubspace_preimage B S hS b.hom Z.1 X.2 X'.2 Z.2⟩) :
    IsBlowupAlong B S hS (sumClosedSubspaces B S hS X Z Y) (b' ≫ b) :=
  isBlowupAlong_of_existsUnique_lift
    (isPullbackDefined_comp_of_isBlowupAlong hb' hZ)
    (fun _ w hw ↦ existsUnique_lift_comp_of_isBlowupAlong hb hb' w hw)

section Constructed

/-- Let `Z` and `Y` be closed subspaces of an algebraic space `X`, `b : X' ⟶ X` a blowup of `X` in
`Z` and `b' : X'' ⟶ X'` a blowup of `X'` in `b⁻¹(Y)`. Then `b' ≫ b` is a blowup of `X` in
`Z + Y`. -/
@[stacks 085Y]
theorem isBlowupAlong_comp_of_isBlowupAlong'
    {Z Y : ClosedSubspaces B S hS X.1} {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    {b' : X'' ⟶ X'} (hb' : IsBlowupAlong B S hS (preimageClosedSubspace b Y) b')
    (P : Presentation B S hS X'.obj X'.property)
    (hcU : B.Contains (reesChartSituation (centreIdeal (preimageClosedSubspace b Y))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ (preimageClosedSubspace b Y))
        P).relativeProj)
    (hcR : B.Contains (reesRelationSituation (centreIdeal (preimageClosedSubspace b Y))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ (preimageClosedSubspace b Y))
        P).relativeProj)
    (hcRR : B.Contains (reesDoubleSituation (centreIdeal (preimageClosedSubspace b Y))
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ (preimageClosedSubspace b Y))
        P).relativeProj) :
    IsBlowupAlong B S hS (sumClosedSubspaces B S hS X Z Y) (b' ≫ b) :=
  isBlowupAlong_comp_of_isBlowupAlong hb hb'
    (isPullbackDefined_of_isBlowupAlong (preimageClosedSubspace b Y) P hcU hcR hcRR hb'
      (preimageClosedSubspace b Z) hb.isPullbackDefined)

end Constructed

end AlgebraicGeometry.Space

end
