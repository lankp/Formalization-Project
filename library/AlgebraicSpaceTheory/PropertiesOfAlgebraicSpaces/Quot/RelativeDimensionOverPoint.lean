/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CurveFamilyOverPointVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverField
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionOpenness

/-!
# The relative dimension over a scheme with one point

## Main results

* `AlgebraicGeometry.Space.hasRelativeDimensionAt_iff_dimensionAtPoint_eq_of_subsingleton`: the
  relative dimension of an algebraic space over a scheme with at most one point is its dimension.

## References

* [Stacks, Tags 04N5 and 04NM]
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {k : BigFppfOver B S hS}

/-- Let `X` be an algebraic space over a scheme `k` with at most one point.  The relative dimension
of `X` at a point ([Stacks, Tag 04NM]) is `e` if and only if its dimension there
([Stacks, Tag 04N5]) is `e`. -/
theorem hasRelativeDimensionAt_iff_dimensionAtPoint_eq_of_subsingleton
    (hX : IsAlgebraicSpace B S hS X)
    (hk : Subsingleton ((BigFppfOver.toScheme B S hS).obj k)) (g : X ⟶ yoneda.obj k)
    (x : points B S hS X) (e : ℕ∞) :
    HasRelativeDimensionAt e B S hS g x ↔ dimensionAtPoint B S hS X hX x = (e : WithBot ℕ∞) := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X hX x
  have := isMultiplicative_presheaf_etale B S hS
  have hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (𝟙 (yoneda.obj k)) :=
    MorphismProperty.id_mem _ _
  have hcomm : yoneda.map (yoneda.preimage (a ≫ g)) ≫ 𝟙 (yoneda.obj k) = a ≫ g := by
    rw [Category.comp_id, yoneda.map_preimage]
  have hcl : (pointsEquivScheme B S hS U).symm (schemePoint B S hS U p) =
      p.class B S hS (yoneda.obj U) :=
    (pointsEquivScheme B S hS U).symm_apply_eq.2 rfl
  have hx : x = pointsMap B S hS (yoneda.obj U) a
      ((pointsEquivScheme B S hS U).symm (schemePoint B S hS U p)) := by
    rw [hcl]
    exact hp.symm
  rw [dimensionAtPoint_eq_of_etale_chart B S hS X hX x U a ha p hp, hx,
    hasRelativeDimensionAt_pointsMap_iff B S hS e g U k a (𝟙 (yoneda.obj k))
      (yoneda.preimage (a ≫ g)) ha hb hcomm (schemePoint B S hS U p),
    topologicalKrullDimAt_fiber_asFiber_eq_of_subsingleton]

end AlgebraicGeometry.Space
