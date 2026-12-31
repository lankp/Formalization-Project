/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/Points.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations

/-!
# The point space of a decent algebraic space is Kolmogorov

## Main results

* `AlgebraicGeometry.Space.t0Space_points_of_hasFiniteChartFibers`: if the étale charts of an
  algebraic space `X` by affine schemes have finite fibres, then `|X|` is Kolmogorov

## References

* [Stacks Project, Tag 03K3](https://stacks.math.columbia.edu/tag/03K3)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `X` be an algebraic space whose étale charts by affine schemes have finite fibres, for
example a decent one. Then `|X|` is Kolmogorov ([Stacks, Tag 03K3]). -/
@[stacks 03K3]
theorem t0Space_points_of_hasFiniteChartFibers
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdecent : HasFiniteChartFibersAtEveryPoint B S hS X) :
    T0Space (points B S hS X) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨U, φ, hsurj, hφ⟩ := hX.exists_atlas
  obtain ⟨p, hp⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U φ).1 hsurj y
  obtain ⟨p₁, hp₁p, hφp₁⟩ := exists_specializes_pointsMap_eq_of_isEtale B S hS
    hxy.specializes (hdecent x) U φ hφ p hp
  obtain ⟨p₂, hp₂p₁, hφp₂⟩ := exists_specializes_pointsMap_eq_of_isEtale B S hS
    hxy.specializes' (hdecent y) U φ hφ p₁ hφp₁
  have hpp₂ : p = p₂ :=
    eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers B S hS hX hdecent U φ hφ p p₂
      (hp.trans hφp₂.symm) (hp₂p₁.trans hp₁p)
  have hinsep : Inseparable p₁ p := hp₁p.antisymm (hpp₂ ▸ hp₂p₁)
  have hpoints : p₁ = p :=
    (schemePointsHomeomorph B S hS U).injective
      (hinsep.map (schemePointsHomeomorph B S hS U).continuous).eq
  rw [← hφp₁, hpoints, hp]

end AlgebraicGeometry.Space

end
