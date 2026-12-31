/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Properties.Charts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty

/-!
# Algebraic spaces locally of finite type over a locally Noetherian one

## Main results

* `AlgebraicGeometry.Space.hasEtaleLocalProperty_isLocallyNoetherian_of_isLocallyOfFiniteType`: such
  a space is locally Noetherian.

## References

* [Stacks Project, Tag 01T6](https://stacks.math.columbia.edu/tag/01T6)
* [Stacks Project, Tag 03E6](https://stacks.math.columbia.edu/tag/03E6)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- An algebraic space that is locally of finite type over a locally Noetherian algebraic space is
locally Noetherian. -/
theorem hasEtaleLocalProperty_isLocallyNoetherian_of_isLocallyOfFiniteType
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hN : HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :
    HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) := by
  obtain ⟨V, b, hbSurj, hbEtale, hVnoeth⟩ := hN
  obtain ⟨U, a, h, haEtale, hcomm, haSurj, -⟩ :=
    exists_etale_chart_square_over B S hS hX hY f V b hbEtale
  refine ⟨U, a, haSurj hbSurj, haEtale, ?_⟩
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V) := hVnoeth
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map h) :=
    hf U V a b h haEtale hbEtale hcomm
  exact LocallyOfFiniteType.isLocallyNoetherian ((BigFppfOver.toScheme B S hS).map h)

end AlgebraicGeometry.Space
