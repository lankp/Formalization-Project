/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LocallyNoetherianFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty

/-!
# Morphisms locally of finite type into a locally Noetherian space

## Main results

* `AlgebraicGeometry.Space.isLocallyNoetherian_of_isLocallyOfFiniteType`: a space locally of finite
  type over a locally Noetherian one is locally Noetherian ([Stacks, Tag 04ZK]).

## References

* [Stacks Project, Tag 04ZK](https://stacks.math.columbia.edu/tag/04ZK)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 04ZK.** If `f : X ⟶ Y` is locally of finite type and `Y` is locally Noetherian, then
`X` is locally Noetherian. -/
@[stacks 04ZK, ega "IV 1.3.3", ega "I 6.3.7" "locally Noetherian"]
theorem isLocallyNoetherian_of_isLocallyOfFiniteType
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (hN : HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :
    HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) := by
  obtain ⟨V, q, hq_surj, hq_etale, hV⟩ := hN
  obtain ⟨U, p, α, hcomm, hp_surj, hp_etale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V q hq_surj hq_etale
  have := hf U V p q α hp_etale hq_etale hcomm.symm
  have := hV
  exact ⟨U, p, hp_surj, hp_etale,
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian
      ((BigFppfOver.toScheme B S hS).map α)⟩

end AlgebraicGeometry.Space

end
