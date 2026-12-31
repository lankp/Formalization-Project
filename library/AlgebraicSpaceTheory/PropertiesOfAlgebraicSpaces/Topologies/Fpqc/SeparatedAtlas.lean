/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/SeparatedAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; statements and proofs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import SchemeTheory.LimitsOfSchemes.SeparatedCoproduct

/-!
# A separated étale atlas

An algebraic space has a surjective étale chart whose scheme is separated.

## Main results

* `AlgebraicGeometry.IsAlgebraicSpace.exists_isSeparated_etale_surjective_atlas`: the chart.

## References

* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsAlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An algebraic space over $S$ has a surjective étale chart whose scheme is separated. -/
theorem exists_isSeparated_etale_surjective_atlas (hF : IsAlgebraicSpace B S hS F) :
    ∃ (U : BigFppfOver B S hS) (u : yoneda.obj U ⟶ F),
      Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj U) ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf u ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf u := by
  obtain ⟨U, u, I, Y, e, hus, hue, haff, -⟩ :=
    IsAlgebraicSpace.exists_etale_surjective_coproduct_affine_cover B S hS F hF
  exact ⟨U, u, Scheme.isSeparated_of_iso e (Scheme.isSeparated_sigma_of_isAffine Y haff),
    hus, hue⟩

end AlgebraicGeometry.IsAlgebraicSpace

end
