/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineKernelBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Surjective morphisms of étale charts are coverings

A morphism of étale charts of an algebraic space is étale; when it is surjective it is a covering
in the small étale site.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.generate_singleton_mem_topology`

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Space.SmallEtale

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A surjective morphism of étale charts is a covering in the small étale site. -/
theorem generate_singleton_mem_topology {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {c c' : SmallEtale B S hS F} (a : c' ⟶ c)
    (ha : IsSurjective B S hS (yoneda.map ((toOver B S hS F).map a))) :
    Sieve.generate (Presieve.singleton a) ∈ topology B S hS F c := by
  have := CategoryTheory.MorphismProperty.inverseImage_isStableUnderBaseChange
    (BigFppfOver.toScheme B S hS) (@Surjective.{u})
  refine Precoverage.generate_mem_toGrothendieck ?_
  rw [precoverage_eq_comap, Precoverage.mem_comap_iff, Presieve.map_singleton]
  exact B.singleton_mem_etalePrecoverage _
    ((MorphismProperty.relative_map_iff (F := yoneda)
      (P := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).1
          ((surjective_yonedaMap_iff_surjective_pointsMap B S hS _).2 ha))
    (etale_toScheme_toOver_map B S hS F a)

end AlgebraicGeometry.Space.SmallEtale
