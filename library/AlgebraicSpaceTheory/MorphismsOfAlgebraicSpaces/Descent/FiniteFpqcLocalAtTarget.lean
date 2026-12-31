/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FiniteFpqcLocalAtTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteEtaleLocal
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank

/-!
# Finite locally free morphisms descend along fpqc coverings

## Main results

* `DCAG.Morphisms.isFiniteLocallyFree_descendsAlong`: finite locally free morphisms descend along
  surjective, flat and quasi-compact morphisms.
* `DCAG.Morphisms.isFiniteLocallyFreeOfRank_descendsAlong`: the same for finite locally free
  morphisms of rank `r`.

## References

* [Stacks Project, Tag 02LA](https://stacks.math.columbia.edu/tag/02LA)
* [Stacks Project, Tag 02VO](https://stacks.math.columbia.edu/tag/02VO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Morphisms

/-- **Stacks 02VO, first part.** If the base change of a morphism along a surjective, flat and
quasi-compact morphism is finite locally free, then so is the morphism. See also [SGA, 1 VIII 5.7].
-/
@[stacks 02VO "the descent step, finite locally free"]
theorem isFiniteLocallyFree_descendsAlong :
    MorphismProperty.DescendsAlong
      (@IsFiniteLocallyFree.{u} : MorphismProperty Scheme.{u})
      ((@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} : MorphismProperty Scheme.{u})) := by
  have hprop : (@IsFiniteLocallyFree.{u} : MorphismProperty Scheme.{u}) =
      (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) := by
    ext X S f
    rw [isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ ↦ ⟨a, b, c⟩⟩
  have _ := DCAG.Descent.isStableUnderBaseChange_surjective_inf_flat_inf_quasiCompact.{u}
  have _ :=
    AlgebraicGeometry.Space.isFinite_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  rw [hprop]
  have _ : MorphismProperty.DescendsAlong
      ((@IsFinite.{u} ⊓ @Flat.{u} : MorphismProperty Scheme.{u}))
      ((@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} : MorphismProperty Scheme.{u})) :=
    MorphismProperty.DescendsAlong.inf
  exact MorphismProperty.DescendsAlong.inf

/-- **Stacks 02VO, second part.** If the base change of a morphism along a surjective, flat and
quasi-compact morphism is finite locally free of rank `r`, then so is the morphism. See also [SGA, 1
VIII 5.7]. -/
@[stacks 02VO "the descent step, fixed degree"]
theorem isFiniteLocallyFreeOfRank_descendsAlong (r : ℕ) :
    MorphismProperty.DescendsAlong (IsFiniteLocallyFreeOfRank.property.{u} r)
      ((@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u} : MorphismProperty Scheme.{u})) := by
  have _ := isFiniteLocallyFree_descendsAlong.{u}
  refine ⟨fun {A X Y Z fst snd f g} hpb hQf hfst ↦ ?_⟩
  have hfstr : IsFiniteLocallyFreeOfRank fst r := hfst
  have hflf : IsFiniteLocallyFree fst := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree fst r
  obtain ⟨_, _, -⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation fst).mp hflf
  have hgflf : IsFiniteLocallyFree g :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := (@IsFiniteLocallyFree.{u} : MorphismProperty Scheme.{u})) hpb hQf hflf
  obtain ⟨_, _, -⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).mp hgflf
  refine (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g r).mpr fun z ↦ ?_
  obtain ⟨x, hx⟩ := hQf.1.1.1 z
  rw [← hx, ← Scheme.Hom.finrank_of_isPullback snd fst g f hpb.flip x]
  exact (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq fst r).mp hfstr x

end DCAG.Morphisms

end
