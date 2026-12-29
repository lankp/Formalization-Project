/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/SituationData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.RelativeProjSectionRings
public import SchemeTheory.Divisors.RelativeProjGluing

/-!
# From the relative `Proj` situation to the relative `Proj` gluing datum

The input of relative `Proj` is a `DCAG.RelativeProj.Situation`: a scheme `S` together with a
quasi-coherent, commutative, nonnegatively graded `𝒪_S`-algebra `𝒜`. What the gluing
construction of `library/SchemeTheory/Divisors/RelativeProjGluing.lean` consumes is a
`DCAG.RelativeProj.Data`: an honest graded ring for every affine open of `S`, with restriction
maps, a degree-zero identification, and the two topological conditions that make the charts fit
together.

This file builds the second from the first. The graded rings are the rings
`DCAG.RelativeProj.Situation.sectionRing` of homogeneous local sections, graded by
`DCAG.RelativeProj.Situation.sectionRingGrading`, with their restriction maps as homomorphisms
of graded rings, and with the degree-zero part identified with the sections of the structure
sheaf compatibly with restriction.

## Main definitions

* `DCAG.RelativeProj.Situation.gradedRestrict` is the restriction map of section rings along an
  inclusion of opens, as a homomorphism of graded rings.
* `DCAG.RelativeProj.Situation.baseHom` is the degree-zero identification
  `Γ(S, U) ⟶ 𝒜(U)₀`.
* `DCAG.RelativeProj.Situation.ChartsCartesian` is the condition that the comparison morphisms
  of charts are defined, are open immersions, and have image the preimage of the smaller open.
* `DCAG.RelativeProj.Situation.data` assembles a `DCAG.RelativeProj.Data` from a situation
  satisfying that condition.

## Implementation notes

The three fields of `DCAG.RelativeProj.Situation.ChartsCartesian` are: that the irrelevant
ideal of `𝒜(U)` is covered by that of `𝒜(V)`, so that the comparison morphism
`Proj 𝒜(U) ⟶ Proj 𝒜(V)` exists; that the comparison is an open immersion; and that its image is
the preimage of `U`. By `AlgebraicGeometry.IsOpenImmersion.isPullback` the last two say that the
square of charts is cartesian, and conversely a cartesian square over the open immersion
`U ⟶ V` has both of them.

The degree-zero identification is the composite of
`DCAG.RelativeProj.Situation.sectionRingBaseMap` with the degree-zero projection
`GradedRing.projZeroRingHom'`, so that `DCAG.RelativeProj.Situation.baseHom_gradedRestrict`
follows from `GradedRingHom.map_directSumDecompose`.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NP](https://stacks.math.columbia.edu/tag/01NP)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal Graded

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-! ### The graded restriction maps -/

/-- Restriction of homogeneous local sections along an inclusion `U ≤ V` of opens, as a
homomorphism of graded rings: the ring homomorphism is
`DCAG.RelativeProj.Situation.sectionRingRestrict`, and it preserves degrees because on a
homogeneous section it is the restriction in that homogeneous piece. -/
public def gradedRestrict {U V : s.base.Opens} (h : U ≤ V) :
    s.sectionRingGrading V →+*ᵍ s.sectionRingGrading U where
  toRingHom := s.sectionRingRestrict U V h
  map_mem := by
    rintro n x ⟨a, rfl⟩
    exact ⟨_, ((sectionRingStructure s).restrict_of U V h n a).symm⟩

/-- The graded restriction map is `DCAG.RelativeProj.Situation.sectionRingRestrict` on
elements. -/
@[simp]
public theorem gradedRestrict_apply {U V : s.base.Opens} (h : U ≤ V) (x : s.sectionRing V) :
    s.gradedRestrict h x = s.sectionRingRestrict U V h x :=
  rfl

/-! ### The degree-zero identification -/

/-- The identification of the degree-zero part of the graded ring of sections over `U` with the
sections of the structure sheaf over `U`: the canonical map
`DCAG.RelativeProj.Situation.sectionRingBaseMap` followed by the projection to degree zero,
which is the identity on its image. -/
public def baseHom (U : s.base.Opens) :
    Γ(s.base, U) ⟶ CommRingCat.of (s.sectionRingGrading U 0) :=
  CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (s.sectionRingGrading U)).comp (s.sectionRingBaseMap U))

/-- The canonical map to the graded section ring lands in degree zero. -/
public theorem sectionRingBaseMap_mem (U : s.base.Opens) (r : Γ(s.base, U)) :
    s.sectionRingBaseMap U r ∈ s.sectionRingGrading U 0 := by
  change (sectionRingStructure s).baseMap U r ∈ _
  rw [(sectionRingStructure s).baseMap_apply U r]
  exact ⟨_, rfl⟩

/-- The degree-zero identification is the canonical map, read inside the section ring. -/
public theorem baseHom_apply_coe (U : s.base.Opens) (r : Γ(s.base, U)) :
    ((s.baseHom U) r : s.sectionRing U) = s.sectionRingBaseMap U r := by
  change (GradedRing.projZeroRingHom' (s.sectionRingGrading U)
    (s.sectionRingBaseMap U r) : s.sectionRing U) = _
  rw [GradedRing.projZeroRingHom'_apply_coe _
    (⟨s.sectionRingBaseMap U r, s.sectionRingBaseMap_mem U r⟩ : s.sectionRingGrading U 0)]

/-! ### The gluing datum -/

/-- The family of graded rings of a situation, indexed by the affine opens of the base: the
grading of `DCAG.RelativeProj.Situation.sectionRing` by its homogeneous summands. -/
public abbrev chartGrading (U : s.base.affineOpens) : ℕ → AddSubgroup (s.sectionRing U.1) :=
  s.sectionRingGrading U.1

/-- For every inclusion `U ≤ V` of affine opens of the base, the irrelevant ideal of `𝒜(U)` is
covered by that of `𝒜(V)`, so that the comparison morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is defined,
and that comparison is an open immersion whose image is the preimage of `U`. -/
public structure ChartsCartesian : Prop where
  /-- The irrelevant ideal of `𝒜(U)` is covered by that of `𝒜(V)`. -/
  irrelevant_le : ∀ {U V : s.base.affineOpens} (h : U ≤ V),
    (s.chartGrading U)₊ ≤ ((s.chartGrading V)₊).map (s.gradedRestrict h)
  /-- The comparison morphism is an open immersion. -/
  isOpenImmersion_map : ∀ {U V : s.base.affineOpens} (h : U ≤ V),
    IsOpenImmersion (Proj.map (s.gradedRestrict h) (irrelevant_le h))
  /-- Its image is the preimage of `U`. -/
  opensRange_map : ∀ {U V : s.base.affineOpens} (h : U ≤ V),
    chartToOpen (s.chartGrading) V (s.baseHom V.1) ⁻¹ᵁ (s.base.homOfLE h).opensRange =
      (Proj.map (s.gradedRestrict h) (irrelevant_le h)).opensRange

end DCAG.RelativeProj.Situation

end
