/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/SituationData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.RelativeProjSectionRings
public import SchemeTheory.Divisors.RelativeProjGluing

/-!
# The graded rings of sections of a quasi-coherent graded algebra

Let `𝒜` be a commutative graded algebra over a scheme `S` with quasi-coherent homogeneous parts
([Stacks, Tag 01NN]). Over an affine open `U` its sections form a graded ring `𝒜(U)` with
degree-zero part a `Γ(S, U)`-algebra, and restriction is a homomorphism of graded rings.
`ChartsCartesian` says that `Proj 𝒜(U)` is the preimage of `U` in `Proj 𝒜(V)` for `U ⊆ V`.

## Main definitions

* `gradedRestrict`: the restriction of sections along `U ≤ V`, as a homomorphism of graded rings.
* `baseHom`: the homomorphism from the functions on `U` to the degree-zero part of the graded ring
  of sections over `U`.
* `ChartsCartesian`: for every inclusion `U ≤ V` of affine opens of the base, the image of the
  irrelevant ideal of `𝒜(V)` generates that of `𝒜(U)`, and the morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is
  an open immersion onto the preimage of `U`.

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

/-- The restriction of sections along `U ≤ V`, as a homomorphism of graded rings. -/
def gradedRestrict {U V : s.base.Opens} (h : U ≤ V) :
    s.sectionRingGrading V →+*ᵍ s.sectionRingGrading U where
  toRingHom := s.sectionRingRestrict U V h
  map_mem := by
    rintro n x ⟨a, rfl⟩
    exact ⟨_, ((sectionRingStructure s).restrict_of U V h n a).symm⟩

/-- The restriction as a homomorphism of graded rings is the restriction of sections. -/
@[simp]
theorem gradedRestrict_apply {U V : s.base.Opens} (h : U ≤ V) (x : s.sectionRing V) :
    s.gradedRestrict h x = s.sectionRingRestrict U V h x :=
  rfl

/-! ### The degree-zero identification -/

/-- The homomorphism from the functions on `U` to the degree-zero part of the graded ring of
sections over `U`. -/
def baseHom (U : s.base.Opens) :
    Γ(s.base, U) ⟶ CommRingCat.of (s.sectionRingGrading U 0) :=
  CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (s.sectionRingGrading U)).comp (s.sectionRingBaseMap U))

/-- The homomorphism from the functions on `U` to the graded ring of sections lands in degree zero.
-/
theorem sectionRingBaseMap_mem (U : s.base.Opens) (r : Γ(s.base, U)) :
    s.sectionRingBaseMap U r ∈ s.sectionRingGrading U 0 := by
  change (sectionRingStructure s).baseMap U r ∈ _
  rw [(sectionRingStructure s).baseMap_apply U r]
  exact ⟨_, rfl⟩

/-- The value of `baseHom` in the section ring is the image of the function. -/
theorem baseHom_apply_coe (U : s.base.Opens) (r : Γ(s.base, U)) :
    ((s.baseHom U) r : s.sectionRing U) = s.sectionRingBaseMap U r := by
  change (GradedRing.projZeroRingHom' (s.sectionRingGrading U)
    (s.sectionRingBaseMap U r) : s.sectionRing U) = _
  rw [GradedRing.projZeroRingHom'_apply_coe _
    (⟨s.sectionRingBaseMap U r, s.sectionRingBaseMap_mem U r⟩ : s.sectionRingGrading U 0)]

/-! ### The gluing datum -/

/-- The graded rings of sections over the affine opens of the base. -/
abbrev chartGrading (U : s.base.affineOpens) : ℕ → AddSubgroup (s.sectionRing U.1) :=
  s.sectionRingGrading U.1

/-- For every inclusion `U ≤ V` of affine opens of the base, the image of the irrelevant ideal of
`𝒜(V)` generates that of `𝒜(U)`, and the morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is an open immersion onto
the preimage of `U`. -/
structure ChartsCartesian : Prop where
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
