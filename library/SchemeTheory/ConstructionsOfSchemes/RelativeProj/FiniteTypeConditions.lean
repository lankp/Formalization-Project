/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/FiniteTypeConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Divisors.WeilDivisorClass.RelativeProjFiniteType
public import SchemeTheory.Divisors.WeilDivisorClass.RelativeProjQuasiCompact

/-!
# Finite type conditions for a graded algebra

Let `𝒜` be a quasi-coherent graded algebra on `S` such that `𝒜₀` is an `𝒪_S`-module of
finite type.  Then `𝒜` is of finite type over `𝒜₀` if and only if it is of finite type over `𝒪_S`.

## Main definitions

* `DCAG.RelativeProj.Situation.IsDegreeZeroFiniteType`: `𝒜₀` is an `𝒪_S`-module of finite type.
* `DCAG.RelativeProj.Situation.IsFiniteTypeOverBase`: `𝒜` is an `𝒪_S`-algebra of finite type.

## Main results

* `DCAG.RelativeProj.Situation.properFiniteType_tfae`: the equivalence.
* `DCAG.RelativeProj.Situation.isFiniteType_of_isFiniteTypeOverBase`: the conditions imply
  `DCAG.RelativeProj.Situation.IsFiniteType`: `𝒜` is of finite type over `𝒜₀` ([Stacks, Tag 07ZY]).

## References

* [Stacks Project, Tag 084I](https://stacks.math.columbia.edu/tag/084I)
* [Stacks Project, Tag 07ZY](https://stacks.math.columbia.edu/tag/07ZY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- The degree-zero part of the graded algebra is a finite module over `Γ(S, U)` on every affine
open `U`. -/
def IsDegreeZeroFiniteType : Prop :=
  ∀ U : s.base.Opens, IsAffineOpen U →
    (show Γ(s.base, U) →+* s.sectionRingGrading U 0 from (s.sectionRingZeroMap U).hom).Finite

/-- The graded ring of sections is an algebra of finite type over `Γ(S, U)` on every affine open
`U`. -/
def IsFiniteTypeOverBase : Prop :=
  ∀ U : s.base.Opens, IsAffineOpen U →
    (show Γ(s.base, U) →+* s.sectionRing U from s.sectionRingBaseMap U).FiniteType

/-- The map from `Γ(S, U)` to the graded ring of sections factors through the degree-zero part. -/
private theorem algebraMap_comp_sectionRingZeroMap (U : s.base.Opens) :
    (algebraMap (s.sectionRingGrading U 0) (s.sectionRing U)).comp
        (show Γ(s.base, U) →+* s.sectionRingGrading U 0 from (s.sectionRingZeroMap U).hom) =
      (show Γ(s.base, U) →+* s.sectionRing U from s.sectionRingBaseMap U) := by
  ext r i
  have hmem : s.sectionRingBaseMap U r ∈ s.sectionRingGrading U 0 := by
    change s.sectionRingBaseMap U r ∈ (DirectSum.of (s.sectionPieces U) 0).range
    let r' : (forget₂ CommRingCat RingCat).obj Γ(s.base, U) := r
    change (s.sectionRingStructure).baseMap U r' ∈ _
    rw [(s.sectionRingStructure).baseMap_apply U r']
    exact ⟨_, rfl⟩
  have hproj : (s.sectionRingZeroMap U).hom r = ⟨s.sectionRingBaseMap U r, hmem⟩ := by
    refine Subtype.ext ?_
    change GradedRing.projZeroRingHom (s.sectionRingGrading U)
      (s.sectionRingBaseMap U r) = s.sectionRingBaseMap U r
    rw [GradedRing.projZeroRingHom_apply,
      DirectSum.decompose_of_mem_same (s.sectionRingGrading U) hmem]
  change (((s.sectionRingZeroMap U).hom r : s.sectionRingGrading U 0) : s.sectionRing U) i =
    (s.sectionRingBaseMap U r) i
  rw [hproj]

/-- If the degree-zero part is finite over `Γ(S, U)` and the graded ring is of finite type over it,
the graded ring is of finite type over `Γ(S, U)`. -/
private theorem finiteType_sectionRingBaseMap (U : s.base.Opens)
    (hzero : (show Γ(s.base, U) →+* s.sectionRingGrading U 0 from
      (s.sectionRingZeroMap U).hom).Finite)
    (hdeg : Algebra.FiniteType (s.sectionRingGrading U 0) (s.sectionRing U)) :
    (show Γ(s.base, U) →+* s.sectionRing U from s.sectionRingBaseMap U).FiniteType := by
  rw [← algebraMap_comp_sectionRingZeroMap]
  exact (RingHom.finiteType_algebraMap.mpr hdeg).comp hzero.to_finiteType

/-- If the graded ring is of finite type over `Γ(S, U)`, it is so over its degree-zero part. -/
private theorem finiteType_overDegreeZero (U : s.base.Opens)
    (hft : (show Γ(s.base, U) →+* s.sectionRing U from s.sectionRingBaseMap U).FiniteType) :
    Algebra.FiniteType (s.sectionRingGrading U 0) (s.sectionRing U) := by
  rw [← RingHom.finiteType_algebraMap]
  rw [← algebraMap_comp_sectionRingZeroMap] at hft
  exact hft.of_comp_finiteType

/-- If the degree-zero part of the graded algebra is of finite type as a module, the algebra is of
finite type over it if and only if it is of finite type over the structure sheaf. -/
@[stacks 084I "over every affine open"]
theorem properFiniteType_tfae :
    List.TFAE
      [s.IsDegreeZeroFiniteType ∧ s.IsFiniteTypeOverDegreeZero,
        s.IsDegreeZeroFiniteType ∧ s.IsFiniteTypeOverBase] := by
  tfae_have 1 → 2 := fun ⟨hzero, hdeg⟩ ↦
    ⟨hzero, fun U hU ↦ finiteType_sectionRingBaseMap s U (hzero U hU) (hdeg U hU)⟩
  tfae_have 2 → 1 := fun ⟨hzero, hft⟩ ↦
    ⟨hzero, fun U hU ↦ finiteType_overDegreeZero s U (hft U hU)⟩
  tfae_finish

/-- Every point of a scheme has an affine open neighbourhood. -/
private theorem exists_isAffineOpen_mem (X : Scheme.{u}) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨V, hV, hxV, -⟩ :=
    Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨V, hV, hxV⟩

/-- If the graded algebra is of finite type over the structure sheaf on every affine open, it is so
on an affine neighbourhood of every point, which is the hypothesis of [Stacks, Tag 07ZY]. -/
theorem isFiniteType_of_isFiniteTypeOverBase (h : s.IsFiniteTypeOverBase) : s.IsFiniteType := by
  intro x
  obtain ⟨U, hU, hxU⟩ := exists_isAffineOpen_mem s.base x
  exact ⟨U, hU, hxU, h U hU⟩

end DCAG.RelativeProj.Situation
