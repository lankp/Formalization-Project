/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CohomologicalDimension/ProjectiveLineCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.PolynomialAlgebra
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated

/-!
# The affine line inside the projective line over a ring

For a commutative ring `A`, the projective line `ℙ¹_A ⟶ Spec A` contains the affine line
`𝔸¹_A = Spec A[X]` as the open chart `j`, whose complement is the section at infinity
`i : Spec A ⟶ ℙ¹_A`, a closed immersion with `i ≫ g = 𝟙`; in the other chart `Spec A[Y]` the
affine line is the basic open `D(Y)`. The fibres of `g : ℙ¹_A ⟶ Spec A` have dimension at most
one. This is the geometry of the compactification `𝔸^d_K ⊂ ℙ¹ × 𝔸^{d-1}_K` used in the proof of
Stacks 0F0V, with `A = K[t₁, …, t_{d-1}]`.

## Main results

* `AlgebraicGeometry.projectiveLineYChart_mem_range_xChart_iff`: in the second chart, the first
  chart is `D(Y)`.
* `AlgebraicGeometry.topologicalKrullDim_fiber_projectiveLine_le_one`.
* `AlgebraicGeometry.topologicalKrullDim_pullback_spec_C_le_one`: the base change of the affine
  line to a field has dimension at most one.

## References

* [Stacks Project, Tag 0F0V](https://stacks.math.columbia.edu/tag/0F0V)
* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- **The affine line over a field has dimension one, after any base change to a field.** For a
ring map `φ : A ⟶ L` to a field, the base change of `Spec A[X] ⟶ Spec A` along `Spec φ` is
`Spec L[X]`, of dimension one. -/
public theorem topologicalKrullDim_pullback_spec_C_le_one {A : Type u} [CommRing A]
    {L : CommRingCat.{u}} (hL : IsField L) (φ : CommRingCat.of A ⟶ L) :
    topologicalKrullDim (pullback (Spec.map (CommRingCat.ofHom (C : A →+* A[X]))) (Spec.map φ) :
      Scheme.{u}) ≤
      1 := by
  let : Field L := hL.toField
  let : Algebra A L := φ.hom.toAlgebra
  rw [show φ = CommRingCat.ofHom (algebraMap A L) from rfl,
    show CommRingCat.ofHom (C : A →+* A[X]) = CommRingCat.ofHom (algebraMap A A[X]) from rfl]
  let e' : A[X] ⊗[A] L ≃ₐ[A] L[X] :=
    (Algebra.TensorProduct.comm A A[X] L).trans ((polyEquivTensor A L).symm.restrictScalars A)
  rw [IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso (pullbackSpecIso A A[X] L)).isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum (A[X] ⊗[A] L)) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_of_ringEquiv e'.toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

section ProjectiveLine

variable (A : Type u) [CommRing A]

/-- **In the second chart of the projective line, the first chart is `D(Y)`.** -/
public theorem projectiveLineYChart_mem_range_xChart_iff (p : Spec (.of A[X])) :
    projectiveLineYChart A p ∈ Set.range (projectiveLineXChart A) ↔
      (X : A[X]) ∉ p.asIdeal := by
  rw [← mem_range_projectiveLinePuncturedChart_iff A p]
  have h := isPullback_projectiveLineCharts' A
  have hfst : Set.range (projectiveLinePuncturedChart A) =
      Set.range (pullback.fst (projectiveLineYChart A) (projectiveLineXChart A)) := by
    rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range ⇑h.isoPullback.hom = Set.univ from
        (Scheme.homeoOfIso h.isoPullback).surjective.range_eq, Set.image_univ]
  rw [hfst, Scheme.Pullback.range_fst]
  rfl

/-- **The fibres of the projective line over a ring have dimension at most one.** Each point of a
fibre lies in the base change of one of the two charts, which is an open subscheme of the fibre
isomorphic to the base change of the affine line to the residue field. -/
public theorem topologicalKrullDim_fiber_projectiveLine_le_one (t : Spec (.of A)) :
    topologicalKrullDim ((projectiveLine A ↘ Spec (.of A)).fiber t) ≤ 1 := by
  let g := projectiveLine A ↘ Spec (.of A)
  change topologicalKrullDim (g.fiber t) ≤ 1
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun z => ?_
  rw [← TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim]
  obtain ⟨i, w, hw⟩ := (projectiveLineGluingData A).ι_jointly_surjective (g.fiberι t z)
  have hc : (projectiveLineGluingData A).ι i ≫ g = projectiveLineAffineStructureMorphism A :=
    (projectiveLineStructureMorphism A).2 i
  obtain ⟨p, rfl⟩ :
      z ∈ Set.range (pullback.snd ((projectiveLineGluingData A).ι i) (g.fiberι t)) := by
    rw [Scheme.Pullback.range_snd]
    exact ⟨w, hw⟩
  rw [(pullback.snd ((projectiveLineGluingData A).ι i) (g.fiberι t))
    |>.isOpenEmbedding.topologicalKrullDimAt_eq]
  refine (topologicalKrullDimAt_le_topologicalKrullDim p).trans ?_
  have e : pullback ((projectiveLineGluingData A).ι i) (g.fiberι t) ≅
      pullback (Spec.map (CommRingCat.ofHom (C : A →+* A[X])))
        (Spec.map (Spec.preimage ((Spec (.of A)).fromSpecResidueField t))) :=
    pullbackRightPullbackFstIso g ((Spec (.of A)).fromSpecResidueField t)
      ((projectiveLineGluingData A).ι i) ≪≫ pullback.congrHom hc
        (Spec.map_preimage ((Spec (.of A)).fromSpecResidueField t)).symm
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph]
  exact topologicalKrullDim_pullback_spec_C_le_one (Field.toIsField _) _

end ProjectiveLine

end AlgebraicGeometry

end
