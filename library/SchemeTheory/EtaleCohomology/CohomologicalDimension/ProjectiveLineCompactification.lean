/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CohomologicalDimension/
ProjectiveLineCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints

/-!
# The dimension of the fibres of the projective line

## Main results

* `AlgebraicGeometry.topologicalKrullDim_fiber_projectiveLine_le_one`: the fibres of the projective
  line over a ring have dimension at most one. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- The fibres of the affine line over a ring have dimension at most one. -/
theorem topologicalKrullDim_pullback_spec_C_le_one {A : Type u} [CommRing A]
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

/-- In the second chart `Spec A[X]` of the projective line, the first chart is the complement of
`V(X)`. -/
theorem projectiveLineYChart_mem_range_xChart_iff (p : Spec (.of A[X])) :
    projectiveLineYChart A p ∈ Set.range (projectiveLineXChart A) ↔
      (X : A[X]) ∉ p.asIdeal := by
  rw [← mem_range_projectiveLinePuncturedChart_iff A p]
  have h := isPullback_projectiveLineCharts' A
  have hfst : Set.range (projectiveLinePuncturedChart A) =
      Set.range (pullback.fst (projectiveLineYChart A) (projectiveLineXChart A)) := by
    rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      show Set.range ⇑h.isoPullback.hom = Set.univ from
        (Scheme.homeoOfIso h.isoPullback).surjective.range_eq, Set.image_univ]
  rw [hfst, Scheme.Pullback.range_fst, Set.mem_preimage]

/-- The fibres of the projective line over a ring have dimension at most one. -/
theorem topologicalKrullDim_fiber_projectiveLine_le_one (t : Spec (.of A)) :
    topologicalKrullDim ((projectiveLine A ↘ Spec (.of A)).fiber t) ≤ 1 := by
  let g := projectiveLine A ↘ Spec (.of A)
  change topologicalKrullDim (g.fiber t) ≤ 1
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun z ↦ ?_
  obtain ⟨c, _, hc, hz⟩ : ∃ (c : Spec (.of A[X]) ⟶ projectiveLine A) (_ : IsOpenImmersion c),
      c ≫ g = projectiveLineAffineStructureMorphism A ∧ g.fiberι t z ∈ c.opensRange := by
    obtain h | h : g.fiberι t z ∈
        (projectiveLineXChart A).opensRange ⊔ (projectiveLineYChart A).opensRange := by
      rw [opensRange_projectiveLineXChart_sup_opensRange_projectiveLineYChart]
      trivial
    · exact ⟨_, inferInstance, projectiveLineXChart_comp_structureMorphism A, h⟩
    · exact ⟨_, inferInstance, projectiveLineYChart_comp_structureMorphism A, h⟩
  obtain ⟨p, rfl⟩ : z ∈ Set.range (pullback.snd c (g.fiberι t)) := by
    rwa [Scheme.Pullback.range_snd]
  rw [(pullback.snd c (g.fiberι t)).isOpenEmbedding.topologicalKrullDimAt_eq]
  refine (topologicalKrullDimAt_le_topologicalKrullDim p).trans ?_
  have e : pullback c (g.fiberι t) ≅
      pullback (Spec.map (CommRingCat.ofHom (C : A →+* A[X])))
        (Spec.map (Spec.preimage ((Spec (.of A)).fromSpecResidueField t))) :=
    pullbackRightPullbackFstIso g ((Spec (.of A)).fromSpecResidueField t)
      c ≪≫ pullback.congrHom hc
        (Spec.map_preimage ((Spec (.of A)).fromSpecResidueField t)).symm
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph]
  exact topologicalKrullDim_pullback_spec_C_le_one (Field.toIsField _) _

end ProjectiveLine

end AlgebraicGeometry
