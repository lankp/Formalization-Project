/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/StandardRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.Topologies.StandardCoverings
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Refinement by standard coverings

## Main results

* `AlgebraicGeometry.exists_standardCovering_refinement`: a covering of an affine scheme for the
  fppf, syntomic, smooth, étale or Zariski topology has a refinement by a standard covering.

## References

* [Stacks Project, Tag 03XA](https://stacks.math.columbia.edu/tag/03XA)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- If a family `U` has a refinement by a standard covering, then also by one with index set in the
universe of the index set of `U`. -/
theorem IsStandardCovering.exists_reindex (τ : CoveringTopology)
    {T : Scheme.{u}} [IsAffine T] (U : PreZeroHypercover.{v} T)
    (W : PreZeroHypercover.{u} T) (r : W.Hom U)
    (h : IsStandardCovering τ W.X W.f) :
    ∃ (V : PreZeroHypercover.{v} T) (_ : V.Hom U), IsStandardCovering τ V.X V.f := by
  classical
  have := h.finite_index
  let : Fintype W.I₀ := Fintype.ofFinite W.I₀
  let e : W.I₀ ≃ Fin (Fintype.card W.I₀) := Fintype.equivFin W.I₀
  let ix : ULift.{v} (Fin (Fintype.card W.I₀)) → W.I₀ := fun i ↦ e.symm i.down
  let V : PreZeroHypercover.{v} T :=
    { I₀ := ULift.{v} (Fin (Fintype.card W.I₀)), X i := W.X (ix i), f i := W.f (ix i) }
  refine ⟨V, ⟨fun i ↦ r.s₀ (ix i), fun i ↦ r.h₀ (ix i), fun i ↦ r.w₀ (ix i)⟩, ?_⟩
  refine ⟨inferInstance, fun i ↦ h.affine_source (ix i), ?_,
    fun i ↦ by cases τ <;> exact h.standard (ix i)⟩
  refine Set.iUnion_eq_univ_iff.mpr fun x ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h.jointly_surjective ▸ Set.mem_univ x)
  refine ⟨ULift.up (e i), ?_⟩
  change x ∈ Set.range (W.f (ix (ULift.up (e i))))
  rwa [show ix (ULift.up (e i)) = i from e.symm_apply_apply i]

/-- The members of a covering are jointly surjective. -/
private theorem iUnion_range_eq_univ_of_mem_precoverage {P : MorphismProperty Scheme.{u}}
    {T : Scheme.{u}} {V : PreZeroHypercover.{v} T} (h : V.presieve₀ ∈ Scheme.precoverage P T) :
    (⋃ i, Set.range (V.f i)) = Set.univ :=
  Set.iUnion_eq_univ_iff.mpr ((Scheme.presieve₀_mem_precoverage_iff V).mp h).1

section

variable {T : Scheme.{u}} [IsAffine T] (U : PreZeroHypercover.{v} T)

private theorem exists_standardFppfCovering_refinement
    (hU : U.presieve₀ ∈ Scheme.precoverage (coveringMorphismProperty .fppf) T) :
    ∃ (V : PreZeroHypercover.{v} T) (_ : V.Hom U), IsStandardCovering .fppf V.X V.f := by
  let Uc : T.Cover (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) :=
    { __ := U, mem₀ := by simpa [coveringMorphismProperty] using hU }
  have : MorphismProperty.RespectsLeft
      (@Flat ⊓ @LocallyOfFinitePresentation) @IsOpenImmersion :=
    ⟨fun i _ f hf ↦ ⟨MorphismProperty.comp_mem @Flat i f inferInstance hf.1,
      MorphismProperty.comp_mem @LocallyOfFinitePresentation i f inferInstance hf.2⟩⟩
  have : QuasiCompactCover Uc.toPreZeroHypercover := by
    refine QuasiCompactCover.of_isOpenMap fun i ↦ ?_
    have : Flat (Uc.f i) := (Uc.map_prop i).1
    have : LocallyOfFinitePresentation (Uc.f i) := (Uc.map_prop i).2
    exact isOpenMap_of_generalizingMap _ (Flat.generalizingMap _)
  obtain ⟨W, r, hfin, _⟩ := QuasiCompactCover.exists_hom Uc
  refine ⟨W.cover.toPreZeroHypercover, r, hfin,
    fun i ↦ inferInstanceAs (IsAffine (Spec (W.X i))),
    iUnion_range_eq_univ_of_mem_precoverage W.cover.mem₀, fun i ↦ ?_⟩
  have : IsAffine (W.cover.X i) := inferInstanceAs (IsAffine (Spec (W.X i)))
  exact ⟨(W.cover.map_prop i).1,
    FinitePresentation.mk (W.cover.map_prop i).2 inferInstance inferInstance⟩

private theorem exists_standardSyntomicCovering_refinement
    (hU : U.presieve₀ ∈ Scheme.precoverage (coveringMorphismProperty .syntomic) T) :
    ∃ (V : PreZeroHypercover.{v} T) (_ : V.Hom U), IsStandardCovering .syntomic V.X V.f := by
  obtain ⟨W, r, hfin, hstandard, _⟩ := exists_finite_affine_standardSyntomic_refinement U
    ⟨((Scheme.presieve₀_mem_precoverage_iff U).mp hU).2,
      iUnion_range_eq_univ_of_mem_precoverage hU⟩
  exact IsStandardCovering.exists_reindex .syntomic U W.cover.toPreZeroHypercover r
    ⟨hfin, fun i ↦ inferInstanceAs (IsAffine (Spec (W.X i))),
      iUnion_range_eq_univ_of_mem_precoverage W.cover.mem₀, hstandard⟩

private theorem exists_standardSmoothCovering_refinement
    (hU : U.presieve₀ ∈ Scheme.precoverage (coveringMorphismProperty .smooth) T) :
    ∃ (V : PreZeroHypercover.{v} T) (_ : V.Hom U), IsStandardCovering .smooth V.X V.f := by
  let Uc : T.Cover (Scheme.precoverage (@Smooth)) :=
    { __ := U, mem₀ := by simpa [coveringMorphismProperty] using hU }
  obtain ⟨W, r, hfin, hstandard, _⟩ := exists_finite_affine_standardSmooth_refinement Uc
  exact IsStandardCovering.exists_reindex .smooth U W.cover.toPreZeroHypercover r
    ⟨hfin, fun i ↦ inferInstanceAs (IsAffine (Spec (W.X i))),
      iUnion_range_eq_univ_of_mem_precoverage W.cover.mem₀, hstandard⟩

private theorem exists_standardEtaleCovering_refinement
    (hU : U.presieve₀ ∈ Scheme.precoverage (coveringMorphismProperty .etale) T) :
    ∃ (V : PreZeroHypercover.{v} T) (_ : V.Hom U), IsStandardCovering .etale V.X V.f := by
  let Uc : T.Cover (Scheme.precoverage (@Etale)) :=
    { __ := U, mem₀ := by simpa [coveringMorphismProperty] using hU }
  have : Scheme.JointlySurjective (Scheme.precoverage (@Etale.{u})) :=
    Scheme.instJointlySurjectivePrecoverage
  have : MorphismProperty.RespectsLeft @Etale @IsOpenImmersion :=
    ⟨fun i _ f _ ↦ Etale.etale_comp (f := i) (g := f)⟩
  have : QuasiCompactCover Uc.toPreZeroHypercover := by
    refine QuasiCompactCover.of_isOpenMap fun i ↦ ?_
    have : Etale (Uc.f i) := Uc.map_prop i
    exact (Uc.f i).isOpenMap
  obtain ⟨W, r, hfin, _⟩ := QuasiCompactCover.exists_hom Uc
  exact ⟨W.cover.toPreZeroHypercover, r, hfin,
    fun i ↦ inferInstanceAs (IsAffine (Spec (W.X i))),
    iUnion_range_eq_univ_of_mem_precoverage W.cover.mem₀, W.cover.map_prop⟩

private theorem exists_standardZariskiCovering_refinement
    (hU : U.presieve₀ ∈ Scheme.precoverage (coveringMorphismProperty .zariski) T) :
    ∃ (V : PreZeroHypercover.{v} T) (_ : V.Hom U), IsStandardCovering .zariski V.X V.f := by
  let O : T.OpenCover.{v} :=
    { __ := U
      mem₀ := by simpa [coveringMorphismProperty, Scheme.zariskiPrecoverage] using hU }
  obtain ⟨W, r, hfin, hbasic⟩ := O.exists_isStandardZariski_refinement
  refine ⟨W.toPreZeroHypercover, r, hfin, fun i ↦ ?_,
    iUnion_range_eq_univ_of_mem_precoverage W.mem₀, hbasic⟩
  obtain ⟨a, e, -⟩ := hbasic i
  exact isAffine_of_isAffineHom e.hom

end

/-- A covering of an affine scheme for one of the five topologies has a refinement by a standard
covering. -/
@[stacks 03XA]
theorem exists_standardCovering_refinement (τ : CoveringTopology)
    {T : Scheme.{u}} [IsAffine T] (U : PreZeroHypercover.{v} T)
    (hU : U.presieve₀ ∈ Scheme.precoverage (coveringMorphismProperty τ) T) :
    ∃ (V : PreZeroHypercover.{v} T) (_ : V.Hom U), IsStandardCovering τ V.X V.f :=
  match τ with
  | .fppf => exists_standardFppfCovering_refinement U hU
  | .syntomic => exists_standardSyntomicCovering_refinement U hU
  | .smooth => exists_standardSmoothCovering_refinement U hU
  | .etale => exists_standardEtaleCovering_refinement U hU
  | .zariski => exists_standardZariskiCovering_refinement U hU

end AlgebraicGeometry
