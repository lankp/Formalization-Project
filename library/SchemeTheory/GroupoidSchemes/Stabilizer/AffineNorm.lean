/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/AffineNorm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Det
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Invertible
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.RankStrata
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.InvariantNorm
public import SchemeTheory.GroupoidSchemes.Stabilizer.AffineBasis
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat

/-!
# The determinant trick for an affine groupoid scheme

Let `G` be a groupoid scheme whose object scheme is affine and whose source map is finite
locally free. Then the arrow ring is a finite projective module over the object ring along
the source map, and the norm — the determinant of multiplication — of a function pulled
back along the target map is an invariant function.

## Main results

* `AlgebraicGeometry.norm_targetMap_mem_invariantRing`: the arrow ring is finite projective
  over the object ring along the source map, and the norm, along the source map, of the
  pullback along the target map of any global function lies in
  `AlgebraicGeometry.invariantRing`.

## References

* [Stacks Project, Tag 03BH](https://stacks.math.columbia.edu/tag/03BH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry

open DCAG.Groupoids DCAG.Morphisms

/-- The arrow scheme of a groupoid scheme with affine objects and finite locally free source
is affine. -/
lemma arrows_isAffine {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsFiniteLocallyFree G.source.left] :
    IsAffine G.arrows.left := by
  let : IsAffineHom G.source.left := inferInstance
  exact isAffine_of_isAffineHom G.source.left

/-- Alias of `AlgebraicGeometry.GroupoidScheme.finite_projective_appTop_of_isFiniteLocallyFree`. -/
private alias finite_projective_of_finiteLocallyFree :=
  GroupoidScheme.finite_projective_appTop_of_isFiniteLocallyFree

/-- Alias of `AlgebraicGeometry.GroupoidScheme.composables_isPushout`. -/
private alias composable_isPushout :=
  GroupoidScheme.composables_isPushout

/-- Alias of `AlgebraicGeometry.GroupoidScheme.composition_source_isPushout`. -/
private alias composition_source_isPushout :=
  GroupoidScheme.composition_source_isPushout

/-- Alias of `AlgebraicGeometry.GroupoidScheme.finite_projective_of_isPushout`. -/
private alias finite_projective_of_ring_pushout :=
  GroupoidScheme.finite_projective_of_isPushout

/-- Alias of `AlgebraicGeometry.GroupoidScheme.map_det_lmul_of_isPushout`. -/
private alias norm_baseChange_of_ring_pushout :=
  GroupoidScheme.map_det_lmul_of_isPushout

/-- For a groupoid scheme with affine object scheme and finite locally free source map, the
arrow ring is a finite projective module over the object ring along the source map, and the
norm along the source map of a function pulled back along the target map is an invariant
function. -/
@[stacks 03BH]
theorem norm_targetMap_mem_invariantRing {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsFiniteLocallyFree G.source.left]
    (f : Γ(G.objects.left, ⊤)) :
    letI := (sourceMap G).toAlgebra
    ∃ (hfinite : Module.Finite Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤))
      (hprojective : Module.Projective Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤)),
      letI := hfinite
      letI := hprojective
      ProjectiveDeterminant.det
        (Algebra.lmul Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) (targetMap G f)) ∈
          invariantRing G := by
  let : Algebra Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := (sourceMap G).toAlgebra
  obtain ⟨hfinite, hprojective⟩ := finite_projective_of_finiteLocallyFree G.source.left
  refine ⟨hfinite, hprojective, ?_⟩
  let : Module.Finite Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := hfinite
  let : Module.Projective Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := hprojective
  let p0 : Γ(G.arrows.left, ⊤) →+* Γ((pullback G.source G.target).left, ⊤) :=
    (Scheme.Γ.map (pullback.fst G.source G.target).left.op).hom
  let p1 : Γ(G.arrows.left, ⊤) →+* Γ((pullback G.source G.target).left, ⊤) :=
    (Scheme.Γ.map (pullback.snd G.source G.target).left.op).hom
  let c : Γ(G.arrows.left, ⊤) →+* Γ((pullback G.source G.target).left, ⊤) :=
    (Scheme.Γ.map G.comp.left.op).hom
  obtain ⟨hfiniteD, hprojectiveD⟩ := finite_projective_of_ring_pushout
    (sourceMap G) (targetMap G) p0 p1 (composable_isPushout G).flip hfinite hprojective
  have hdef := norm_baseChange_of_ring_pushout
    (sourceMap G) (targetMap G) p0 p1 (composable_isPushout G).flip
    hfinite hprojective hfiniteD hprojectiveD (targetMap G f)
  have hcomp := norm_baseChange_of_ring_pushout
    (sourceMap G) (sourceMap G) c p1 (composition_source_isPushout G).flip
    hfinite hprojective hfiniteD hprojectiveD (targetMap G f)
  change sourceMap G (ProjectiveDeterminant.det
      (Algebra.lmul Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) (targetMap G f))) =
    targetMap G (ProjectiveDeterminant.det
      (Algebra.lmul Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) (targetMap G f)))
  have hmap : c (targetMap G f) = p0 (targetMap G f) :=
    congrArg (fun h : Γ(G.objects.left, ⊤) →+*
      Γ((pullback G.source G.target).left, ⊤) => h f)
      (over_appTop_comp_eq G.comp G.target
        (pullback.fst G.source G.target) G.target G.target_comp)
  rw [hcomp, hdef, hmap]

end AlgebraicGeometry

end
