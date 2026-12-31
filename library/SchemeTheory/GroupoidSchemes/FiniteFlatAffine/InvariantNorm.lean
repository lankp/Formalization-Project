/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/InvariantNorm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.Determinant
public import SchemeTheory.GroupoidSchemes.Stabilizer.AffineBasis
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat

/-!
# The norm of a function pulled back along the target of an affine groupoid scheme

Let `G` be a groupoid scheme whose object scheme is affine and whose source map is finite locally
free. The arrow scheme is affine, the arrow ring is a finite projective module over the object ring
through the source map, and the norm along the source map of a function pulled back along the target
map is an invariant function.

## Main results

* `AlgebraicGeometry.GroupoidScheme.finite_projective_appTop_of_isFiniteLocallyFree`: the functions
  on a finite locally free scheme over an affine scheme are a finite projective module.
* `AlgebraicGeometry.GroupoidScheme.det_lmul_targetMap_mem_invariantRing`: the norm is invariant.

## References

* [Stacks Project, Tag 03BH](https://stacks.math.columbia.edu/tag/03BH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids DCAG.Morphisms
open scoped TensorProduct

noncomputable section

universe u

/-- The arrow scheme of a groupoid scheme with affine object scheme and finite locally free source
is affine. -/
theorem AlgebraicGeometry.arrows_isAffine {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsFiniteLocallyFree G.source.left] : IsAffine G.arrows.left :=
  isAffine_of_isAffineHom G.source.left

namespace AlgebraicGeometry.GroupoidScheme

/-- For a finite locally free morphism to an affine scheme, the ring of global functions on the
source is a finite projective module over the ring of global functions on the target. -/
theorem finite_projective_appTop_of_isFiniteLocallyFree {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsFiniteLocallyFree f] :
    letI := f.appTop.hom.toAlgebra
    Module.Finite Γ(Y, ⊤) Γ(X, ⊤) ∧ Module.Projective Γ(Y, ⊤) Γ(X, ⊤) := by
  have : IsAffine X := isAffine_of_isAffineHom f
  obtain ⟨_, _, _⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp inferInstance
  let : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  have : Module.Finite Γ(Y, ⊤) Γ(X, ⊤) := f.finite_appTop
  have : Module.Flat Γ(Y, ⊤) Γ(X, ⊤) := f.flat_appTop
  have : Algebra.FinitePresentation Γ(Y, ⊤) Γ(X, ⊤) := f.finitePresentation_appTop
  have : Module.FinitePresentation Γ(Y, ⊤) Γ(X, ⊤) :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

section Composables

variable {S : Scheme.{u}} (G : GroupoidScheme S) [IsAffine G.objects.left]
  [IsFiniteLocallyFree G.source.left]

/-- The ring of functions on the arrows is a finite projective module over the ring of functions on
the objects, along the source map. -/
theorem finite_projective_sourceMap :
    letI := (sourceMap G).toAlgebra
    Module.Finite Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) ∧
      Module.Projective Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) :=
  finite_projective_appTop_of_isFiniteLocallyFree G.source.left

/-- The ring of functions on the composable pairs is the pushout of the source and the target
map. -/
theorem composables_isPushout :
    letI := (sourceMap G).toAlgebra
    letI := (pullback.snd G.source G.target).left.appTop.hom.toAlgebra
    IsPushout (CommRingCat.ofHom (algebraMap Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤)))
      (CommRingCat.ofHom (targetMap G))
      (CommRingCat.ofHom (pullback.fst G.source G.target).left.appTop.hom)
      (CommRingCat.ofHom (algebraMap Γ(G.arrows.left, ⊤)
        Γ((pullback G.source G.target).left, ⊤))) := by
  have : IsAffine G.arrows.left := arrows_isAffine G
  exact isPushout_appTop_of_isPullback
    ((IsPullback.of_hasPullback G.source G.target).map (Over.forget S))

/-- The ring of functions on the composable pairs, with the composition and the second projection,
is the pushout of two copies of the source map. -/
theorem composition_source_isPushout :
    letI := (sourceMap G).toAlgebra
    letI := (pullback.snd G.source G.target).left.appTop.hom.toAlgebra
    IsPushout (CommRingCat.ofHom (algebraMap Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤)))
      (CommRingCat.ofHom (sourceMap G)) (CommRingCat.ofHom G.comp.left.appTop.hom)
      (CommRingCat.ofHom (algebraMap Γ(G.arrows.left, ⊤)
        Γ((pullback G.source G.target).left, ⊤))) := by
  have : IsAffine G.arrows.left := arrows_isAffine G
  exact isPushout_appTop_of_isPullback
    ((GroupoidScheme.comp_source_isPullback G).map (Over.forget S))

end Composables

/-- **Stacks Project, Tag 03BH.** For a groupoid scheme with affine object scheme and finite
locally free source map, the norm along the source map of a function pulled back along the
target map is an invariant function. -/
@[stacks 03BH]
theorem det_lmul_targetMap_mem_invariantRing {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsFiniteLocallyFree G.source.left] (f : Γ(G.objects.left, ⊤)) :
    letI := (sourceMap G).toAlgebra
    ∃ (hfinite : Module.Finite Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤))
      (hprojective : Module.Projective Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤)),
      letI := hfinite
      letI := hprojective
      ProjectiveDeterminant.det
          (Algebra.lmul Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) (targetMap G f)) ∈
        invariantRing G := by
  let : Algebra Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := (sourceMap G).toAlgebra
  obtain ⟨_, _⟩ := finite_projective_sourceMap G
  refine ⟨inferInstance, inferInstance, ?_⟩
  let := (pullback.snd G.source G.target).left.appTop.hom.toAlgebra
  obtain ⟨_, _⟩ :=
    ProjectiveDeterminant.finite_and_projective_of_isPushout _ _ (composables_isPushout G)
  have h : G.comp.left.appTop.hom (targetMap G f) =
      (pullback.fst G.source G.target).left.appTop.hom (targetMap G f) := RingHom.congr_fun
    (over_appTop_comp_eq G.comp G.target (pullback.fst G.source G.target) G.target G.target_comp) f
  have h₁ := ProjectiveDeterminant.map_det_lmul_of_isPushout _ _ (composables_isPushout G)
    (targetMap G f)
  have h₂ := ProjectiveDeterminant.map_det_lmul_of_isPushout _ _ (composition_source_isPushout G)
    (targetMap G f)
  rw [h] at h₂
  exact h₂.trans h₁.symm

end AlgebraicGeometry.GroupoidScheme

end

end
