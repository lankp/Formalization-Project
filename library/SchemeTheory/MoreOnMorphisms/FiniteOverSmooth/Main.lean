/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/Main.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.AffineFactorization
public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic

/-!
# The local structure of a morphism of finite type

Let `f : X ⟶ S` be locally of finite type, let `x` be a point of `X` with image `s = f x`, and
suppose the fibre `X_s` has local dimension `n` at `x`. Then `f` becomes, after passing to an
elementary étale neighbourhood `(X', x')` of `(X, x)`, a finite morphism onto a scheme smooth of
relative dimension `n` over `S`, in which the fibre of `x'` is a single point and the residue field
of its image is a purely transcendental extension of `κ(s)`.

## Main results

* `AlgebraicGeometry.exists_finite_over_smooth_of_locallyOfFiniteType`: near a point at which the
  fibre has dimension `n`, a morphism locally of finite type is, after an elementary étale
  neighbourhood, finite over a smooth one of relative dimension `n` ([Stacks, Tag 052E]).

## References

* [Stacks Project, Lemma 37.47.1 (Tag 052E)](https://stacks.math.columbia.edu/tag/052E)
* [Stacks Project, Lemma 37.41.1 (Tag 02LK)](https://stacks.math.columbia.edu/tag/02LK)
* [Stacks Project, Lemma 29.22.11 (Tag 02FV)](https://stacks.math.columbia.edu/tag/02FV)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

universe u

/-- Let `f : X ⟶ S` be locally of finite type, let `x ∈ X` and set `s = f x`. If the fibre `X_s` has
local dimension `n` at `x`, then there is a commutative square `g ≫ f = π ≫ h` in which `h : Y ⟶ S`
is smooth of relative dimension `n`, `g : (X', x') ⟶ (X, x)` is an elementary étale neighbourhood,
`π : X' ⟶ Y` is finite, and the fibre of `π` over `y = π x'` is the single point `x'`; moreover
`κ(y)` is a purely transcendental extension of `κ(s)`, and if `f` is locally of finite presentation
then `π` is of finite presentation. -/
@[stacks 052E]
theorem exists_finite_over_smooth_of_locallyOfFiniteType
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) (n : ℕ)
    (hdim : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n) :
    ∃ (Y : Scheme.{u}) (h : Y ⟶ S) (N : EtaleNeighborhood X x) (π : N.scheme ⟶ Y),
      SmoothOfRelativeDimension n h ∧ N.IsElementary ∧ IsFinite π ∧
      {z : N.scheme | π z = π N.point} = {N.point} ∧
      N.toBase ≫ f = π ≫ h ∧
      (∃ hy : h (π N.point) = f x,
        letI : Algebra (S.residueField (f x)) (Y.residueField (π N.point)) :=
          (((S.residueFieldCongr hy).inv ≫ h.residueFieldMap (π N.point)).hom).toAlgebra
        PurelyTranscendental (S.residueField (f x)) (Y.residueField (π N.point))) ∧
      (LocallyOfFinitePresentation f → FinitePresentation π) := by
  obtain ⟨X₀, Y₀, ι, π₀, hY, x₀, _, hιx, _, _, hisol, hsq, hy₀, hpt₀⟩ :=
    exists_quasiFinite_over_affineSpace f x n hdim
  obtain ⟨⟨W, hW, V, hVfin, ⟨v, hv, hvuniq⟩, hvrest⟩⟩ :=
    DCAG.Flatness.exists_etaleNeighborhood_finiteAt π₀ x₀ hisol
  obtain ⟨hvx, hvres⟩ := hvrest v hv
  let π := V.ι ≫ pullback.snd π₀ W.toBase
  let g := V.ι ≫ pullback.fst π₀ W.toBase
  have hsq' : (g ≫ ι) ≫ f = π ≫ W.toBase ≫ hY := by
    simp only [g, π, Category.assoc, hsq, pullback.condition_assoc]
  have hsmooth' : SmoothOfRelativeDimension n (W.toBase ≫ hY) :=
    SmoothOfRelativeDimension.etale_comp n W.toBase hY
  have hWv : W.toBase (π v) = π₀ x₀ := hv ▸ W.map_point
  have hπv : (W.toBase ≫ hY) (π v) = f x := by rwa [Scheme.Hom.comp_apply, hWv]
  have : IsIso (W.toBase.residueFieldMap (π v)) :=
    (W.toBase.isIso_residueFieldMap_congr hv).2 (W.isElementary_iff.1 hW)
  refine ⟨W.scheme, W.toBase ≫ hY,
    { scheme := V.toScheme, point := v, toBase := g ≫ ι,
      map_point := (congrArg ι hvx).trans hιx }, π, hsmooth', ?_, hVfin, ?_, hsq', ⟨hπv, ?_⟩,
    fun hfp ↦ ?_⟩
  · exact (EtaleNeighborhood.isElementary_iff _).2
      (isIso_residueFieldMap_comp g ι v hvres inferInstance)
  · exact Set.ext fun z ↦ ⟨fun hz ↦ hvuniq z (hz.trans hv), fun hz ↦ congrArg π hz⟩
  · exact purelyTranscendental_residueField_of_square hY (W.toBase ≫ hY) W.toBase (𝟙 S)
      (Category.comp_id _).symm (π v) (π₀ x₀) (f x) (f x) hWv rfl hy₀ hπv hpt₀
  · have : LocallyOfFinitePresentation (π ≫ W.toBase ≫ hY) := by
      rw [← hsq']
      infer_instance
    have : IsFinite π := hVfin
    have : Smooth (W.toBase ≫ hY) := SmoothOfRelativeDimension.smooth n _
    exact ⟨locallyOfFinitePresentation_of_comp π (W.toBase ≫ hY), inferInstance, inferInstance⟩

end AlgebraicGeometry
