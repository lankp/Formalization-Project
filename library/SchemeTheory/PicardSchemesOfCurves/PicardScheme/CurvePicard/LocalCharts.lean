/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/LocalCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.Representability

/-!
# Local charts of the Picard scheme of a curve

Let $X$ be a smooth projective curve of genus $g$ over a separably closed field $k$ with a rational
point, whose Picard functor is representable. The translates $F_g$ of the normalized subfunctor by
the elements $g$ of $\operatorname{Pic}_{X/k}(k)$ are open subfunctors that cover
$\operatorname{Pic}_{X/k}$, and each of them is represented by the same open $W$ of
$\operatorname{Hilb}^g_{X/k}$. So the Picard scheme is covered by opens that are isomorphic to $W$.
As the Hilbert scheme is smooth of relative dimension $g$ over $k$, so is the Picard scheme.

## Main definitions

* `DCAG.PicardFunctor.curveTranslate`: the subfunctor $F_g$.
* `DCAG.PicardFunctor.translateChartIso`: the isomorphism of $W$ with an open of the Picard scheme.

## Main results

* `DCAG.PicardFunctor.smoothOfRelativeDimension_picardScheme`: the smoothness of the Picard scheme.

## References

* [Stacks Project, Tag 0B9Z](https://stacks.math.columbia.edu/tag/0B9Z)
* [Stacks Project, Tag 0BA0](https://stacks.math.columbia.edu/tag/0BA0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

/-- Smoothness of relative dimension `n` can be tested on open covers of the source. -/
instance AlgebraicGeometry.instIsZariskiLocalAtSourceSmoothOfRelativeDimension (n : ℕ) :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) :=
  HasRingHomProperty.instIsZariskiLocalAtSource
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))

namespace DCAG.PicardFunctor

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

/-- The translate `F_g = {ξ | g + ξ ∈ F}` of the normalized subfunctor `F` of the Picard functor of
a smooth projective curve by an element `g` over `k`. It is an abbreviation, so that the results on
`translateSubfunctor` apply. -/
abbrev curveTranslate (g : (picardFunctor B hX hk f).obj (op (baseObj B hk))) :
    Subfunctor (picardFunctor B hX hk f) :=
  translateSubfunctor B hX hk f σ hσ (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) g

/-- The translation by `g` is an isomorphism `F_g ≅ F`. -/
def curveTranslateIso (g : (picardFunctor B hX hk f).obj (op (baseObj B hk))) :
    (curveTranslate B hX hk f σ hσ g).toFunctor ≅ (curveNormalized B hX hk f σ hσ).toFunctor :=
  Subfunctor.preimageIso (translate B hX hk f g) (curveNormalized B hX hk f σ hσ)

variable (H : BigFppfOver B (Spec (.of k)) hk)
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk (B.inclusion.map f))
    (Over.mk (B.inclusion.map H.hom)) (genus (B.inclusion.map f)))

/-- The open `W` of the Hilbert scheme represents `F_g`. -/
def curveTranslateRepresentableBy (g : (picardFunctor B hX hk f).obj (op (baseObj B hk))) :
    (curveTranslate B hX hk f σ hσ g).toFunctor.RepresentableBy
      (normalizedHilbertOpen B hX hk f σ hσ H hH) :=
  (normalizedRepresentableBy B hX hk f σ hσ H hH).ofIso (curveTranslateIso B hX hk f σ hσ g).symm

variable [(picardFunctor B hX hk f).IsRepresentable]

omit [GeometricallyIrreducible (B.inclusion.map f)] in
/-- The element of the Picard functor given by a morphism `h` to the Picard scheme lies in `F_g` if
and only if the image of `h` lies in the open on which the translate by `g` of the universal element
is normalized. -/
theorem homEquiv_mem_curveTranslate_iff (g : (picardFunctor B hX hk f).obj (op (baseObj B hk)))
    {T : BigFppfOver B (Spec (.of k)) hk} (h : T ⟶ picardSchemeOver B hX hk f) :
    (picardFunctor B hX hk f).representableBy.homEquiv h ∈
        (curveTranslate B hX hk f σ hσ g).obj (op T) ↔
      Set.range ⇑((BigFppfOver.toScheme B (Spec (.of k)) hk).map h) ⊆
        (curveNormalizedLocus B hX hk f σ hσ (picardSchemeOver B hX hk f)
          ((translate B hX hk f g).hom.app (op (picardSchemeOver B hX hk f))
            (universalPoint B hX hk f)) : Set (picardSchemeOver B hX hk f).left.obj) := by
  have := isSeparated_of_isProjectiveVariety B hX hk f
  have := isNoetherian_of_isProjectiveVariety B hX hk f
  refine (iff_of_eq (congrArg (· ∈ (curveTranslate B hX hk f σ hσ g).obj (op T))
    (picardHomEquiv_eq_map B hX hk f h))).trans ?_
  exact (map_mem_translateSubfunctor_iff B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ)
    (topologicalKrullDim_le_one_of_isCurve B hX hk f) g h _).trans Set.range_subset_iff.symm

/-- **The charts of the Picard scheme**: the open on which the translate by `g` of the universal
element is normalized is isomorphic to `W`, since both represent `F_g`. -/
def translateChartIso (g : (picardFunctor B hX hk f).obj (op (baseObj B hk))) :
    normalizedHilbertOpen B hX hk f σ hσ H hH ≅
      BigFppfOver.openSubObj B _ hk (picardSchemeOver B hX hk f)
        (curveNormalizedLocus B hX hk f σ hσ (picardSchemeOver B hX hk f)
          ((translate B hX hk f g).hom.app (op (picardSchemeOver B hX hk f))
            (universalPoint B hX hk f))) :=
  (curveTranslateRepresentableBy B hX hk f σ hσ H hH g).uniqueUpToIso
    (BigFppfOver.openSubfunctorRepresentableBy B _ hk (picardFunctor B hX hk f).representableBy _
      (homEquiv_mem_curveTranslate_iff B hX hk f σ hσ g))

omit [GeometricallyIrreducible (B.inclusion.map f)] [(picardFunctor B hX hk f).IsRepresentable] in
include σ hσ in
/-- The open `W` of `Hilb^g_{X/k}` is smooth of relative dimension `g` over `k`. -/
theorem smoothOfRelativeDimension_normalizedHilbertOpen :
    SmoothOfRelativeDimension (genus (B.inclusion.map f))
      (B.inclusion.map (normalizedHilbertOpen B hX hk f σ hσ H hH).hom) :=
  IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension (genus (B.inclusion.map f)))
    (DCAG.Hilbert.smoothOfRelativeDimension_and_isProper_of_isCurve k
      (B.inclusion.map f) _ _ hH).1 (Scheme.Opens.ι _)

variable [IsSepClosed k]

include σ hσ in
/-- **The Picard scheme of a smooth projective curve of genus `g` over a separably closed field `k`
is smooth of relative dimension `g` over `k`.** -/
theorem smoothOfRelativeDimension_picardScheme :
    SmoothOfRelativeDimension (genus (B.inclusion.map f))
      (B.inclusion.map (picardSchemeOver B hX hk f).hom) := by
  obtain ⟨H, ⟨hH⟩⟩ := exists_hilbertScheme B hX hk f
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun g ↦ curveNormalizedLocus B hX hk f σ hσ
    (picardSchemeOver B hX hk f) ((translate B hX hk f g).hom.app _ (universalPoint B hX hk f)))
    (top_unique fun t _ ↦ TopologicalSpace.Opens.mem_iSup.2
      (exists_translate_mem_curveNormalizedLocus B hX hk f σ hσ _ _ t)) fun g ↦ ?_
  let e := translateChartIso B hX hk f σ hσ H hH g
  have : IsIso (B.inclusion.map e.inv.left) :=
    inferInstanceAs (IsIso ((Over.forget _ ⋙ B.inclusion).mapIso e).inv)
  have he := (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w e.inv))
  have h := IsZariskiLocalAtSource.comp
    (P := @SmoothOfRelativeDimension (genus (B.inclusion.map f)))
    (smoothOfRelativeDimension_normalizedHilbertOpen B hX hk f σ hσ H hH)
    (B.inclusion.map e.inv.left)
  rw [he] at h
  exact h

end DCAG.PicardFunctor

end
