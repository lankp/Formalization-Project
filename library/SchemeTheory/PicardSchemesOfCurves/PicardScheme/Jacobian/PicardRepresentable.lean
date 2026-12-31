/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/PicardRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.HilbertChartFull
import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ProperCurve
import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Smooth
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CurveBridges
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FieldTranslates
import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Representability.TranslatedCharts

/-!
# The rigidified Picard functor of a curve is a smooth group scheme

Let $X$ be a smooth proper curve of genus $g$ over a separably closed field $k$ with a rational
point $\sigma$. The rigidified Picard functor $\operatorname{Pic}_{X/k,\sigma}$ is a Zariski sheaf
of groups. Its subfunctor of the classes with invertible direct image is open and represented by an
open of the Hilbert scheme of degree $g$, and its translates by rational points cover
$\operatorname{Pic}_{X/k,\sigma}$. By the criterion for group functors
$\operatorname{Pic}_{X/k,\sigma}$ is a group scheme.

## Main results

* `DCAG.RigidifiedPicard.exists_smooth_grp_iso_functor`: the group scheme, smooth of relative
  dimension $g$.

## References

* [Stacks Project, Tag 0B9Z](https://stacks.math.columbia.edu/tag/0B9Z)
* [Stacks Project, Tag 0B9Q](https://stacks.math.columbia.edu/tag/0B9Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

/-- The rigidified Picard functor of a smooth proper geometrically irreducible curve of genus $g$
over a separably closed field $k$ with a rational point is represented by a group scheme that is
smooth of relative dimension $g$ over $k$. -/
theorem exists_smooth_grp_iso_functor {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f] [GeometricallyIrreducible f]
    [SmoothOfRelativeDimension 1 f] (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) :
    ∃ A : Grp (Over (Spec (.of k))), Nonempty (yonedaGrp.obj A ≅ functor f σ hσ) ∧
      SmoothOfRelativeDimension (genus f) A.X.hom := by
  have := isCurve_of_smoothOfRelativeDimension_one f
  have hR (d : ℕ) := DCAG.Hilbert.nonempty_representsHilbertFunctorOfRank_of_isCurve k f d
  let H (d : ℕ) : Over (Spec (.of k)) := (hR d).some.1
  have hH (d : ℕ) : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) (H d) d :=
    (hR d).some.2
  obtain ⟨W, R, -⟩ := exists_representableBy_cohomologySubfunctor f σ hσ 0 (hH (genus f))
  have hopen := (isOpenSubfunctor_cohomologySubfunctor f σ hσ 0).isOpenImmersion_presheaf_ι
  have hfield := exists_translate_mem_cohomologySubfunctor f σ hσ
  obtain ⟨A, ⟨e⟩⟩ := exists_grp_iso_of_representable_openSubfunctor k (functor f σ hσ)
    (isSheaf_functor f σ hσ (isIso_bcProj_c f σ hσ)) _ R.isRepresentable hopen hfield
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension (genus f)) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsSeparated (Over.mk f).hom := inferInstanceAs (IsSeparated f)
  have hW : SmoothOfRelativeDimension (genus f) (DCAG.Hilbert.Over.restrict (H (genus f)) W).hom :=
    IsZariskiLocalAtSource.comp (DCAG.Hilbert.smoothOfRelativeDimension_of_represents H hH _) W.ι
  exact ⟨A, ⟨e⟩, of_chart_of_isZariskiLocalAtSource A e _ _ _ (Functor.representableByEquiv R)
    hopen hfield hW⟩

end DCAG.RigidifiedPicard

end
