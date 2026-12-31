/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/HilbertChartFull.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CohomologyClassDivisor

/-!
# The chart of the rigidified Picard functor of a curve

Let $X$ be a proper smooth geometrically irreducible curve of genus $g$ over a field $k$ with a
rational point $\sigma$, and let $H$ represent the Hilbert functor of degree $g$. The open
subfunctor of $\operatorname{Pic}_{X/k,\sigma}$ of the classes with invertible direct image is
represented by an open subscheme $W$ of $H$: such a class is the class of a unique divisor.

## Main results

* `DCAG.RigidifiedPicard.exists_representableBy_cohomologySubfunctor`: the open $W$ and the
  bijection.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RigidifiedPicard

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f]
  [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (θ : DCAG.Picard.ofScheme X)
  {H : Over (Spec (.of k))}
  (hH : DCAG.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) H (genus f))

omit [Smooth f] in
/-- Two morphisms to the Hilbert scheme with the same normalized Abel class are equal if the direct
image of the Abel class is invertible in degree zero. -/
private theorem eq_of_chartClass_eq {T : Over (Spec (.of k))} {m m' : T ⟶ H}
    (hm : HasInvertibleDirectImage f T (abelClass f (hH.family m)))
    (h : chartClass f σ hσ θ hH m = chartClass f σ hσ θ hH m') : m = m' := by
  obtain ⟨n, hn⟩ := abelNormalized_add_eq f σ hσ θ (hH.family m)
  obtain ⟨n', hn'⟩ := abelNormalized_add_eq f σ hσ θ (hH.family m')
  refine hH.family.injective (eq_of_abelClass_eq f T _ _ hm ⟨n - n', ?_⟩)
  rw [DCAG.Picard.schemePullbackClass_sub, ← add_sub_assoc, eq_sub_iff_add_eq, ← hn, ← hn']
  exact congrArg (· + _) h.symm

omit [Smooth f] in
/-- A rigidified class $c$ for which the direct image of $c + \operatorname{pr}_X^*\theta$ is
invertible in degree zero is the normalized Abel class of a morphism to the Hilbert scheme. -/
private theorem exists_chartClass_eq {T : Over (Spec (.of k))} (c : DCAG.Picard.ofScheme (bc f T))
    (hσc : DCAG.Picard.schemePullbackClass (bcSection f σ hσ T) c = 0)
    (hc : IsCohomologyClass f θ T c) : ∃ m : T ⟶ H, chartClass f σ hσ θ hH m = c := by
  obtain ⟨Z, n, hZ⟩ := exists_hilbertFamily_abelClass_eq f T _ hc
  refine ⟨hH.family.symm Z, ?_⟩
  rw [chartClass, Equiv.apply_symm_apply, abelNormalized, hZ, add_sub_right_comm,
    add_sub_cancel_right, normalize_add_bcProj, normalize_eq_self f σ hσ T c hσc]

/-- Let $H$ represent the Hilbert functor of degree $g$ of a proper smooth geometrically irreducible
curve $X$ of genus $g$ over a field $k$ with a rational point $\sigma$. The subfunctor of
$\operatorname{Pic}_{X/k,\sigma}$ of the classes $c$ for which $Rf_{T,*}$ of
$c + \operatorname{pr}_X^*\theta$ is an invertible module placed in degree zero is represented by
an open subscheme $W$ of $H$: a morphism to $W$ corresponds to the normalized Abel class of its
Hilbert family. For $\theta = 0$ this is [Stacks, Tag 0B9X]. -/
theorem exists_representableBy_cohomologySubfunctor :
    ∃ (W : H.left.Opens) (R : (cohomologySubfunctor f σ hσ θ).toFunctor.RepresentableBy
      (DCAG.Hilbert.Over.restrict H W)), ∀ {T : Over (Spec (.of k))}
        (a : T ⟶ DCAG.Hilbert.Over.restrict H W),
        classOfElt f σ hσ (R.homEquiv a).1 =
          chartClass f σ hσ θ hH (a ≫ DCAG.Hilbert.Over.restrictι H W) := by
  obtain ⟨W, hW⟩ := exists_chartOpen f hH
  let elt {T : Over (Spec (.of k))} (m : T ⟶ H) : (functor f σ hσ ⋙ forget GrpCat).obj (op T) :=
    mkElt f σ hσ (chartClass f σ hσ θ hH m) (schemePullbackClass_bcSection_chartClass f σ hσ θ hH m)
  have helt {T : Over (Spec (.of k))} (m : T ⟶ H) :
      classOfElt f σ hσ (elt m) = chartClass f σ hσ θ hH m := classOfElt_mkElt f σ hσ _ _
  have hmem {T : Over (Spec (.of k))} (m : T ⟶ H) :
      elt m ∈ (cohomologySubfunctor f σ hσ θ).obj (op T) ↔
        ∃ a, a ≫ DCAG.Hilbert.Over.restrictι H W = m := by
    rw [mem_cohomologySubfunctor_iff, helt, isCohomologyClass_chartClass_iff, hW,
      DCAG.Hilbert.Over.exists_comp_restrictι_eq_iff]
  let φ {T : Over (Spec (.of k))} (a : T ⟶ DCAG.Hilbert.Over.restrict H W) :
      (cohomologySubfunctor f σ hσ θ).toFunctor.obj (op T) := ⟨elt (a ≫ _), (hmem _).2 ⟨a, rfl⟩⟩
  have hφ {T : Over (Spec (.of k))} : Function.Bijective (φ (T := T)) := by
    refine ⟨fun a a' h ↦ ?_, fun x ↦ ?_⟩
    · refine (cancel_mono (DCAG.Hilbert.Over.restrictι H W)).1
        (eq_of_chartClass_eq f σ hσ θ hH ((hW T _).2 ?_) ?_)
      · exact (DCAG.Hilbert.Over.exists_comp_restrictι_eq_iff W _).1 ⟨a, rfl⟩
      · rw [← helt, ← helt]
        exact congrArg (fun x ↦ classOfElt f σ hσ x.1) h
    · obtain ⟨m, hm⟩ := exists_chartClass_eq f σ hσ θ hH _
        (schemePullbackClass_bcSection_classOfElt f σ hσ x.1) x.2
      have hx : elt m = x.1 := ext_functor f σ hσ ((helt m).trans hm)
      obtain ⟨a, rfl⟩ := (hmem m).1 (hx ▸ x.2)
      exact ⟨a, Subtype.ext hx⟩
  refine ⟨W, { homEquiv := Equiv.ofBijective φ hφ, homEquiv_comp := fun b a ↦ Subtype.ext ?_ },
    fun a ↦ helt _⟩
  refine ext_functor f σ hσ ((helt _).trans ?_)
  rw [Category.assoc, chartClass_comp, ← helt]
  exact (functor_map_val f σ hσ b _).symm

end DCAG.RigidifiedPicard

end
