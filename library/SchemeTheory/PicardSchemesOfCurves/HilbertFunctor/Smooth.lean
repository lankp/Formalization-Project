/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertSchemeSmoothness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; texts, proofs; the
step of the induction is a theorem of its own.
-/
module

public import SchemeTheory.Descent.SmoothDescent
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.SmoothRelativeDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AlgClosedField
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.DegreeZero
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.PointAddition

/-!
# The Hilbert schemes of points on a smooth relative curve are smooth

Let $X \to S$ be separated and smooth of relative dimension one, and let $H_d$ represent
$\mathrm{Hilb}^d_{X/S}$ for every $d$. Then $H_d$ is smooth of relative dimension $d$ over $S$.

## Main results

* `DCAG.Hilbert.IsPointAddition.smoothOfRelativeDimension`: the step from $H_d$ to $H_{d+1}$.
* `DCAG.Hilbert.smoothOfRelativeDimension_of_represents`: the theorem.

## Implementation notes

[Stacks, Tag 0B9H] does not assume that $X$ is separated over $S$, and is false as stated. Let
$A = \prod_{n \in \mathbb{N}} k$ for a field $k$, $S = \mathrm{Spec}\, A$, $I = \bigoplus_n k$ and
$S' = S \setminus V(I)$, and let $X$ be two copies of $\mathbb{A}^1_S$ glued along
$\mathbb{A}^1_{S'}$. For $d \geq 1$ the inverse image of $S'$ in the base of a Hilbert family of
degree $d$ is closed. The Hilbert functor is therefore the disjoint union of those over $S'$ and
over $V(I)$, and is represented by $\mathbb{A}^d_{S'} \sqcup \coprod_{a+b=d} \mathbb{A}^d_{V(I)}$.
This scheme is not smooth over $S$, since $V(I)$ is not open in $S$.

## References

* [Stacks Project, Tag 02JS](https://stacks.math.columbia.edu/tag/02JS)
* [Stacks Project, Tag 05B5](https://stacks.math.columbia.edu/tag/05B5)
* [Stacks Project, Tag 0B9H](https://stacks.math.columbia.edu/tag/0B9H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Hilbert

variable {S : Scheme.{u}} {X : Over S} [SmoothOfRelativeDimension 1 X.hom]

/-- If `H` is smooth of relative dimension `d` over `S`, then `H ×_S X` is smooth of relative
dimension `d + 1`. -/
private theorem smoothOfRelativeDimension_prod_hom {d : ℕ} (H : Over S)
    [SmoothOfRelativeDimension d H.hom] : SmoothOfRelativeDimension (d + 1) (H ⨯ X).hom := by
  have : SmoothOfRelativeDimension 1 (pullback.fst H.hom X.hom) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback H.hom X.hom).flip inferInstance
  have : SmoothOfRelativeDimension (0 + (1 + d))
      ((Over.prodLeftIsoPullback H X).hom ≫ pullback.fst H.hom X.hom ≫ H.hom) := inferInstance
  rwa [Over.prodLeftIsoPullback_hom_fst_assoc, Over.w, zero_add, Nat.add_comm] at this

/-- If `H` is smooth of relative dimension `d` over `S` and point addition `f : H ×_S X ⟶ H'`
exists, then `H'` is smooth of relative dimension `d + 1`. -/
theorem IsPointAddition.smoothOfRelativeDimension {d : ℕ} {H H' : Over S}
    [SmoothOfRelativeDimension d H.hom] {hH : RepresentsHilbertFunctorOfRank X H d}
    {hH' : RepresentsHilbertFunctorOfRank X H' (d + 1)} {f : H ⨯ X ⟶ H'}
    (hf : IsPointAddition hH hH' f) : SmoothOfRelativeDimension (d + 1) H'.hom := by
  have := hf.isFiniteLocallyFreeOfRank_left
  obtain ⟨_, _, _⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f.left).mp
      (DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f.left (d + 1))
  have := DCAG.Morphisms.surjective_of_isFiniteLocallyFreeOfRank f.left (d + 1) d.succ_ne_zero
  have : SmoothOfRelativeDimension (d + 1) (f.left ≫ H'.hom) :=
    (Over.w f).symm ▸ smoothOfRelativeDimension_prod_hom H
  have : Smooth (f.left ≫ H'.hom) := SmoothOfRelativeDimension.smooth (d + 1) _
  have : Smooth H'.hom := DCAG.Smooth.smooth_of_comp_of_fppf f.left H'.hom
  refine DCAG.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq H'.hom (d + 1) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := f.left.surjective y
  have h := topologicalKrullDimAt_fiber_comp_eq_add_of_isFlatAt f.left H'.hom x
    (Flat.stalkMap f.left x)
  rw [fiberDimensionAt_eq_of_smoothOfRelativeDimension (f.left ≫ H'.hom) (d + 1) x,
    DCAG.Smooth.fiberDimensionAt_eq_zero_of_isFinite f.left x, zero_add] at h
  exact h.symm

/-- **The Hilbert schemes of points on a smooth relative curve are smooth** [Stacks, Tag 0B9H]: if
`X` is separated and smooth of relative dimension one over `S` and `H d` represents `Hilb^d_{X/S}`
for every `d`, then `H d` is smooth of relative dimension `d` over `S`. -/
@[stacks 0B9H "for `X` separated over `S`"]
theorem smoothOfRelativeDimension_of_represents [IsSeparated X.hom] (H : ℕ → Over S)
    (hH : ∀ d : ℕ, RepresentsHilbertFunctorOfRank X (H d) d) (d : ℕ) :
    SmoothOfRelativeDimension d (H d).hom := by
  induction d with
  | zero =>
    have := isIso_hom_of_representsHilbertFunctorOfRank_zero (hH 0)
    infer_instance
  | succ d _ => exact (isPointAddition_addPoint (hH d) (hH (d + 1))).smoothOfRelativeDimension

end DCAG.Hilbert

end
