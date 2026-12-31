/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineRepresentable.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineRepresentableDischarged.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineRepresentableUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files in one; names of
modules, texts, proofs; the propositions of Tag 0B97 and of the case of an affine space are not
definitions.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.AffineSpaceChartScheme
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ClosedImmersion
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.OpenCover

/-!
# The Hilbert functor of an affine scheme is representable

Let $X \to S$ be a morphism of affine schemes and $d$ a natural number. The Hilbert functor
$\mathrm{Hilb}^d_{X/S}$ is representable by a scheme over $S$.

## Main results

* `DCAG.Hilbert.exists_isClosedImmersion_toAffineSpace`: $X$ is a closed subscheme of an affine
  space over $S$.
* `DCAG.Hilbert.exists_representsHilbertFunctorOfRank_affineSpaceOver`: the case of an affine space.
* `DCAG.Hilbert.exists_representsHilbertFunctorOfRank_of_isAffine_of_isAffine`: the general case.

## References

* [Stacks Project, Tag 0B99](https://stacks.math.columbia.edu/tag/0B99)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Hilbert

/-- An affine scheme over an affine scheme `S` has a closed immersion over `S` into an affine space
`𝔸(n; S)`. -/
theorem exists_isClosedImmersion_toAffineSpace {S : Scheme.{u}} [IsAffine S] (X : Over S)
    [IsAffine X.left] :
    ∃ (n : Type u) (i : X ⟶ Over.mk (𝔸(n; S) ↘ S)), IsClosedImmersion i.left := by
  refine ⟨Γ(X.left, ⊤), Over.homMk (AffineSpace.homOfVector X.hom id) (by simp), ?_⟩
  change IsClosedImmersion (AffineSpace.homOfVector X.hom id)
  refine IsClosedImmersion.of_surjective_of_isAffine _ fun b ↦ ⟨AffineSpace.coord _ b, ?_⟩
  exact AffineSpace.homOfVector_appTop_coord _ _ _

/-- **The Hilbert functor of an affine space over an affine scheme is representable.** -/
theorem exists_representsHilbertFunctorOfRank_affineSpaceOver (S : Scheme.{u}) [IsAffine S]
    (n : Type u) (d : ℕ) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank (affineSpaceOver S n) H d) :=
  exists_representsHilbertFunctorOfRank_of_isOpenSubfunctor (affineSpaceOver S n) d
    (chartSubfunctor S n d) isOpenSubfunctor_chartSubfunctor
    chartSubfunctor_representableBy fun k _ g Z ↦ exists_mem_chartSubfunctor_of_specField k g Z

/-- **The Hilbert functor of an affine scheme over an affine scheme is representable**
[Stacks, Tag 0B99]. -/
@[stacks 0B99]
theorem exists_representsHilbertFunctorOfRank_of_isAffine_of_isAffine {S : Scheme.{u}}
    [IsAffine S] (X : Over S) [IsAffine X.left] (d : ℕ) :
    Nonempty (Σ H : Over S, RepresentsHilbertFunctorOfRank X H d) := by
  obtain ⟨n, i, _⟩ := exists_isClosedImmersion_toAffineSpace X
  obtain ⟨⟨_, hY⟩⟩ := exists_representsHilbertFunctorOfRank_affineSpaceOver S n d
  obtain ⟨H, hH, -⟩ := exists_isClosedImmersion_representsHilbertFunctorOfRank i hY
  exact ⟨H, hH⟩

end DCAG.Hilbert

end
