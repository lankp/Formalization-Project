/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatQuotient/RestrictionAffineQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Stabilizer.FiniteFlatQuotientAffine
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpenRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionEquivalenceRelation

/-!
# The affine quotient of a finite locally free groupoid restricted to an invariant affine open

Let a groupoid scheme over `S` have finite locally free source and target maps which form an
equivalence relation. Its restriction to an invariant affine open of the object scheme has affine
object and arrow schemes, and so an affine quotient.

## Main results

* `AlgebraicGeometry.GroupoidScheme.exists_affineQuotient_of_isInvariantOpen`: the affine
  quotient of the restriction to an invariant affine open.

## References

* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids DCAG.Morphisms

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}}

/-- Let a groupoid scheme over `S` have finite locally free source and target maps and let its
target and source maps form an equivalence relation. Restricting it to an invariant affine open
`V` of its object scheme gives an equivalence relation on `V` with affine arrow scheme and finite
locally free source and target, and it has a quotient (Stacks 03BM): an affine `S`-scheme, of
size at most that of `V`, receiving from `V` a surjective finite locally free morphism whose
kernel pair is the restricted relation. -/
theorem exists_affineQuotient_of_isInvariantOpen (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] [IsEquivalenceRelation G.target G.source]
    (V : G.objects.left.Opens) (hVinv : IsInvariantOpen G V) (hVaff : IsAffineOpen V)
    (g : Over.mk (V.ι ≫ G.objects.hom) ⟶ G.objects) (hg : g.left = V.ι) :
    ∃ (A : Type u) (_ : CommRing A) (q : Spec (.of A) ⟶ S)
      (π : (restrict G g).groupoid.objects ⟶ Over.mk q),
      (Spec (CommRingCat.of A)).size ≤ V.toScheme.size ∧
        IsFiniteLocallyFree π.left ∧ Surjective π.left ∧
        IsPullback (restrict G g).groupoid.target (restrict G g).groupoid.source π π := by
  have : IsAffine V := hVaff
  have : IsAffine (Over.mk (V.ι ≫ G.objects.hom)).left := ‹_›
  have hobj : (restrict G g).groupoid.objects.left = V.toScheme :=
    congrArg Over.left (restrict G g).objects_eq
  have : IsAffine (restrict G g).groupoid.objects.left := by rw [hobj]; infer_instance
  have : IsOpenImmersion g.left := by rw [hg]; infer_instance
  have hinv := forall_mem_range_of_isInvariantOpen G g hVinv (by rw [hg]; exact V.range_ι)
  have : IsAffine (restrict G g).groupoid.arrows.left :=
    restriction_isAffine_arrows G g (restrict G g) hinv
  have := restriction_source_isFiniteLocallyFree G g (restrict G g) hinv
  have := restriction_target_isFiniteLocallyFree G g (restrict G g) hinv
  have := restriction_isEquivalenceRelation G g (restrict G g)
  let H := (restrict G g).groupoid
  exact ⟨invariantRing H, inferInstance, quotientBaseMap H, quotientProjection H,
    (size_quotientOver_le H).trans_eq (by rw [hobj]),
    isFiniteLocallyFree_objectsToInvariantSpectrum H,
    ⟨surjective_objectsToInvariantSpectrum H⟩, isPullback_quotientProjection H⟩

end AlgebraicGeometry.GroupoidScheme

end
