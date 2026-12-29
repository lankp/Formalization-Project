/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/IsolatedPointsDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood
public import SchemeTheory.Schemes.BaseChange.Points
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Splitting off finitely many isolated fibre points after an étale base change

Let `f : X ⟶ S` be locally of finite type and let `x₁, …, xₙ` be points of one fibre of `f`,
each isolated in that fibre. After passing to a single elementary étale neighbourhood of the
base point, each `xᵢ` lies in an open subscheme of the base change which is finite over the new
base and meets the distinguished fibre in exactly one point, with unchanged residue field. If
`f` is in addition separated and the `xᵢ` are pairwise distinct, these opens can be shrunk to
pairwise disjoint *open and closed* pieces, and the base change decomposes as their disjoint
union together with one complementary piece whose distinguished fibre avoids the `xᵢ`.

## Implementation notes

The family of points is indexed by `Fin n`, so the empty family is allowed; in Tag 02LL
repetitions are allowed as well. For Tag 02LL an open subscheme is represented by a
`AlgebraicGeometry.Scheme.Opens` and its two structure morphisms are the restrictions of the
pullback projections along its inclusion; the unique point of the distinguished fibre is
specified by a singleton-set equality, and equality of residue fields by invertibility of the
canonical residue-field map.

Tag 02LL is proved by induction on `n`: the tail is handled by the inductive hypothesis, the
head by `DCAG.Flatness.exists_etaleNeighborhood_finiteAt` applied to the base change, and
the tail data is carried along the further neighbourhood by
`DCAG.Flatness.isFiniteNeighborhoodAt_baseChange`.

For Tag 02LN the pieces are indexed by `Option (Fin n)`, with `none` the complementary piece,
and the decomposition is expressed by asking the coproduct descender to be an isomorphism. The
disjointness is obtained by removing from the `i`-th open its intersection with the earlier
ones, which is legitimate because separatedness makes each open *closed* as well: it is finite,
hence proper, over the base. The final clause — no point of the complementary piece over the
distinguished point maps to any `xᵢ` — uses that a point of a fibre product over an elementary
étale neighbourhood is determined by its two projections, which is read off the classification
`AlgebraicGeometry.Scheme.Pullback.carrierEquiv` together with the fact that the relevant
residue-field tensor product has a one-point spectrum.

## References

* [Stacks Project, Tag 02LL](https://stacks.math.columbia.edu/tag/02LL)
* [Stacks Project, Tag 02LN](https://stacks.math.columbia.edu/tag/02LN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.Flatness

/-- A point isolated in its fibre has a preimage in the base change along an elementary étale
neighbourhood which lies over the distinguished point and is again isolated in its fibre. -/
lemma exists_isolated_point_pullback_of_elementary {X S : Scheme.{u}}
    (f : X ⟶ S) (s : S) (U : EtaleNeighborhood S s) (hU : U.IsElementary)
    (x : X) (hx : f x = s) (hxi : IsIsolatedPoint (f.asFiber x)) :
    ∃ y : ↑(pullback f U.toBase),
      pullback.fst f U.toBase y = x ∧ pullback.snd f U.toBase y = U.point ∧
      IsIsolatedPoint ((pullback.snd f U.toBase).asFiber y) := by
  classical
  subst s
  obtain ⟨y, hyx, hyu⟩ := Scheme.Pullback.exists_preimage_pullback x U.point U.map_point.symm
  let q := pullback.snd f U.toBase
  let e := fiberAfterElementaryEtaleIso f (f x) U hU
  let py : q.fiber U.point := hyu ▸ q.asFiber y
  have he : e.hom ≫ f.fiberι (f x) = q.fiberι U.point ≫ pullback.fst f U.toBase := by
    simpa [e, q] using fiberAfterElementaryEtaleIso_fiberι f (f x) U hU
  have hp : e.hom py = f.asFiber x := by
    apply (f.fiberι (f x)).isEmbedding.injective
    calc
      f.fiberι (f x) (e.hom py) = (e.hom ≫ f.fiberι (f x)) py := by simp
      _ = (q.fiberι U.point ≫ pullback.fst f U.toBase) py := by rw [he]
      _ = x := by
        change pullback.fst f U.toBase (q.fiberι U.point py) = x
        have hpyLift : q.fiberι U.point py = y := by
          simpa [py] using fiberι_cast_asFiber q y hyu
        rw [hpyLift, hyx]
      _ = f.fiberι (f x) (f.asFiber x) := by simp
  let H := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  refine ⟨y, hyx, hyu, ?_⟩
  change IsOpen ({f.asFiber x} : Set (f.fiber (f x))) at hxi
  have hpH : H py = f.asFiber x := hp
  have hset : H ⁻¹' ({f.asFiber x} : Set (f.fiber (f x))) = {py} := by
    ext z
    change H z = f.asFiber x ↔ z = py
    exact ⟨fun hz => H.injective (hz.trans hpH.symm), fun hz => hz ▸ hpH⟩
  have hpy : IsOpen ({py} : Set _) := hset ▸ hxi.preimage H.continuous
  exact (isIsolatedPoint_cast_asFiber q y hyu).1 hpy

end DCAG.Flatness

end
