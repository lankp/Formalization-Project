/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/Descending/ConstructibleImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.Topology.Constructible
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import Preliminaries.Tags.StacksAttribute

/-!
# Images of the stages of an inverse system in a constructible set

In the descent situation for a directed inverse system of quasi-compact and quasi-separated
schemes with affine transition morphisms, a locally constructible subset of one stage which
contains the image of the limit also contains the image of every sufficiently large stage.
The key step is that an empty fibre product over the limit is already empty over every
sufficiently large stage.

"For all sufficiently large indices" is expressed by the `Filter.atTop` filter. Since a
transition morphism to the fixed stage needs a proof that the index is later than the fixed
index, that proof is quantified inside the eventual assertion; its value is immaterial because
inequalities in a preorder are propositions.

## Implementation notes

The constructible statement is checked on a finite cover of the fixed stage by affine opens. On
an affine open the complement of the given set is constructible, hence the image of a morphism
from a quasi-compact scheme (`PrimeSpectrum.exists_range_eq_of_isConstructible`), and the
emptiness statement applies to that morphism.

## References

* [Stacks Project, Tag 05F3](https://stacks.math.columbia.edu/tag/05F3)
* [Stacks Project, Tag 05F4](https://stacks.math.columbia.edu/tag/05F4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Opposite

universe u

namespace AlgebraicGeometry

/-- A constructible subset of an affine scheme is the set-theoretic image of a morphism from an
affine quasi-compact scheme. -/
lemma exists_affine_scheme_with_range {X : Scheme.{u}} [IsAffine X] {s : Set X}
    (hs : Topology.IsConstructible s) :
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (_ : CompactSpace T) (t : T ⟶ X),
      Set.range t.base = s := by
  let e := X.isoSpec.hom.homeomorph
  have hs' : Topology.IsConstructible (e '' s) :=
    hs.image_of_isOpenEmbedding e.isOpenEmbedding (by rw [e.surjective.range_eq]; exact .univ)
  obtain ⟨S, inst, f, hf⟩ := PrimeSpectrum.exists_range_eq_of_isConstructible hs'
  let : CommRing S := inst
  refine ⟨Spec (.of S), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom f) ≫ X.isoSpec.inv, ?_⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  change X.isoSpec.inv.base '' Set.range (PrimeSpectrum.comap f) = s
  change Set.range (PrimeSpectrum.comap f) = e '' s at hf
  calc
    X.isoSpec.inv.base '' Set.range (PrimeSpectrum.comap f) =
        X.isoSpec.inv.base '' (e '' s) := by congr 1
    _ = s := by ext x; simp [e]

end AlgebraicGeometry

end
