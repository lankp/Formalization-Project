/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FppfCompletedLocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian

/-!
# The completed local ring of a scheme in a big fppf site

The objects of a big fppf site are the schemes below a cardinal cutoff `κ` which is a strong
prelimit, so the cutoff is closed under the cardinal operations that scheme constructions
perform. This file records the two instances the deformation theory of
[Stacks, Tag 07YM] needs: the spectrum of the local ring of a Noetherian scheme in the site is
in the site, and so is the spectrum of its completion.

Both are size bounds and nothing more. The local ring is handled by
`AlgebraicGeometry.Scheme.size_lt_of_mono_quasiCompact`, the canonical morphism out of
`Spec 𝒪_{X,x}` being a quasi-compact monomorphism when `X` is Noetherian; the completion is a
quotient of a subset of `ℕ → 𝒪_{X,x}`, whose cardinality is below `2 ^ max ℵ₀ #𝒪_{X,x}` and
therefore below the cutoff.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_spec_stalk_of_contains` — the spectrum of a local ring
  of any scheme in the site is in the site.

## Implementation notes

`AlgebraicGeometry.Scheme.completedLocalRing` is by definition the adic completion of the
stalk at its maximal ideal, so the bound is a statement about `AdicCompletion` and is proved
for an arbitrary ideal. Nothing about the ideal or about Noetherianity enters the cardinal
bound: the completion is the image of the Cauchy sequences, which form a subtype of `ℕ → R`.

## References

* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 07YM](https://stacks.math.columbia.edu/tag/07YM)
-/

@[expose] public noncomputable section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry

/-- An adic completion has at most as many elements as the ring's sequences. -/
public theorem cardinal_mk_adicCompletion_le {R : Type u} [CommRing R] (I : Ideal R) :
    Cardinal.mk (AdicCompletion I R) ≤ Cardinal.mk R ^ Cardinal.aleph0 := by
  calc
    Cardinal.mk (AdicCompletion I R) ≤ Cardinal.mk (AdicCompletion.AdicCauchySequence I R) :=
      Cardinal.mk_le_of_surjective (AdicCompletion.mk_surjective I R)
    _ ≤ Cardinal.mk (ℕ → R) := Cardinal.mk_le_of_injective Subtype.val_injective
    _ = Cardinal.mk R ^ Cardinal.aleph0 := by simp

namespace BigFppfSite

variable (B : BigFppfSite.{u})

/-- The spectrum of a ring is in the site iff `max ℵ₀ #R` is below the cutoff. -/
private theorem contains_spec_iff {R : Type u} [CommRing R] :
    B.Contains (Spec (.of R)) ↔ max Cardinal.aleph0 (Cardinal.mk R) < B.cutoff := by
  change (Spec (.of R)).size < B.cutoff ↔ _
  rw [Scheme.size_Spec]

/-- **The spectrum of a local ring of a scheme in the site is in the site**, with no Noetherian
hypothesis. The stalk of `X` at a point has cardinality at most the size of `X`, which is below
the cutoff because `X` belongs to the site, and the size of an affine scheme is the cardinality
of its ring together with `ℵ₀`. -/
public theorem contains_spec_stalk_of_contains {X : Scheme.{u}} (hX : B.Contains X) (x : X) :
    B.Contains (Spec (.of (X.presheaf.stalk x))) := by
  rw [contains_spec_iff]
  exact max_lt B.aleph0_lt_cutoff (lt_of_le_of_lt (Scheme.mk_stalk_le_size X x) hX)

end BigFppfSite

end AlgebraicGeometry

end
