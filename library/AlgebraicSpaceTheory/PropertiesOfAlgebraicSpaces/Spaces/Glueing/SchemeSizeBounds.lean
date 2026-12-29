/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Glueing/SchemeSizeBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
public import Mathlib.AlgebraicGeometry.Gluing
public import Preliminaries.SetTheory.Monomorphism
public import Preliminaries.SetTheory.OpenCover

/-!
# Cardinality bounds for schemes, monomorphisms and glueings

Three size estimates used to keep a construction inside a big fppf site. The point set of a
scheme is bounded by the power set of its affine opens, hence by `2 ^ size`. The source of an
arbitrary monomorphism of schemes — with no finiteness hypothesis on the morphism — is
bounded by `2 ^ 2 ^ size` of the target. The scheme glued from a glueing datum is bounded by
the number of charts and their sizes.

## Main results

* `AlgebraicGeometry.mk_scheme_le_two_power_size`: `#X ≤ 2 ^ X.size`.
* `AlgebraicGeometry.Space.mk_points_lt_cutoff`: an object of the big fppf site over `S` has
  fewer points than the cutoff of the site.

## Implementation notes

Unlike `AlgebraicGeometry.Scheme.size_le_of_mono_quasiCompact` and
`AlgebraicGeometry.Scheme.size_le_of_mono_locallyOfFinitePresentation`, which give the sharp
bound `X.size ≤ Y.size` under a finiteness hypothesis on the morphism, the estimate here
needs no hypothesis beyond monomorphy. It covers `X` by the affine opens contained in the
preimage of an affine open of `Y`; each such open is affine with an affine quasi-compact
monomorphism to an affine open of `Y`, so the sharp bound applies chartwise, and the index
set of the cover is bounded by the double power set. The double power is what makes this
usable inside a big fppf site, whose cutoff is a strong limit cardinal.
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The point set of a scheme injects into the power set of its affine opens, because the
affine opens are a basis and distinct points are separated by a basic open. -/
theorem mk_scheme_le_two_power_size (X : Scheme.{u}) : #X ≤ 2 ^ X.size := by
  let f : X → Set X.affineOpens := fun x => {U | x ∈ U.1}
  have hf : Function.Injective f := by
    intro x y h
    refine Inseparable.eq (X.isBasis_affineOpens.inseparable_iff.2 ?_)
    rintro _ ⟨U, hU, rfl⟩
    exact Set.ext_iff.mp h ⟨U, hU⟩
  exact ((mk_le_of_injective hf).trans_eq mk_set).trans
    (power_le_power_left two_ne_zero X.mk_affineOpens_le_size)

namespace Space

/-- An object of the big fppf site over `S` has fewer points than the cutoff of the site:
the cutoff is a strong limit cardinal and the object's size is below it. -/
theorem mk_points_lt_cutoff (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (T : BigFppfOver B S hS) :
    #((BigFppfOver.toScheme B S hS).obj T) < B.cutoff :=
  (mk_scheme_le_two_power_size ((BigFppfOver.toScheme B S hS).obj T)).trans_lt
    (B.cutoff_isStrongPrelimit T.left.property)

end Space

end AlgebraicGeometry

end
