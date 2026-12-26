/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Topologies.FppfCompletedLocalRing

/-!
# Residue fields of schemes in a big fppf site

If a scheme `T` lies in the big fppf site `B` (`B.Contains T`, a bound on its size), then so does
the spectrum of each of its residue fields $\kappa(x)$: it is a quotient of the local ring
$\mathcal{O}_{T,x}$, whose spectrum lies in the site (AxiomMath's
`AlgebraicGeometry.BigFppfSite.contains_spec_stalk_of_contains`).

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_spec_of_cardinalMk_le`: a ring no larger than a ring
  whose spectrum lies in the site has its spectrum in the site.
* `AlgebraicGeometry.BigFppfSite.contains_spec_residueField`: the spectrum of a residue field of a
  scheme in the site lies in the site.
-/

public section

open CategoryTheory Cardinal

universe u

namespace AlgebraicGeometry.BigFppfSite

variable (B : BigFppfSite.{u})

/-- The spectrum of a ring `A` no larger than a ring `R` whose spectrum lies in the site lies in
the site: the size of an affine scheme is $\max(\aleph_0, |R|)$ (AxiomMath's
`AlgebraicGeometry.Scheme.size_Spec`). -/
theorem contains_spec_of_cardinalMk_le {R A : CommRingCat.{u}} (hR : B.Contains (Spec R))
    (h : #A ≤ #R) : B.Contains (Spec A) := by
  change (Spec A).size < B.cutoff
  have hR' : (Spec R).size < B.cutoff := hR
  rw [Scheme.size_Spec] at hR' ⊢
  exact lt_of_le_of_lt (max_le_max le_rfl h) hR'

/-- **The spectrum of a residue field of a scheme in the site lies in the site.**  The residue
field $\kappa(x)$ is a quotient of the local ring $\mathcal{O}_{T,x}$, whose spectrum lies in the
site (AxiomMath's `AlgebraicGeometry.BigFppfSite.contains_spec_stalk_of_contains`). -/
theorem contains_spec_residueField {T : Scheme.{u}} (hT : B.Contains T) (x : T) :
    B.Contains (Spec (T.residueField x)) :=
  contains_spec_of_cardinalMk_le B (B.contains_spec_stalk_of_contains hT x)
    (mk_le_of_surjective (IsLocalRing.residue_surjective (R := T.presheaf.stalk x)))

end AlgebraicGeometry.BigFppfSite
