/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/PrincipalSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.Divisors.EffectiveCartier

/-!
# Germs of sections on affine opens

Every element of a local ring of a scheme is the germ of a function on an affine neighborhood.

## Main results

* `DCAG.Divisors.exists_isAffineOpen_germ_eq`

## References

* [Stacks Project, Tag 057C](https://stacks.math.columbia.edu/tag/057C)
* [Stacks Project, Tag 056Y](https://stacks.math.columbia.edu/tag/056Y)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.Divisors

/-- Every element of a local ring of a scheme is the germ of a function on an affine neighborhood of
the point. -/
theorem exists_isAffineOpen_germ_eq {X : Scheme.{u}} (x : X) (h : X.presheaf.stalk x) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hxU : x ∈ U) (a : Γ(X, U)),
      (X.presheaf.germ U x hxU).hom a = h := by
  obtain ⟨W, hxW, s, hs⟩ := X.presheaf.exists_germ_eq h
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.2
  exact ⟨V, hV, hxV, (X.presheaf.map (homOfLE (show V ≤ W from hVW)).op).hom s,
    (X.presheaf.germ_res_apply (homOfLE (show V ≤ W from hVW)) x hxV s).trans hs⟩

end DCAG.Divisors

end
