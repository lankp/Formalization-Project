/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineQuasiCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineCoproductSections

/-!
# Finite subcoverings in a slice site

## Main results

* `CategoryTheory.GrothendieckTopology.hasFiniteSubcovering_over`: the property
  `HasFiniteSubcovering` passes to slice sites.

## References

* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 0D05](https://stacks.math.columbia.edu/tag/0D05)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w u v uC vC

namespace CategoryTheory.GrothendieckTopology

/-- An object of a slice site has the property `HasFiniteSubcovering` if its underlying object does.
See also [SGA, 4 VI 1.5.1]. -/
theorem hasFiniteSubcovering_over {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C) {x : C} (W : Over x)
    (h : J.HasFiniteSubcovering W.left) : (J.over x).HasFiniteSubcovering W := by
  intro S hS
  obtain ⟨n, Z, g, hgS, hcov⟩ := h (Sieve.overEquiv W S) ((J.mem_over_iff S).1 hS)
  refine ⟨n, fun i ↦ Over.mk (g i ≫ W.hom), fun i ↦ Over.homMk (g i), fun i ↦ ?_, ?_⟩
  · exact (Sieve.overEquiv_iff S (g i)).1 (hgS i)
  · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact hcov

end CategoryTheory.GrothendieckTopology
