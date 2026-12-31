/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/Support/EtaleDiscreteFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite

/-!
# Discrete fibres of étale morphisms

## Main results

* `AlgebraicGeometry.discreteTopology_fiber`: the scheme-theoretic fibres of an étale morphism are
  discrete

## References

* [Stacks Project, Tag 03II](https://stacks.math.columbia.edu/tag/03II)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- The scheme-theoretic fibres of an étale morphism are discrete ([Stacks, Tag 03II]). -/
@[stacks 03II "etale_discrete_fibres"]
theorem discreteTopology_fiber {X S : Scheme.{u}} (f : X ⟶ S)
    [Etale f] (s : S) : DiscreteTopology (f.fiber s) :=
  (f.fiberHomeo s).discreteTopology_iff.mpr
    (@Scheme.Hom.isDiscrete_preimage_singleton _ _ f
      (locallyQuasiFinite_of_etale f).2 s).to_subtype

end AlgebraicGeometry
