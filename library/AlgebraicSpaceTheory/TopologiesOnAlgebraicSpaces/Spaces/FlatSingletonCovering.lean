/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/MonomorphismFlatCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace

/-!
# Flat coverings by one morphism in the big fppf site

A surjective, flat and locally finitely presented morphism of a big fppf site generates a covering
sieve.

## Main results

* `AlgebraicGeometry.Space.singleton_mem_bigFppf_topology_of_flat`: the statement above.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u})

/-- A surjective, flat and locally finitely presented morphism of a big fppf site generates a
covering sieve. -/
theorem singleton_mem_bigFppf_topology_of_flat
    {X Y : B.Schemes} (g : Y ⟶ X) (hs : Surjective (B.inclusion.map g))
    (hflat : Flat (B.inclusion.map g))
    (hfp : LocallyOfFinitePresentation (B.inclusion.map g)) :
    Sieve.generate (Presieve.singleton g) ∈ B.topology X :=
  sieve_generate_singleton_mem_topology_of_fppfPrecoverage B g
    (B.inclusion.map g).singleton_mem_fppfPrecoverage

end AlgebraicGeometry.Space

end
