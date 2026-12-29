/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/SchemeLocalRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.FieldTheory.SeparableClosure
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.GeometricPointFiber

/-!
# The étale local ring of a scheme, and henselization at a point

At a geometric point `s` of a scheme `S`, the *étale local ring* is the stalk at `s` of the
structure sheaf on the small étale site of `S`; it plays the role for the étale topology that
the ordinary local ring `𝒪_{S,x}` plays for the Zariski topology. At an ordinary point `x` of
`S` the *henselization* of `S` at `x` is the spectrum of the henselization of `𝒪_{S,x}`,
formed from the chosen henselization tower of that local ring over a separable closure of its
residue field.

## Main definitions

* `AlgebraicGeometry.etaleLocalRing` is the étale local ring at a geometric point.
* `AlgebraicGeometry.henselizationToBase` is the canonical morphism from the henselization of
  `S` at `x` to `S`.

## Implementation notes

The small étale site carries a size cutoff, so the étale local ring is parameterized by a big
étale site `B` and a proof that `S` is contained in it. It is the ring-valued stalk of the
structure sheaf, i.e. an object of `RingCat`; it is *not* given a `CommRing` instance here,
since commutativity of the stalk is obtained from the identification of the étale local ring
with a strict henselization.

The separable closure used to form the henselization tower is `SeparableClosure` of the
residue field of `𝒪_{S,x}`, so that the tower — and hence the henselization — is a single
chosen object depending only on `S` and `x`. The local-ring and algebra structures of the
tower's henselization are re-exported as instances for `henselizationRing`, so that
`Spec` of it and the canonical map from `𝒪_{S,x}` are available without unfolding the tower.

## References

* [Stacks Project, Tag 03PS](https://stacks.math.columbia.edu/tag/03PS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

/-- The étale local ring of `S` at a geometric point `s`: the stalk at `s` of the structure
sheaf of the small étale site of `S`. -/
@[stacks 03PS "part (1)",
  sga "7 I 0.0.4" "strict henselization",
  sga "4 VIII 4.3" "strictly local ring"]
public abbrev etaleLocalRing (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (s : GeometricPoint S) : RingCat.{u} :=
  etaleStalk B S hS s (SmallEtale.structureSheaf B S hS).obj

end AlgebraicGeometry
