/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/SchemeLocalRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.GeometricPointFiber

/-!
# The étale local ring at a geometric point

## Main definitions

* `AlgebraicGeometry.etaleLocalRing`: the stalk of the étale structure sheaf at a geometric point.

## References

* [Stacks Project, Tag 03PS](https://stacks.math.columbia.edu/tag/03PS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

/-- The étale local ring `𝒪_{S, s}^{sh}` of `S` at a geometric point `s`: the stalk of the étale
structure sheaf. -/
@[stacks 03PS "part (1)", sga "4 VIII 4.3" "strictly local ring"]
abbrev etaleLocalRing (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (s : GeometricPoint S) : RingCat.{u} :=
  etaleStalk B S hS s (SmallEtale.structureSheaf B S hS).obj

end AlgebraicGeometry
