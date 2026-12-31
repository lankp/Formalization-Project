/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GRing/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.FlatQuotient
public import Preliminaries.MoreOnAlgebra.RegularRingHom

/-!
# G-rings

A Noetherian ring is a G-ring if for each prime `p` the map from the local ring at `p` to its
completion is regular.  Completions of G-rings along ideals need not be G-rings [Nishimura].

## Main definitions

* `IsGRing`: the predicate that a commutative ring is a G-ring.

## References

* [Nishimura]
* [Dumitrescu]
* [Stacks Project, Tag 07GH](https://stacks.math.columbia.edu/tag/07GH)
* [Stacks Project, Tag 07PW](https://stacks.math.columbia.edu/tag/07PW)
-/

@[expose] public section

universe u

/-- A commutative ring is a G-ring if it is Noetherian and for every prime ideal `p` the map from
the local ring at `p` to its completion is regular. -/
@[stacks 07GH]
def IsGRing (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ (p : Ideal R) [p.IsPrime],
      RingHom.IsRegular
        (algebraMap (Localization.AtPrime p)
          (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p))
            (Localization.AtPrime p)))
