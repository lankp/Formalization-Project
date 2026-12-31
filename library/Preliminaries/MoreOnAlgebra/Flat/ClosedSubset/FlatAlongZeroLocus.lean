/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ClosedSubset/FlatAlongZeroLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.Flat.FlatAtPointCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
public import Preliminaries.CommutativeAlgebra.Flat.TowerLTensor
public import Preliminaries.DerivedCategories.Resolution.Syzygies
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Flatness on a principal open and at its primes

Let `M` be a module over an algebra `S` over a commutative ring `R`. If the localization of `M` away
from `g` is flat over `R`, then so are the localizations at the primes that do not contain `g`.

## Main results

* `Module.Flat.localizedModule_atPrime_of_away`: the statement above.

## References

* [Stacks Project, Tag 05LL](https://stacks.math.columbia.edu/tag/05LL)
-/

@[expose] public section

/-- If `M_g` is flat over `R` and the prime `q` does not contain `g`, then `M_q` is flat over `R`.
-/
theorem Module.Flat.localizedModule_atPrime_of_away
    {R : Type*} {S : Type*} {M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] (q : Ideal S) [q.IsPrime] (g : S)
    (hg : g ∉ q) [Module.Flat R (LocalizedModule.Away g M)] :
    Module.Flat R (LocalizedModule.AtPrime q M) := by
  have hle : Submonoid.powers g ≤ q.primeCompl := Submonoid.powers_le.mpr hg
  exact Module.Flat.of_isLocalizedModule_of_tower q.primeCompl
    (IsLocalizedModule.liftOfLE (Submonoid.powers g) q.primeCompl hle
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M)
      (LocalizedModule.mkLinearMap q.primeCompl M))
