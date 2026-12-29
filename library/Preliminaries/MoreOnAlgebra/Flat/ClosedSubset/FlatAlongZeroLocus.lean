/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ClosedSubset/FlatAlongZeroLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
public import Preliminaries.CommutativeAlgebra.Flat.TowerLTensor
public import Preliminaries.Tags.StacksAttribute

/-!
# Flatness along the inverse image of a closed subset of the base

Let `R → S` be a map of commutative rings, let `I` be an ideal of `R` and let `M` be an
`S`-module. We say that `M` is flat over `R` along the inverse image of the zero locus of `I`
when every localization of `M` at a prime of `S` containing the extension of `I` is flat over
`R`. This condition is stable under arbitrary base change and descends along a base change which
is surjective onto the closed subset and has flat local rings there.

## Main results

* `Module.Flat.localizedModule_atPrime_of_away`: flatness on a principal open gives flatness at
  each of its primes.

## References

* [The Stacks Project, Tag 052W](https://stacks.math.columbia.edu/tag/052W)
* [The Stacks Project, Tag 052X](https://stacks.math.columbia.edu/tag/052X)
* [The Stacks Project, Tag 05LL](https://stacks.math.columbia.edu/tag/05LL)
-/

@[expose] public section

open scoped TensorProduct

universe u v w x uS uM uL uT uA uB uLam

/-! ### Flatness on a principal open versus at a prime -/

/-- Flatness of a principal localization implies flatness at every prime of the principal open
it defines. -/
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
