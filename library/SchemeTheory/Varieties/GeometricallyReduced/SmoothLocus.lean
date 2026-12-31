/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyReduced/SmoothLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Smooth.Locus
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import Preliminaries.CommutativeAlgebra.Separable.TFAE

/-!
# A geometrically reduced algebra over a field is smooth at its minimal primes

Let `B` be a geometrically reduced algebra over a field `k`. The localizations of `B` are
geometrically reduced, and `B` is formally smooth over `k` at each of its minimal primes.

## Main results

* `Algebra.isReduced_tensorProduct_localization`: if `L ⊗[k] B` is reduced, then so is
  `L ⊗[k] Localization M`.
* `Algebra.isGeometricallyReduced_localization`: the localizations of a geometrically reduced
  algebra are geometrically reduced.
* `Algebra.isSmoothAt_of_mem_minimalPrimes`: a geometrically reduced algebra over a field is smooth
  at its minimal primes.
* `Algebra.mem_smoothLocus_of_mem_minimalPrimes`: the minimal primes lie in the smooth locus.

## References

* [Stacks Project, Tag 056V](https://stacks.math.columbia.edu/tag/056V)
* [Stacks Project, Tag 030W](https://stacks.math.columbia.edu/tag/030W)
* [Stacks Project, Tag 0321](https://stacks.math.columbia.edu/tag/0321)
* [Stacks Project, Tag 00TB](https://stacks.math.columbia.edu/tag/00TB)
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Algebra

/-- Let `B` and `L` be `k`-algebras and `M` a submonoid of `B`. If `L ⊗[k] B` is reduced, then so is
its localization `L ⊗[k] Localization M`. -/
theorem isReduced_tensorProduct_localization (k B L : Type u) [CommRing k] [CommRing B]
    [Algebra k B] [CommRing L] [Algebra k L] (M : Submonoid B) (h : IsReduced (L ⊗[k] B)) :
    IsReduced (L ⊗[k] Localization M) := by
  let : Algebra (L ⊗[k] B) (L ⊗[k] Localization M) :=
    (Algebra.TensorProduct.map (AlgHom.id k L)
      (IsScalarTower.toAlgHom k B (Localization M))).toAlgebra
  have : IsScalarTower L (L ⊗[k] B) (L ⊗[k] Localization M) :=
    .of_algebraMap_eq fun x ↦ by simp [RingHom.algebraMap_toAlgebra]
  have := IsLocalization.tensorProduct_tensorProduct_right k L M (Localization M)
    (by
      ext x
      simp [RingHom.algebraMap_toAlgebra])
  exact isReduced_localizationPreserves
    (M.map (Algebra.TensorProduct.includeRight (R := k) (A := L))) (L ⊗[k] Localization M) h

/-- The localizations of a geometrically reduced algebra over a field are geometrically reduced. -/
theorem isGeometricallyReduced_localization (k B : Type u) [Field k] [CommRing B]
    [Algebra k B] [Algebra.IsGeometricallyReduced k B] (M : Submonoid B) :
    Algebra.IsGeometricallyReduced k (Localization M) := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  exact isReduced_tensorProduct_localization k B (AlgebraicClosure k) M
    ((Algebra.isGeometricallyReduced_field_iff k B).mp ‹_›)

/-- A geometrically reduced algebra over a field is smooth at its minimal primes. -/
theorem isSmoothAt_of_mem_minimalPrimes (k B : Type u) [Field k] [CommRing B] [Algebra k B]
    [Algebra.IsGeometricallyReduced k B] (q : Ideal B) [q.IsPrime] (hq : q ∈ minimalPrimes B) :
    Algebra.IsSmoothAt k q := by
  have : IsReduced B := Algebra.isReduced_of_isGeometricallyReduced k
  have : Ring.KrullDimLE 0 (Localization.AtPrime q) :=
    Ring.KrullDimLE.of_isLocalization q hq _
  have : Algebra.IsGeometricallyReduced k (Localization.AtPrime q) :=
    isGeometricallyReduced_localization k B q.primeCompl
  let : Field (Localization.AtPrime q) := Ring.KrullDimLE.isField_of_isReduced.toField
  exact (Algebra.FormallySmooth.iff_isSeparableExtension k (Localization.AtPrime q)).mpr
    (((Algebra.isSeparableExtension_tfae k (Localization.AtPrime q) (ringExpChar k)).out 4 1).mp
      ‹_›)

/-- The minimal primes of a geometrically reduced algebra over a field lie in its smooth locus. -/
theorem mem_smoothLocus_of_mem_minimalPrimes (k B : Type u) [Field k] [CommRing B]
    [Algebra k B] [Algebra.IsGeometricallyReduced k B] (p : PrimeSpectrum B)
    (hp : p.asIdeal ∈ minimalPrimes B) : p ∈ Algebra.smoothLocus k B :=
  isSmoothAt_of_mem_minimalPrimes k B p.asIdeal hp

end Algebra
