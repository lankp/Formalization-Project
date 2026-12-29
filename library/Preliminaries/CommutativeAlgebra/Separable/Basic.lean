/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/Separable/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.FieldTheory.SeparablyGenerated
import Preliminaries.Tags.StacksAttribute

public import Preliminaries.CommutativeAlgebra.Separable.TFAE

/-!
# A separably generated field extension is separable

Following [stacks, 030O], a field extension `K/k` is *separably generated* if there is a
transcendence basis `s` of `K/k` such that `K` is separable algebraic over `k(s)` (a *separating*
transcendence basis), and `K/k` is *separable* if every subextension `k ⊆ L ⊆ K` with `L` finitely
generated over `k` is separably generated over `k`. A separating transcendence basis of `K/k` need
not restrict to one of `L/k`; nevertheless a separably generated extension is separable: for every
finitely generated subextension `L/k` there is a finite separating transcendence basis of `L/k`.

## Main results

* `exists_isTranscendenceBasis_and_isSeparable_of_isSeparable_adjoin_of_essFiniteType`: if `K/k`
  has a separating transcendence basis and `k ⊆ L ⊆ K` with `L/k` finitely generated, then `L/k`
  has a finite separating transcendence basis.

## Implementation notes

"Separably generated" is spelled out as
`∃ t, IsTranscendenceBasis k t ∧ Algebra.IsSeparable (IntermediateField.adjoin k t) L`, the shape
used by `exists_isTranscendenceBasis_and_isSeparable_of_perfectField`; Mathlib's
`Algebra.IsSeparable` is separability of an algebraic extension. The subextension is an abstract
field `L` in a tower `k → L → K`, which specializes to `L : IntermediateField k K`, and "finitely
generated field extension" is `Algebra.EssFiniteType k L` (`IntermediateField.fg_top_iff`).

## References

* [Stacks Project, Tag 030P](https://stacks.math.columbia.edu/tag/030P)
* [Stacks Project, Tag 030X](https://stacks.math.columbia.edu/tag/030X)
-/

@[expose] public section

namespace DCAG.Separable.SeparablyGenerated

/-- A geometrically reduced, finitely generated field extension is separably generated, by a finite
separating transcendence basis. -/
private theorem exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced (k L : Type*)
    [Field k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    [Algebra.IsGeometricallyReduced k L] :
    ∃ t : Finset L,
      IsTranscendenceBasis k ((↑) : t → L) ∧
        Algebra.IsSeparable (IntermediateField.adjoin k (t : Set L)) L := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  obtain hp' | rfl := expChar_is_prime_or_one (R := k) p
  · have H := ((Algebra.isSeparableExtension_tfae k L p).out 4 2).mp ‹_›
    exact
      exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType p hp'
        fun t ht ↦ H _ ht
  · have : CharZero k := charZero_of_expChar_one' k
    exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L

/-- A separably generated field extension is separable. Let `K/k` be a field extension with a
separating transcendence basis `s`, that is, a transcendence basis of `K/k` such that `K` is
separable algebraic over `k(s)`. Then every subextension `k ⊆ L ⊆ K` which is finitely generated
over `k` again has a separating transcendence basis: there is a finite transcendence basis `t` of
`L/k` such that `L` is separable algebraic over `k(t)`. -/
@[stacks 030X]
public theorem
    _root_.exists_isTranscendenceBasis_and_isSeparable_of_isSeparable_adjoin_of_essFiniteType
    {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra L K]
    [IsScalarTower k L K] [Algebra.EssFiniteType k L] {s : Set K}
    (hs : IsTranscendenceBasis k ((↑) : s → K))
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k s) K) :
    ∃ t : Finset L,
      IsTranscendenceBasis k ((↑) : t → L) ∧
        Algebra.IsSeparable (IntermediateField.adjoin k (t : Set L)) L := by
  have : Algebra.IsSeparablyGenerated k K := ⟨s, hs, hsep⟩
  have : Algebra.IsGeometricallyReduced k K :=
    DCAG.GeometricallyReduced.Separability.isGeometricallyReduced_of_isSeparablyGenerated k K
  have : Algebra.IsGeometricallyReduced k L :=
    .of_injective (IsScalarTower.toAlgHom k L K) (algebraMap L K).injective
  exact exists_isTranscendenceBasis_and_isSeparable_of_isGeometricallyReduced k L

end DCAG.Separable.SeparablyGenerated

