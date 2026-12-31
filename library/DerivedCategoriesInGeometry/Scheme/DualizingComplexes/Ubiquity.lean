/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Ubiquity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinRingDualizing
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.KrullDimension.Field
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein

/-!
# The ubiquity of dualizing complexes: fields, the integers, Dedekind domains

[Stacks, Tag 0BFR] lists five classes of rings that have a dualizing complex. This file settles
three of them: the fields, the ring `ℤ`, and the Dedekind domains.

A field `k` is a regular local ring, hence Gorenstein, so `k[0]` is a dualizing complex for `k`;
this is the source's class (1). For a Dedekind domain `A` — class (4), and class (3) because `ℤ`
is one — the source argues that every ideal of `A` is a finite projective module, so that every
`A`-module has injective dimension at most `1`, whence `A[0]` is a dualizing complex. The route
taken here is the same bound by way of the global dimension: a Dedekind domain is a regular ring
(`IsRegularRing`) of Krull dimension at most one, and over a regular ring of finite Krull
dimension `d` the global dimension equals `d` ([Stacks, Tag 00OE]), so each cyclic module `A/I`
has projective dimension at most `d` and `Ext^{d+1}(A/I, A)` vanishes; by Baer's criterion in the
form of `ModuleCat.hasInjectiveDimensionLE_of_quotients` the module `A` then has injective
dimension at most `d`, which by [Stacks, Tag 0DW9 (2)] is exactly the assertion that `A[0]` is a
dualizing complex.

## Main results

* `Dualizing.exists_isDualizingComplex` — **[Stacks, Tag 0BFR]** for the class of fields.
* `Dualizing.hasInjectiveDimensionLE_of_isRegularRing` — over a regular ring of Krull dimension
  `d` the regular module has injective dimension at most `d`.

## Implementation notes

The existence claims are stated in the derived category of modules whose universe agrees with
that of the ring; this is the universe-polymorphic form of the source's category of modules.

`IsDedekindDomain` is Mathlib's class: a Noetherian integrally closed domain in which every
nonzero prime is maximal. Like the source's notion it does not exclude fields, so the Dedekind
case is stated with no extra hypothesis and the proof splits on `IsField A` only to name the
Krull dimension (`0` for a field, `1` otherwise).

The remaining two classes of [Stacks, Tag 0BFR] are elsewhere: the Noetherian complete local
rings are `Dualizing.exists_isDualizingComplex_of_isPrecomplete_maximalIdeal` in
`library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/UbiquityCompleteLocal.lean`, and the
closure of the list under
the four operations of clause (5) is in
`StacksFrontier/RingTheory/Dualizing/UbiquityStability.lean`. The statement conjoining all five
clauses is `Dualizing.exists_isDualizingComplex_ubiquity` in
`StacksFrontier/RingTheory/Dualizing/UbiquityFiveClasses.lean`.

## References

* [Stacks Project, Tag 0BFR](https://stacks.math.columbia.edu/tag/0BFR)
* [Stacks Project, Tag 0DW9](https://stacks.math.columbia.edu/tag/0DW9)
* [Stacks Project, Tag 00OE](https://stacks.math.columbia.edu/tag/00OE)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- **Stacks Project, Tag 0BFR (fields).** Every field has a dualizing complex. -/
@[stacks 0BFR "fields"]
theorem exists_isDualizingComplex (k : Type u) [Field k] :
    ∃ K : DerivedCategory (ModuleCat.{u} k), IsDualizingComplex K :=
  ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k),
    IsRegularLocalRing.isGorensteinLocalRing k⟩

/-- **Over a regular ring of Krull dimension `d` the regular module has injective dimension at
most `d`.** The global dimension of such a ring is `d` ([Stacks, Tag 00OE]), so every cyclic
module has projective dimension at most `d` and therefore `Ext^{d + 1}(A/I, A) = 0` for every
ideal `I`; Baer's criterion in the form `ModuleCat.hasInjectiveDimensionLE_of_quotients` turns
that vanishing into the bound on the injective dimension of `A`. -/
theorem hasInjectiveDimensionLE_of_isRegularRing (A : Type u) [CommRing A] [IsRegularRing A]
    (d : ℕ) (hdim : ringKrullDim A = (d : WithBot ℕ∞)) :
    HasInjectiveDimensionLE (ModuleCat.of A A : ModuleCat.{u} A) d := by
  have hinput : IsRegularRing A ∧ ringKrullDim A = (d : WithBot ℕ∞) := ⟨‹IsRegularRing A›, hdim⟩
  have hgl : (⨆ M : ModuleCat.{u} A, projectiveDimension M) = (d : WithBot ℕ∞) :=
    ((isRegularRing_tfae (R := A) d).out 1 2).mpr hinput
  refine ModuleCat.hasInjectiveDimensionLE_of_quotients (ModuleCat.of A A) d fun I => ?_
  let M : ModuleCat.{u} A := ModuleCat.of A (Shrink.{u, u} (A ⧸ I))
  have hpdlt : projectiveDimension M < ((d + 1 : ℕ) : WithBot ℕ∞) := by
    change projectiveDimension M < (d : WithBot ℕ∞) + 1
    exact (ENat.WithBot.lt_add_one_iff (n := projectiveDimension M) (m := d)).2
      ((le_iSup (fun N : ModuleCat.{u} A => projectiveDimension N) M).trans hgl.le)
  have : HasProjectiveDimensionLT M (d + 1) := projectiveDimension_lt_iff.mp hpdlt
  exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl (ModuleCat.of A A)

end Dualizing
