/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImageQcqs/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward

/-!
# Quasi-coherence of higher direct images reduces to the positive degrees

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes and let `F` be a
quasi-coherent `𝒪_X`-module. [Stacks, Tag 01XJ] asserts that every higher direct image
`R ᵖ f_* F` is quasi-coherent. This file treats the degrees that do not need the
Mayer--Vietoris argument of [Stacks, Tag 01EC], reducing the statement to the positive degrees:

* negative `p` is [Stacks, Tag 01XJ]'s trivial case, the higher direct image being zero
  (`DCAG.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_higherDirectImage_of_neg`);
* degree `0` is the direct image `f_* F`, quasi-coherent by [Stacks, Tag 01LC]
  (`AlgebraicGeometry.pushforward_isQuasicoherent`);
* Mathlib's `ℕ`-indexed `CategoryTheory.Functor.rightDerived` has no negative degrees at all,
  so for it only degree `0` and the positive degrees occur.

The consequence is that the whole of [Stacks, Tag 01XJ], in either indexing, and with it the
quasi-coherence clause of [Stacks, Tag 0EX4] — where properness supplies quasi-compactness and
quasi-separatedness and buys nothing else — follow from the positive-degree statement alone.

## Main results

* `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage_zero` and
  `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived_zero`: the
  degree-zero case of [Stacks, Tag 01XJ], unconditionally, in the `ℤ`-indexing and in the
  `ℕ`-indexing.
* `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage_of_forall_pos`
  and
  `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerived_of_forall_pos`:
  the positive degrees imply all degrees.

## Implementation notes

No `@[stacks]` attribute is attached: Tag 01XJ asserts quasi-coherence in *every* degree, and
the positive degrees are not proved in this file; the full statement is
`DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_higherDirectImage`. The two
indexings of the higher right derived functors are compared by
`DCAG.DerivedIndexing.rightDerivedIso`, and the derived category instances are
`CategoryTheory.HasDerivedCategory.standard`, installed as a local instance.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
* [Stacks Project, Tag 0EX4](https://stacks.math.columbia.edu/tag/0EX4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.HigherDirectImageQcoh

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
  (F : X.Modules) [F.IsQuasicoherent]

/-- **The degree-zero case of [Stacks, Tag 01XJ].** For a quasi-compact and quasi-separated
morphism of schemes, `R ⁰ f_* F` is quasi-coherent whenever `F` is: it is the direct image
`f_* F`, which is quasi-coherent by [Stacks, Tag 01LC]. -/
theorem isQuasicoherent_higherDirectImage_zero :
    (((Scheme.Modules.pushforward f).rightDerivedPlus 0).obj F).IsQuasicoherent :=
  (HigherDirectImage.isQuasicoherent_higherDirectImage_zero_iff f F).2 inferInstance

/-- **[Stacks, Tag 01XJ] follows from its positive degrees.** If `R ⁿ f_* F` is quasi-coherent
for every `n > 0` then it is quasi-coherent in every integer degree: negative degrees vanish
and degree zero is [Stacks, Tag 01LC]. -/
theorem isQuasicoherent_higherDirectImage_of_forall_pos
    (h : ∀ n : ℕ, 0 < n →
      (((Scheme.Modules.pushforward f).rightDerivedPlus (n : ℤ)).obj F).IsQuasicoherent)
    (p : ℤ) : (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsQuasicoherent := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · exact HigherDirectImage.isQuasicoherent_higherDirectImage_of_neg f F p hp
  · exact isQuasicoherent_higherDirectImage_zero f F
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
    exact h n (by exact_mod_cast hp)

end DCAG.AlgebraicGeometry.HigherDirectImageQcoh

end
