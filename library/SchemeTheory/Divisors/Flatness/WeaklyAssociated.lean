/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/WeaklyAssociated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import SchemeTheory.Divisors.AssociatedPoints

/-!
# Weakly associated points of a sheaf of modules

A point `x` of a scheme `X` is weakly associated to an `𝒪_X`-module `F` if the maximal ideal of
`𝒪_{X, x}` is minimal among the primes that contain the annihilator of some element of `F_x`.

## Main definitions

* `DCAG.Divisors.IsWeaklyAssociatedPoint`: the predicate.
* `DCAG.Divisors.weaklyAssociatedPoints`: the set `WeakAss(F)`.
* `DCAG.Divisors.schemeWeaklyAssociatedPoints`: the set `WeakAss(X)`, for the structure sheaf.
* `DCAG.Divisors.relativeAssassin`: the relative assassin `Ass_{X/S}(F)`, the union of the
  associated points of the restrictions of `F` to the fibres of `X ⟶ S`.

## Main results

* `DCAG.Divisors.isWeaklyAssociatedPoint_iff_exists_radical_annihilator_eq`: the maximal ideal is
  the radical of the annihilator of an element of the stalk.
* `DCAG.Divisors.IsAssociatedPoint.isWeaklyAssociatedPoint`: associated points are weakly
  associated.
* `DCAG.Divisors.IsWeaklyAssociatedPoint.nontrivial`: the stalk at a weakly associated point is
  nonzero.

## References

* [Stacks Project, Tag 056L](https://stacks.math.columbia.edu/tag/056L)
* [Stacks Project, Tag 05AT](https://stacks.math.columbia.edu/tag/05AT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}}

/-- A point `x` is *weakly associated* to an `𝒪_X`-module `F` when the maximal ideal of the local
ring `𝒪_{X, x}` is a weakly associated prime of the stalk `F_x`, that is, when it is minimal among
the primes containing the annihilator of some element of `F_x`. -/
@[stacks 056L "part (1)"]
abbrev IsWeaklyAssociatedPoint (F : X.Modules) (x : X) : Prop :=
  IsWeaklyAssociatedPrime (X.presheaf.stalk x)
    (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x))

/-- The set `WeakAss(F)` of points weakly associated to an `𝒪_X`-module `F`. -/
@[stacks 056L "part (2)"]
abbrev weaklyAssociatedPoints (F : X.Modules) : Set X := {x | IsWeaklyAssociatedPoint F x}

/-- Membership in the weakly associated points of a sheaf of modules is the weakly associated
point predicate. -/
@[simp]
theorem mem_weaklyAssociatedPoints_iff (F : X.Modules) (x : X) :
    x ∈ weaklyAssociatedPoints F ↔ IsWeaklyAssociatedPoint F x :=
  Iff.rfl

/-- The weakly associated points `WeakAss(X)` of a scheme `X` are the weakly associated points of
its structure sheaf. -/
@[stacks 056L "part (3)"]
abbrev schemeWeaklyAssociatedPoints (X : Scheme.{u}) : Set X :=
  weaklyAssociatedPoints (SheafOfModules.unit X.ringCatSheaf)

/-- A point is weakly associated to a scheme exactly when it is weakly associated to the
structure sheaf. -/
@[simp]
theorem mem_schemeWeaklyAssociatedPoints_iff (X : Scheme.{u}) (x : X) :
    x ∈ schemeWeaklyAssociatedPoints X ↔
      IsWeaklyAssociatedPoint (SheafOfModules.unit X.ringCatSheaf) x :=
  Iff.rfl

/-- Over the local ring `𝒪_{X, x}` the minimality clause may be traded for an equality of
radicals: `x` is weakly associated to `F` exactly when some element of the stalk `F_x` has
annihilator with radical the maximal ideal. -/
theorem isWeaklyAssociatedPoint_iff_exists_radical_annihilator_eq {F : X.Modules} {x : X} :
    IsWeaklyAssociatedPoint F x ↔
      ∃ m : TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x,
        (Submodule.span (X.presheaf.stalk x) {m}).annihilator.radical =
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
  isWeaklyAssociatedPrime_maximalIdeal_iff_exists_radical_eq
    (N := TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)

/-- An associated point is weakly associated ([Stacks, Tag 0589]). -/
theorem IsAssociatedPoint.isWeaklyAssociatedPoint {F : X.Modules} {x : X}
    (h : IsAssociatedPoint F x) : IsWeaklyAssociatedPoint F x := by
  obtain ⟨m, hm⟩ := isAssociatedPoint_iff_annihilator_span_eq.mp h
  exact ⟨m, ⟨⟨(IsLocalRing.maximalIdeal.isMaximal _).isPrime, hm.le⟩,
    fun q hq _ ↦ hm.ge.trans hq.2⟩⟩

/-- `Ass(F) ⊆ WeakAss(F)`: the associated points of a sheaf of modules on a scheme are weakly
associated. -/
theorem associatedPoints_subset (F : X.Modules) :
    associatedPoints F ⊆ weaklyAssociatedPoints F :=
  fun _ hx ↦ hx.isWeaklyAssociatedPoint

/-- The stalk of `F` at a weakly associated point is nonzero: the annihilator of `0` is the
whole ring, whose radical is not the maximal ideal. -/
theorem IsWeaklyAssociatedPoint.nontrivial {F : X.Modules} {x : X}
    (h : IsWeaklyAssociatedPoint F x) :
    Nontrivial (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) := by
  obtain ⟨m, hm⟩ := isWeaklyAssociatedPoint_iff_exists_radical_annihilator_eq.mp h
  refine ⟨m, 0, fun hm0 ↦ ?_⟩
  refine (IsLocalRing.maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top ?_
  rw [← hm, hm0, Submodule.span_zero_singleton, Submodule.annihilator_bot, Ideal.radical_top]

variable {S : Scheme.{u}}

/-- The *relative assassin* `Ass_{X/S}(F)` of an `𝒪_X`-module along `f : X ⟶ S` is the union over
the points of `S` of the images in `X` of the associated points of the restriction of `F` to the
scheme-theoretic fibre. -/
@[stacks 05AT]
noncomputable def relativeAssassin (f : X ⟶ S) (F : X.Modules) : Set X :=
  ⋃ s : S, f.fiberι s '' associatedPoints ((Scheme.Modules.pullback (f.fiberι s)).obj F)

/-- A point lies in the relative assassin exactly when it is the image of an associated point
of the restriction of the module to one of the fibres. -/
@[simp]
theorem mem_relativeAssassin (f : X ⟶ S) (F : X.Modules) (x : X) :
    x ∈ relativeAssassin f F ↔
      ∃ (s : S) (y : f.fiber s),
        y ∈ associatedPoints ((Scheme.Modules.pullback (f.fiberι s)).obj F) ∧
          f.fiberι s y = x := by
  simp only [relativeAssassin, Set.mem_iUnion, Set.mem_image]

end DCAG.Divisors

end
