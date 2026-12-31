/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Impurities
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Base change of impurities

Let `ℱ` be a quasi-coherent module of finite type on a scheme `X` of finite type over `S`
and `s` a point of `S`.  A base change `S' ⟶ S` and a point `s'` of `S'` give the same data over
`S'`.

## Main definitions

* `AlgebraicGeometry.PrePureSituation.baseChange`: the base change of a pre-pure situation.

## Main results

* `AlgebraicGeometry.closure_inter_range_fiberι_eq_empty`: if the closure of the image of a point
  does not meet a fibre, then neither does the closure of the point.

## References

* [Stacks Project, Tag 05FW](https://stacks.math.columbia.edu/tag/05FW)
* [Stacks Project, Tag 05IY](https://stacks.math.columbia.edu/tag/05IY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `r : X' ⟶ X` lie over `g : S' ⟶ S`.  If the closure of `r x` does not meet the fibre of `X`
over `g t`, then the closure of `x` does not meet the fibre of `X'` over `t`. -/
theorem closure_inter_range_fiberι_eq_empty {X X' S S' : Scheme.{u}} {r : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (h : r ≫ f = f' ≫ g) {x : X'} {t : S'}
    (hx : closure {r x} ∩ Set.range (f.fiberι (g t)) = ∅) :
    closure {x} ∩ Set.range (f'.fiberι t) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hy, hyt⟩ ↦
    Set.eq_empty_iff_forall_notMem.mp hx (r y)
      ⟨((specializes_iff_mem_closure.mpr hy).map r.continuous).mem_closure, ?_⟩
  rw [Scheme.Hom.range_fiberι] at hyt ⊢
  rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  exact congrArg g hyt

/-- The base change of a pre-pure situation along a morphism `g : S' ⟶ S`, with a point `s'` of
`S'` as its chosen point. -/
abbrev PrePureSituation.baseChange (P : PrePureSituation.{u}) {S' : Scheme.{u}} (g : S' ⟶ P.S)
    (s' : S') : PrePureSituation.{u} where
  S := S'
  X := pullback P.f g
  f := pullback.snd P.f g
  F := (Scheme.Modules.pullback (pullback.fst P.f g)).obj P.F
  isFiniteType := SheafOfModules.pullback_isFiniteType (pullback.fst P.f g).toLRSHom.toShHom P.F
  s := s'

end AlgebraicGeometry
