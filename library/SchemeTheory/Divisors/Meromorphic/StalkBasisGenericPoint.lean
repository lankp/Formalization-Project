/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/StalkBasisGenericPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.Divisors.DenominatorSupport
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.GenericPointGluing.GenericPoints

/-!
# A regular meromorphic section near a generic point of an irreducible component

Let `X` be a scheme, `L` an invertible `𝒪_X`-module and `s` a *regular* meromorphic section of
`L` in the sense of [Tag 02OX](https://stacks.math.columbia.edu/tag/02OX). This file proves that
near a generic point of an irreducible component of `X` the section `s` is the meromorphic image
of an honest section of `L` whose germ there is a *basis* of the stalk.

That is the local input to [Tag 02OY](https://stacks.math.columbia.edu/tag/02OY) part (2), the
regularity of a pullback: it is what makes the germ of the pulled-back section nonzero.

## Main results

* `DCAG.Divisors.IsStalkBasis.of_surjective_smul`: a generator of a free rank one stalk is a
  basis.
* `DCAG.Divisors.exists_isStalkBasis_germ_of_isInvertible`: an invertible module has a stalk
  basis at every point. This is the converse half of
  [Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M) read on one stalk.

## Implementation notes

The last result sharpens `AlgebraicGeometry.exists_isAffineOpen_nhds_denominator_numerator`,
which puts `s` in the normal form `b · s = a · g` on an affine open with `b` a nonzerodivisor,
`g` a generator of `L` there, and — by
`AlgebraicGeometry.numerator_mem_nonZeroDivisors`, the only use of regularity — the numerator `a`
a nonzerodivisor as well. At a generic point of an irreducible component the local ring has
dimension zero, so a nonzerodivisor germ is a unit
(`DCAG.AlgebraicGeometry.GenericPointSheaf.isUnit_of_mem_nonZeroDivisors_stalk`); hence the
germs of both `a` and `b` are units. Shrinking to the basic open set of `b` makes `b` invertible
on sections, so there `s` is the meromorphic image of `(b⁻¹ a) · g`, and the germ of that is a
unit multiple of the germ of `g`.

That the germ of `g` is a stalk *basis* and not merely a generator is the only place
invertibility of `L` is used a second time: the normal form keeps only surjectivity of
multiplication by `g`, so the germ of `g` is compared with the honest basis that
`exists_isStalkBasis_germ_of_isInvertible` supplies, and
`DCAG.Divisors.IsStalkBasis.of_surjective_smul` upgrades it.

Three spellings of a germ of a module meet in this area of the tree. Everything below is kept in
the `AlgebraicGeometry.Scheme.Modules` one, in which `DCAG.Divisors.IsStalkBasis` is stated:
the `DCAG.SheafOfModules.TensorStalkRingedSpace.grpGerm` spelling carries a *different* module
structure on the stalk, equal only by `DCAG.SheafOfModules.stalkModule_eq` and not at the
transparency a `Function.Bijective` motive uses, so invertibility is read through the
*sectionwise* bijectivity of
`DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible` and
`DCAG.Divisors.isStalkBasis_germ_of_bijective_smul`, where only one module structure exists.

## References

* [Stacks Project, Tag 02OX](https://stacks.math.columbia.edu/tag/02OX)
* [Stacks Project, Tag 02OY](https://stacks.math.columbia.edu/tag/02OY)
* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace DCAG.Divisors

/-! ### Stalk bases from sectionwise generation -/

/-- **A generator of a free rank one stalk is a basis.** If some element of the stalk is a stalk
basis and multiplication by `m'` is surjective, then `m'` is a stalk basis too: `m'` is a
multiple of the basis by a scalar which the surjectivity makes invertible. -/
theorem IsStalkBasis.of_surjective_smul {X : Scheme.{u}} {L : X.Modules} {y : X}
    {m m' : L.presheaf.stalk y} (hm : IsStalkBasis L y m)
    (hsurj : Function.Surjective fun r : X.presheaf.stalk y => r • m') :
    IsStalkBasis L y m' := by
  obtain ⟨c, hc⟩ := hm.surjective m'
  replace hc : c • m = m' := hc
  obtain ⟨d, hd⟩ := hsurj m
  replace hd : d • m' = m := hd
  have key : (d * c) • m = (1 : X.presheaf.stalk y) • m := by
    rw [mul_smul, hc, hd, one_smul]
  have hdc : d * c = 1 := hm.injective key
  rw [← hc]
  exact hm.smul_of_isUnit (isUnit_iff_exists.mpr ⟨d, by rw [mul_comm]; exact hdc, hdc⟩)

/-- **An invertible module has a stalk basis at every point**, the converse half of
[Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M) read on one stalk. It is obtained from the
sectionwise bijectivity that `DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible`
supplies, so that the stalk module structure never has to be transported. -/
theorem exists_isStalkBasis_germ_of_isInvertible {Y : Scheme.{u}} (L : Y.Modules)
    (hL : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L)
    (y : Y) :
    ∃ (W : Y.Opens) (hy : y ∈ W) (a : Γ(L, W)), IsStalkBasis L y (L.presheaf.germ W y hy a) := by
  have hloc : ∀ z : Y.toRingedSpace.carrier,
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y.toRingedSpace z) :=
    fun z => Y.isLocalRing z
  have hinv : DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing
        Y.toRingedSpace).property L :=
    (DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).mpr hL
  obtain ⟨W, hy, a, hbij⟩ := DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible
    (X := Y.toRingedSpace) L y
  exact ⟨W, hy, a, isStalkBasis_germ_of_bijective_smul a (fun V hV => hbij V hV) y hy⟩

end DCAG.Divisors

end
