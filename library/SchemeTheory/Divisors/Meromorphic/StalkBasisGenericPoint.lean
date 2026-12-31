/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/StalkBasisGenericPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.DenominatorSupport
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.GenericPointGluing.GenericPoints

/-!
# Bases of the stalks of an invertible module

## Main results

* `DCAG.Divisors.IsStalkBasis.of_surjective_smul`: a generator of a free stalk of rank one is a
  basis.
* `DCAG.Divisors.exists_isStalkBasis_germ_of_isInvertible`: near each point an invertible module
  has a section whose germ is a basis of the stalk.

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

/-- If some element of the stalk is a stalk basis and multiplication by `m'` is surjective, then
`m'` is a stalk basis too. -/
theorem IsStalkBasis.of_surjective_smul {X : Scheme.{u}} {L : X.Modules} {y : X}
    {m m' : L.presheaf.stalk y} (hm : IsStalkBasis L y m)
    (hsurj : Function.Surjective fun r : X.presheaf.stalk y ↦ r • m') :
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

/-- An invertible module has a stalk basis at every point ([Stacks, Tag 0B8M]). -/
theorem exists_isStalkBasis_germ_of_isInvertible {Y : Scheme.{u}} (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L)
    (y : Y) :
    ∃ (W : Y.Opens) (hy : y ∈ W) (a : Γ(L, W)), IsStalkBasis L y (L.presheaf.germ W y hy a) := by
  have hloc : ∀ z : Y.toRingedSpace.carrier,
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk Y.toRingedSpace z) :=
    fun z ↦ Y.isLocalRing z
  have hinv : DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing
        Y.toRingedSpace).property L := hL
  obtain ⟨W, hy, a, hbij⟩ := DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible
    (X := Y.toRingedSpace) L y
  exact ⟨W, hy, a, isStalkBasis_germ_of_bijective_smul a (fun V hV ↦ hbij V hV) y hy⟩

end DCAG.Divisors

end
