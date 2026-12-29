/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernComponent/Trivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk

/-!
# An invertible module is trivialized near every point

Let `X` be a scheme and let `L` be an invertible `𝒪_X`-module. This file proves that `L` is
*trivialized near* every point of `X` in the sense of `DCAG.Divisors.IsTrivializedNear`: some
open neighbourhood of the point carries a section of `L` whose germ is a basis of the free
rank-one stalk at each of its points.

That condition is the rank-one hypothesis which the order of vanishing of a meromorphic section
(`DCAG.Divisors.orderOfVanishing`, Stacks 02SF) and its Weil divisor
(`DCAG.Divisors.weilDivisorOfMeromorphicSection`, Stacks 0BE6 (1)) carry explicitly, so the
bridge here discharges that hypothesis for an invertible module and makes the whole
order-of-vanishing calculus of `StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder` apply to the
situation of Stacks 02SJ, where `L` is invertible.

## The argument

Invertibility produces a module `N` and a trivialization `ψ : L ⊗_{𝒪_X} N ≅ 𝒪_X`, and
`DCAG.SheafOfModules.exists_tensorPairing_eq_one_nhds` turns that, at a point whose structure
stalk is a local ring, into sections `s` of `L` and `b` of `N` on a neighbourhood `U` pairing to
the unit section. `DCAG.SheafOfModules.bijective_smul_grpGerm_of_tensorPairing_eq_one` then says
that multiplication by the germ of `s` is bijective at *every* point of `U`, which is exactly the
stalk-basis condition. All the mathematics is therefore already in
`library/Preliminaries/ModulesOnSites/Sheaf/InvertibleRankOne/Converse.lean`, the converse
clause of Stacks 0B8M; what is added here is the passage from the ringed-space spelling of the
stalk to the scheme one. Both the germ maps (`DCAG.SheafOfModules.grpGerm_eq_germ`) and the
module structures agree by `rfl`: the module structure of
[Stacks, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB) is Mathlib's.

## Main results

* `DCAG.Divisors.isTrivializedNear_of_isInvertible` — an invertible module is trivialized near
  every point.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 02OZ](https://stacks.math.columbia.edu/tag/02OZ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
  DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.SheafOfModules

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (L : X.Modules)

/-- **An invertible `𝒪_X`-module is trivialized near every point.** This is the stalkwise form of
the converse clause of Stacks 0B8M, and it discharges the `DCAG.Divisors.IsTrivializedNear`
hypothesis of the order-of-vanishing calculus for an invertible module.

No Stacks attribute is attached: Tag 0B8M is the equivalence of invertibility with finite local
freeness of rank one together with the failure of its converse for general ringed spaces, and
this is a consequence of one direction of it, not the tag. -/
theorem isTrivializedNear_of_isInvertible
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : X) :
    IsTrivializedNear L x := by
  have hinv : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
    IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.toRingedSpace.presheaf)
    (hO := (structureSheafRing X.toRingedSpace).property) L).mp hinv
  obtain ⟨U, hxU, s, b, hsb⟩ := exists_tensorPairing_eq_one_nhds ψ x
  refine ⟨U, hxU, s, fun y hyU => ?_⟩
  have h := bijective_smul_grpGerm_of_tensorPairing_eq_one hsb y hyU
  exact h

end DCAG.Divisors

end
