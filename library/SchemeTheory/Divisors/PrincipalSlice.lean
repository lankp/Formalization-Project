/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/PrincipalSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.Divisors.EffectiveCartier

/-!
# The closed subscheme cut out by one global section

Let `Y` be a scheme and `a ∈ Γ(Y, ⊤)` a global section. The closed subscheme `V(a)` is
represented by `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})`, and this
file computes the two elementary invariants of that ideal sheaf data: the ideal it cuts out on
an arbitrary affine open, and its support.

The intended consumer is a *principal slice* of a morphism `f : X ⟶ S` through a point: an
affine open `U ∋ x`, a section `a ∈ Γ(X, U)` whose germ at `x` is a prescribed element `h` of
the maximal ideal of `𝒪_{X,x}`, and the subscheme of `U` cut out by `a`. Tags 056Y and 057C
both ask for such a slice, with the further requirements that it be an effective Cartier
divisor and that it be flat, respectively smooth, over `S`.

## Main results

* `DCAG.Divisors.exists_isAffineOpen_germ_eq`: every element of a stalk is the germ of a
  section on some *affine* open neighbourhood.

## Implementation notes

The support computation is stated with `IsUnit` of the germ rather than with membership in the
maximal ideal of the stalk, because `AlgebraicGeometry.Scheme.mem_basicOpen` is phrased that
way and the two are interchanged by `IsLocalRing.mem_maximalIdeal`.

The slice lives on `U.toScheme`, whose global sections are `Γ(X, U)` only up to the
isomorphism `AlgebraicGeometry.Scheme.Opens.topIso`. Every statement below therefore applies
`U.topIso.inv` to the section of `X`, matching the companion statements; the transport of the
support computation across that isomorphism is
`DCAG.Divisors.mem_support_ofIdealTop_span_topIso_inv_iff`, which goes through the image
formula `AlgebraicGeometry.Scheme.Opens.ι_image_basicOpen_topIso_inv` rather than through the
stalk isomorphism.

Neither the effective Cartier condition nor smoothness of the slice is proved here. Both are
genuinely missing from the repository: the first needs the nonzerodivisor criterion of Tag
01WS, whose two directions pass through the descent step recorded as unproved in
`library/Preliminaries/SheavesOfModules/InvertibleLocallyFree/Basic.lean`, and the second needs the
conormal exact sequence of Tag 01UZ together with the generator criterion of Tag 01V9.

## References

* [Stacks Project, Tag 057C](https://stacks.math.columbia.edu/tag/057C)
* [Stacks Project, Tag 056Y](https://stacks.math.columbia.edu/tag/056Y)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.Divisors

/-- Every element of a stalk is the germ of a section on an affine open neighbourhood: a
representative on an arbitrary open restricts to one on an affine open of the basis. -/
theorem exists_isAffineOpen_germ_eq {X : Scheme.{u}} (x : X) (h : X.presheaf.stalk x) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hxU : x ∈ U) (a : Γ(X, U)),
      (X.presheaf.germ U x hxU).hom a = h := by
  obtain ⟨W, hxW, s, hs⟩ := X.presheaf.exists_germ_eq h
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.2
  exact ⟨V, hV, hxV, (X.presheaf.map (homOfLE (show V ≤ W from hVW)).op).hom s,
    (X.presheaf.germ_res_apply (homOfLE (show V ≤ W from hVW)) x hxV s).trans hs⟩

end DCAG.Divisors

end
