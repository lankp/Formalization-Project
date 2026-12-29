/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.EtaleSplitQuasiFiniteReduction

/-!
# Schemes of finite type over a scheme of the site

A scheme proper over a scheme of the big fppf site is isomorphic to a scheme of the site, and so is
a Noetherian scheme étale over it.  Hence a property of schemes of the site that asks for such a
scheme does not depend on the choice of the site.

## Main results

* `AlgebraicGeometry.Space.exists_siteObject_iso_of_isProper`: proper schemes.
* `AlgebraicGeometry.Space.exists_siteObject_iso_of_etale`: Noetherian étale schemes.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 000R.

## Tags

big fppf site, proper morphism, étale morphism
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T : BigFppfOver B S hS}
  {V : Scheme.{u}}

/-- A scheme `V` proper over a scheme `T` of the site is isomorphic over `T` to a scheme of the
site.  The size of `V` is bounded by that of `T` ([Stacks, Tag 000R]). -/
theorem exists_siteObject_iso_of_isProper (f : V ⟶ (BigFppfOver.toScheme B S hS).obj T)
    [IsProper f] :
    ∃ (V' : BigFppfOver B S hS) (h : V' ⟶ T) (e : (BigFppfOver.toScheme B S hS).obj V' ≅ V),
      (BigFppfOver.toScheme B S hS).map h = e.hom ≫ f :=
  exists_siteObject_toScheme_map_eq B S hS
    (contains_of_locallyOfFiniteType_of_quasiCompact B S hS f) f

/-- A Noetherian scheme `V` étale over a scheme `T` of the site is isomorphic over `T` to a scheme
of the site.  The size of `V` is bounded by that of `T` ([Stacks, Tag 000R]). -/
theorem exists_siteObject_iso_of_etale (f : V ⟶ (BigFppfOver.toScheme B S hS).obj T) [Etale f]
    [AlgebraicGeometry.IsNoetherian V] :
    ∃ (V' : BigFppfOver B S hS) (h : V' ⟶ T) (e : (BigFppfOver.toScheme B S hS).obj V' ≅ V),
      (BigFppfOver.toScheme B S hS).map h = e.hom ≫ f :=
  exists_siteObject_toScheme_map_eq B S hS
    (contains_of_locallyOfFiniteType_of_quasiCompact B S hS f) f

end AlgebraicGeometry.Space
