/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Reduced.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms

/-!
# Étale charts of reduced and normal algebraic spaces

An algebraic space is reduced (normal) if and only if every scheme étale over it is reduced
(normal).

## Main results

* `DCAG.AlgebraicSpace.isReducedSpace_iff_forall_etale`,
  `DCAG.AlgebraicSpace.isNormalSpace_iff_forall_etale`: the property can be tested on every
  étale morphism from a scheme.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Notation 8.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03E6, 03E7 and 03E8.

## Tags

algebraic space, reduced, normal
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An algebraic space is reduced if and only if every scheme étale over it is reduced
([Stacks, Tags 03E7 and 03E8]). -/
theorem isReducedSpace_iff_forall_etale (X : AlgebraicSpaces B S hS) :
    IsReducedSpace X ↔ ∀ (V : BigFppfOver B S hS) (g : yonedaSpace B S hS V ⟶ X),
      Space.IsEtale B S hS g.hom → IsReduced ((BigFppfOver.toScheme B S hS).obj V) :=
  (Space.exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} ↦ IsReduced T) X.2).trans
    ⟨fun h V g hg ↦ h V g.hom ((Space.isEtale_iff_presheaf_of_yoneda B S hS g.hom).1 hg),
      fun h V g hg ↦ h V ⟨g⟩ ((Space.isEtale_iff_presheaf_of_yoneda B S hS g).2 hg)⟩

/-- An algebraic space is normal if and only if every scheme étale over it is normal
([Stacks, Tags 03E7 and 03E8]). -/
theorem isNormalSpace_iff_forall_etale (X : AlgebraicSpaces B S hS) :
    IsNormalSpace X ↔ ∀ (V : BigFppfOver B S hS) (g : yonedaSpace B S hS V ⟶ X),
      Space.IsEtale B S hS g.hom →
        _root_.AlgebraicGeometry.IsNormal ((BigFppfOver.toScheme B S hS).obj V) :=
  (Space.isNormal_iff_forall_etale B S hS X.1 X.2).trans
    ⟨fun h V g hg ↦ h V g.hom ((Space.isEtale_iff_presheaf_of_yoneda B S hS g.hom).1 hg),
      fun h V g hg ↦ h V ⟨g⟩ ((Space.isEtale_iff_presheaf_of_yoneda B S hS g).2 hg)⟩

end DCAG.AlgebraicSpace
