/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Basic

/-!
# Schemes over the rational numbers

A scheme is over `ℚ` as an algebraic space if and only if it has a morphism to $\operatorname{Spec}
\mathbb{Q}$.

## Main results

* `DCAG.AlgebraicSpace.isOverRat_yonedaSpace_iff`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Section 2 and
  Definition 9.9.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A scheme, seen as an algebraic space, is over `ℚ` in the sense of
`DCAG.AlgebraicSpace.IsOverRat` if and only if it has a morphism to the spectrum of `ℚ`, the
condition in `AlgebraicGeometry.IsExcellentOverRat`. -/
theorem isOverRat_yonedaSpace_iff {T : BigFppfOver B S hS} :
    IsOverRat (yonedaSpace B S hS T) ↔
      Nonempty ((BigFppfOver.toScheme B S hS).obj T ⟶ Spec (.of (ULift.{u} ℚ))) := by
  refine ⟨fun h ↦ h.nonempty_hom (𝟙 _), fun ⟨q⟩ U a _ n hn ↦ ?_⟩
  let g := (BigFppfOver.toScheme B S hS).map (yoneda.preimage a.hom) ≫ q
  let φ : ℚ →+* Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    (g.appTop.hom.comp (Scheme.ΓSpecIso (.of (ULift.{u} ℚ))).inv.hom).comp
      ULift.ringEquiv.symm.toRingHom
  exact map_natCast φ n ▸ (Nat.cast_ne_zero.2 hn.ne').isUnit.map φ

end DCAG.AlgebraicSpace
