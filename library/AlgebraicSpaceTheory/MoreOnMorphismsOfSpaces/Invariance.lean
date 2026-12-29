/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Gorenstein/Invariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.CohenMacaulay.Invariance

/-!
# Invariance of Gorensteinness under isomorphism

Gorensteinness of a morphism of algebraic spaces at a point of its source (Tag 0E14) is unchanged
when the source and the target of the morphism are replaced by isomorphic presheaves. Both of its
conjuncts — flatness at the point and the fibre local ring condition of Tag 0E13 — are
pointed-chart conditions of Tag 04RE, and those are invariant under such replacements.

## Main results

* `AlgebraicGeometry.Space.isGorensteinAt_iso_iff`: invariance of Gorensteinness at a point.

## Implementation notes

This is `AlgebraicGeometry.Space.holdsOnEveryEtaleChartAtPoint_iso_iff` applied to both
conjuncts, exactly as `AlgebraicGeometry.Space.isCohenMacaulayAt_iso_iff` in the Cohen–Macaulay
case.

## References

* [Stacks Project, Tag 0E14](https://stacks.math.columbia.edu/tag/0E14)
* [Stacks Project, Tag 04RE](https://stacks.math.columbia.edu/tag/04RE)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G K K' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Gorensteinness at a point is invariant under isomorphisms of the source and of the target of
the morphism: both of its conjuncts are pointed-chart conditions. -/
theorem isGorensteinAt_iso_iff (e : F ≅ G) (eK : K ≅ K') (f : F ⟶ K) (g : G ⟶ K')
    (hcomm : e.hom ≫ g = f ≫ eK.hom) (x : points B S hS F) :
    IsGorensteinAt B S hS f x ↔ IsGorensteinAt B S hS g (pointsMap B S hS F e.hom x) :=
  and_congr (holdsOnEveryEtaleChartAtPoint_iso_iff B S hS _ e eK f g hcomm x)
    (holdsOnEveryEtaleChartAtPoint_iso_iff B S hS _ e eK f g hcomm x)

end AlgebraicGeometry.Space

end
