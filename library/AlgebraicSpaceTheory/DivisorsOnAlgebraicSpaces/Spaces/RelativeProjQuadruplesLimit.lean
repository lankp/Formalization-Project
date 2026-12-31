/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjQuadruplesLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesFunctor
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesRestrict

/-!
# The functor of quadruples on all schemes

For a scheme `T`, an element of the limit of the sets `F(W)` over the quasi-compact schemes `W` over
`T` is a point of `X` together with compatible quadruples on all such `W` (Stacks 084A).

## Main definitions

* `AlgebraicGeometry.Space.GradedAlgebraRestriction.LimPoint`: the elements of the limit.
* `AlgebraicGeometry.Space.GradedAlgebraRestriction.limFunctor`: the functor of these elements.

## References

* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace AlgebraicGeometry.Space

namespace GradedAlgebraRestriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {r : GradedAlgebraPoints B S hS X} (ρ : GradedAlgebraRestriction r)

/-- A point of `X` with values in `T`, and for each `w : W ⟶ T` with `W` quasi-compact an element of
`F(W)` over its restriction to `W`, compatible with restriction. -/
structure LimPoint (T : BigFppfOver B S hS) where
  /-- The point of `X`. -/
  point : yoneda.obj T ⟶ X
  /-- The value at `w : W ⟶ T`. -/
  val (W : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (w : W ⟶ T) : GradedAlgebraPoints.F.fibre r W (yoneda.map w ≫ point)
  /-- The values are compatible with restriction. -/
  compat (W W' : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
    (hW' : CompactSpace ((BigFppfOver.toScheme B S hS).obj W')) (h : W' ⟶ W) (w : W ⟶ T) :
    ρ.fibreRestrict h (yoneda.map w ≫ point) (yoneda.map (h ≫ w) ≫ point) rfl (val W hW w) =
      val W' hW' (h ≫ w)

namespace LimPoint

variable {ρ}

/-- Two elements of the limit are equal if they have the same point of `X` and the same values. -/
theorem ext' {T : BigFppfOver B S hS} {ξ η : LimPoint ρ T} (hp : ξ.point = η.point)
    (hv : ∀ (W : BigFppfOver B S hS) (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W))
      (w : W ⟶ T), HEq (ξ.val W hW w) (η.val W hW w)) : ξ = η := by
  obtain ⟨p, v, c⟩ := ξ
  obtain ⟨p', v', c'⟩ := η
  obtain rfl : p = p' := hp
  obtain rfl : v = v' := funext fun W ↦ funext fun hW ↦ funext fun w ↦ eq_of_heq (hv W hW w)
  rfl

/-- The restriction of an element of the limit along `τ : T' ⟶ T`. -/
def restrict {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (ξ : LimPoint ρ T) : LimPoint ρ T' where
  point := yoneda.map τ ≫ ξ.point
  val W hW w := ξ.val W hW (w ≫ τ)
  compat W W' hW hW' h w := ξ.compat W W' hW hW' h (w ≫ τ)

/-- The point of the restriction is the restriction of the point. -/
@[simp] theorem restrict_point {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) (ξ : LimPoint ρ T) :
    (ξ.restrict τ).point = yoneda.map τ ≫ ξ.point := rfl

end LimPoint

/-- **Stacks 084A.**  The functor that maps `T` to the limit of the sets `F(W)` over the
quasi-compact `W ⟶ T`. -/
def limFunctor : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1) where
  obj T := LimPoint ρ T.unop
  map τ := TypeCat.ofHom (LimPoint.restrict τ.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The value of `limFunctor` at `T`. -/
@[simp] theorem limFunctor_obj (T : (BigFppfOver B S hS)ᵒᵖ) :
    ρ.limFunctor.obj T = LimPoint ρ T.unop := rfl

/-- The functor `limFunctor` maps `τ` to the restriction along `τ`. -/
@[simp] theorem limFunctor_map {T T' : (BigFppfOver B S hS)ᵒᵖ} (τ : T ⟶ T')
    (ξ : LimPoint ρ T.unop) : ρ.limFunctor.map τ ξ = ξ.restrict τ.unop := rfl

end GradedAlgebraRestriction

end AlgebraicGeometry.Space

end
