/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Quasi-affine morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsQuasiAffineHom`: quasi-affine morphisms.

## References

* [Stacks Project, Tag 03WL](https://stacks.math.columbia.edu/tag/03WL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A morphism of algebraic spaces is quasi-affine if its base change to each affine scheme is a
quasi-affine scheme. -/
@[stacks 03WL]
abbrev IsQuasiAffineHom (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  ∀ (Z : BigAffineFppf B S hS)
    (g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ Y),
    ∃ W : BigFppfOver B S hS,
      Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj W) ∧
        Nonempty (yoneda.obj W ≅ pullback g f)

end AlgebraicGeometry.Space

end
