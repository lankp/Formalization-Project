/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentPushforwardAffineGeometry.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition

/-!
# Morphisms of affine schemes are quasi-compact

A morphism of affine schemes is a quasi-compact morphism of algebraic spaces.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03HD](https://stacks.math.columbia.edu/tag/03HD)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of affine schemes is quasi-compact as a morphism of algebraic spaces. -/
theorem isQuasiCompact_yoneda_of_isAffine {W V : BigFppfOver B S hS}
    (a : yoneda.obj W ⟶ yoneda.obj V)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W))
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) :
    IsQuasiCompact B S hS a := by
  obtain ⟨q, rfl⟩ := (yoneda (C := BigFppfOver B S hS)).map_surjective a
  exact isQuasiCompact_of_presheaf_quasiCompact B S hS
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u}) q).2
      (have := hW; have := hV; inferInstance))

end AlgebraicGeometry.Space

end
