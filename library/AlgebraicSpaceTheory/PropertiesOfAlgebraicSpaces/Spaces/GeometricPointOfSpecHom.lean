/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricPointOfSpecHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints

/-!
# Geometric points of a representable algebraic space

## Main definitions

* `AlgebraicGeometry.Space.geometricPointOfSpecHom`: the geometric point of a morphism
  $\operatorname{Spec}\Omega \to U$ for an algebraically closed field $\Omega$.

## References

* [Stacks Project, Tag 0486](https://stacks.math.columbia.edu/tag/0486)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The geometric point of a scheme $U$, as an algebraic space, defined by a morphism $\sigma \colon
\operatorname{Spec}\Omega \to U$ over $S$ for an algebraically closed field $\Omega$ ([Stacks, Tag
0486] (1)). -/
@[stacks 0486 "part (1): a geometric point of a representable algebraic space"]
def geometricPointOfSpecHom (U : BigFppfOver B S hS) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (hΩ : B.Contains (Spec (.of Ω))) (tb : Spec (.of Ω) ⟶ S)
    (σ : Spec (.of Ω) ⟶ (BigFppfOver.toScheme B S hS).obj U)
    (hσ : σ ≫ B.inclusion.map U.hom = tb) :
    GeometricPoint B S hS (yoneda.obj U) :=
  ⟨{ carrier := Ω
     contained := hΩ
     toBase := tb
     value := Over.homMk (ObjectProperty.homMk σ) (ObjectProperty.hom_ext _ hσ) }, inferInstance⟩

end AlgebraicGeometry.Space
