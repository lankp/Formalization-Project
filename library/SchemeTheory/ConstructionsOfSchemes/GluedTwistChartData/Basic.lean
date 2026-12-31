/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GluedTwistChartData/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.PsiCompat.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne

/-!
# Graded algebras whose homogeneous parts are the glued twists

Let `A` be a quasi-coherent graded algebra over a scheme `S` and `B` a graded algebra on its
relative `Proj` whose homogeneous parts are isomorphic to the glued twists. Its restrictions to the
`Proj A(U)`, for `U` affine, are the twisting sheaves [Stacks, Tag 01NR].

## Main definitions

* `chartData`: the isomorphisms of the restrictions of `B` to the `Proj A(U)` with the twisting
  sheaves, for a graded algebra `B` whose homogeneous parts are the glued twists.
* `mk`: the twist datum of a graded algebra `B` whose homogeneous parts are the glued twists, for
  isomorphisms with the twisting sheaves compatible with products and maps `psi` from the
  homogeneous parts of `A` compatible with them.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.GluedTwistChartData

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-- The isomorphisms of the restrictions of `B` to the `Proj A(U)` with the twisting sheaves, for a
graded algebra `B` whose homogeneous parts are the glued twists. -/
def chartData
    (B : SchemeGradedAlgebra (relativeProj A).scheme)
    (e : ∀ n : ℤ, B.piece n ≅ gluedTwist A n) : ChartData A B :=
  RelativeProjTwistGlue.chartData B fun U hU n ↦
    (Scheme.Modules.restrictFunctor ((relativeProj A).chart U hU)).mapIso (e n) ≪≫
      VeryAmpleTwist.gluedChartIso A n U hU

/-- The twist datum of a graded algebra `B` whose homogeneous parts are the glued twists, for
isomorphisms with the twisting sheaves compatible with products and maps `psi` from the homogeneous
parts of `A` compatible with them. -/
def mk
    (B : SchemeGradedAlgebra (relativeProj A).scheme)
    (e : ∀ n : ℤ, B.piece n ≅ gluedTwist A n)
    (hD : IsGradedChartIso (chartData B e))
    (psi : ∀ n : ℕ, A.piece (n : ℤ) ⟶
      (Scheme.Modules.pushforward (relativeProj A).toBase).obj (B.piece (n : ℤ)))
    (hpsi : ProjTwistCompatibility.PsiChart (chartData B e) psi) : TwistData A :=
  ProjTwistCompatibility.mk B (chartData B e) hD psi hpsi

end DCAG.AlgebraicGeometry.GluedTwistChartData

end
