/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistInvertibleOverBase/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Polynomial
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage

/-!
# `𝒪(1)` on `ℙⁿ_S` is invertible, over an arbitrary base scheme

The sheaf `𝒪(1)` on `ℙⁿ_S` is invertible for every scheme `S` ([Stacks, Tag 01MN]). For an
invertible module `M` on `X` and a morphism `i : X ⟶ ℙⁿ_S`, an epimorphism between `M` and `i^*
𝒪(1)`, in either direction, is an isomorphism.

## Main results

* `DCAG.TwistInvertibleOverBase.isInvertible_twistingSheafAtUniverse` and
  `DCAG.TwistInvertibleOverBase.isInvertibleModule_twistingSheafAtUniverse`: `𝒪(1)` on the integral
  model `ℙⁿ_ℤ` is invertible.
* `DCAG.TwistInvertibleOverBase.isInvertibleModule_projectiveSpaceTwistingSheaf`: `𝒪(1)` on `ℙⁿ_S`
  is invertible, for every scheme `S` and every `n`.
* `DCAG.TwistInvertibleOverBase.isInvertibleModule_pullback_projectiveSpaceTwistingSheaf`: `i^*
  𝒪(1)` is invertible, for every morphism `i : X ⟶ ℙⁿ_S`.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.TwistInvertibleOverBase

/-! ### The absolute case -/

/-- `𝒪(1)` on the integral model `ℙⁿ_ℤ` is invertible, in the sense of
`DCAG.SheafOfModules.IsInvertible`. See also [EGA, II 2.6.1], [EGA, II 3.2.5]. -/
theorem isInvertible_twistingSheafAtUniverse (n : ℕ) :
    DCAG.SheafOfModules.IsInvertible (projectiveSpaceAtUniverse.{u} n).presheaf
      (projectiveSpaceAtUniverse.{u} n).ringCatSheaf.2 (twistingSheafAtUniverse.{u} n) := by
  let : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  exact DCAG.AlgebraicGeometry.TwistFlatness.isInvertible_twistingSheaf_of_adjoin_degree_one _
    (DCAG.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
      (Fin (n + 1)) (ULift.{u} ℤ)) 1

/-- `𝒪(1)` on `ℙⁿ_ℤ` is invertible, in the sense of `DCAG.Ample.IsInvertibleModule`. -/
instance isInvertibleModule_twistingSheafAtUniverse (n : ℕ) :
    DCAG.Ample.IsInvertibleModule (projectiveSpaceAtUniverse.{u} n)
      (twistingSheafAtUniverse.{u} n) :=
  isInvertible_twistingSheafAtUniverse n

/-! ### The relative case -/

/-- `𝒪(1)` on `ℙⁿ_S` is invertible, for every scheme `S` and every `n`. -/
instance isInvertibleModule_projectiveSpaceTwistingSheaf (n : ℕ) (S : Scheme.{u}) :
    DCAG.Ample.IsInvertibleModule (projectiveSpaceOver n S)
      (projectiveSpaceTwistingSheaf n S) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback
    (projectiveSpaceOver.toIntegralAtUniverse n S) (twistingSheafAtUniverse.{u} n)

/-- `i^* 𝒪(1)` is invertible, for every morphism `i : X ⟶ ℙⁿ_S`. -/
instance isInvertibleModule_pullback_projectiveSpaceTwistingSheaf {X S : Scheme.{u}} (n : ℕ)
    (i : X ⟶ projectiveSpaceOver n S) :
    DCAG.Ample.IsInvertibleModule X
      ((Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n S)) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback i (projectiveSpaceTwistingSheaf n S)

end DCAG.TwistInvertibleOverBase
