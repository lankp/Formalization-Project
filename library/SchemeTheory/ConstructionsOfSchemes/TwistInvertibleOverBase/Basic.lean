/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistInvertibleOverBase/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Polynomial
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# `𝒪(1)` on `ℙⁿ_S` is invertible, over an arbitrary base scheme

The hyperplane sheaf `𝒪(1)` of [Stacks, Tag 01MN] on relative projective space `ℙⁿ_S` is an
invertible `𝒪_{ℙⁿ_S}`-module, with no hypothesis on `S` or on `n`.

The integral model `AlgebraicGeometry.projectiveSpaceAtUniverse n` is `Proj` of a polynomial ring
graded by total degree, which is generated in degree one over its degree-zero part, so every
`𝒪(d)` on it is invertible by
`DCAG.AlgebraicGeometry.TwistFlatness.isInvertible_twistingSheaf_of_adjoin_degree_one`. The
relative sheaf `DCAG.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf` is defined as the
pullback of the integral model's `𝒪(1)` along `ℙⁿ_S ⟶ ℙⁿ_ℤ`, and invertibility is preserved by
pullback ([Stacks, Tag 0B8L], `DCAG.InvertiblePullback.isInvertibleModule_pullback`). For
`S = Spec R` and the `DCAG.AlgebraicGeometry.ProjTwistFunctor.projectiveTwistingSheaf` spelling
the same statement is
`DCAG.AlgebraicGeometry.TwistFlatness.isInvertible_projectiveTwistingSheaf`.

Since an epimorphism between invertible sheaves of modules on a scheme is an isomorphism
(`DCAG.AlgebraicGeometry.ProjTwistMono.isIso_of_epi_of_isInvertible`), it follows that for an
invertible `M` on `X` and any `i : X ⟶ ℙⁿ_S`, an epimorphism between `M` and `i^* 𝒪(1)`, in
either direction, gives an isomorphism `M ≅ i^* 𝒪(1)`: the shape of the conclusion of the twist
half of [Stacks, Tag 01NE] (`DCAG.AmpleImmersionReduction.TwistPullback`).

## Main results

* `DCAG.TwistInvertibleOverBase.isInvertible_twistingSheafAtUniverse` and
  `DCAG.TwistInvertibleOverBase.isInvertibleModule_twistingSheafAtUniverse`: `𝒪(1)` on the
  integral model `ℙⁿ_ℤ` is invertible.
* `DCAG.TwistInvertibleOverBase.isInvertibleModule_projectiveSpaceTwistingSheaf`: **`𝒪(1)` on
  `ℙⁿ_S` is invertible**, for every scheme `S`. An instance.
* `DCAG.TwistInvertibleOverBase.isInvertibleModule_pullback_projectiveSpaceTwistingSheaf`:
  `i^* 𝒪(1)` is invertible for every `i : X ⟶ ℙⁿ_S`.

## Implementation notes

No Stacks tag attribute is attached: nothing below is one of the assertions of Tag 01NE, which is
a representability statement, and Tag 01MN is the definition of the twisting sheaf.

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

/-- **`𝒪(1)` on the integral model `ℙⁿ_ℤ` is invertible**, in the sense of
`DCAG.SheafOfModules.IsInvertible`.

`AlgebraicGeometry.projectiveSpaceAtUniverse n` is `Proj` of the polynomial ring in `n + 1`
variables graded by total degree, which is generated in degree one over its degree-zero part. -/
@[ega "II 2.6.1" "special case", ega "II 3.2.5" "special case"]
theorem isInvertible_twistingSheafAtUniverse (n : ℕ) :
    DCAG.SheafOfModules.IsInvertible (projectiveSpaceAtUniverse.{u} n).presheaf
      (projectiveSpaceAtUniverse.{u} n).ringCatSheaf.2 (twistingSheafAtUniverse.{u} n) := by
  let : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  exact DCAG.AlgebraicGeometry.TwistFlatness.isInvertible_twistingSheaf_of_adjoin_degree_one _
    (DCAG.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
      (Fin (n + 1)) (ULift.{u} ℤ)) 1

/-- **`𝒪(1)` on `ℙⁿ_ℤ` is invertible**, in the sense of `DCAG.Ample.IsInvertibleModule`. -/
instance isInvertibleModule_twistingSheafAtUniverse (n : ℕ) :
    DCAG.Ample.IsInvertibleModule (projectiveSpaceAtUniverse.{u} n)
      (twistingSheafAtUniverse.{u} n) :=
  (DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mp
    (isInvertible_twistingSheafAtUniverse n)

/-! ### The relative case -/

/-- **`𝒪(1)` on `ℙⁿ_S` is invertible**, for every scheme `S` and every `n`.

The relative hyperplane sheaf is by definition the pullback of the integral model's along
`ℙⁿ_S ⟶ ℙⁿ_ℤ`, so this is the absolute case together with [Stacks, Tag 0B8L]. -/
instance isInvertibleModule_projectiveSpaceTwistingSheaf (n : ℕ) (S : Scheme.{u}) :
    DCAG.Ample.IsInvertibleModule (projectiveSpaceOver n S)
      (projectiveSpaceTwistingSheaf n S) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback
    (projectiveSpaceOver.toIntegralAtUniverse n S) (twistingSheafAtUniverse.{u} n)

/-- **`i^* 𝒪(1)` is invertible, for every morphism `i : X ⟶ ℙⁿ_S`.** -/
instance isInvertibleModule_pullback_projectiveSpaceTwistingSheaf {X S : Scheme.{u}} (n : ℕ)
    (i : X ⟶ projectiveSpaceOver n S) :
    DCAG.Ample.IsInvertibleModule X
      ((Scheme.Modules.pullback i).obj (projectiveSpaceTwistingSheaf n S)) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback i (projectiveSpaceTwistingSheaf n S)

end DCAG.TwistInvertibleOverBase

end
