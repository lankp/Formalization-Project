/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/PushforwardAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge

/-!
# The direct image of a sheaf of graded algebras along a morphism of schemes

For a morphism of schemes `p : X ⟶ S` and a sheaf `A` of graded `𝒪_X`-algebras, this file
constructs the direct image `p_*A` as a sheaf of graded `𝒪_S`-algebras, with homogeneous pieces
the direct images `p_*(A_n)`.

## Main definitions

* `DCAG.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardMul`: the multiplication of
  `p_*A`, as an `𝒪_S`-bilinear map of the direct images.
* `DCAG.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardOne`: the unit of `p_*A`.
* `DCAG.AlgebraicGeometry.PushforwardGradedAlgebra.pushforwardGradedAlgebra`: `p_*A` as a
  `SheafOfModules.GradedAlgebra S.ringCatSheaf`.

## Main results

* `isCommutative_pushforwardGradedAlgebra` and
  `vanishesInNegativeDegrees_pushforwardGradedAlgebra`: commutativity and concentration in
  nonnegative degrees are inherited by the direct image.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra

namespace DCAG.AlgebraicGeometry.PushforwardGradedAlgebra

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

universe u

variable {X S : Scheme.{u}} (p : X ⟶ S)
  (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)

/-! ### The multiplication and the unit of the direct image -/

/-- **The multiplication of `p_*A`**: over an open `U` of `S` it is the multiplication of `A`
over `p ⁻¹ᵁ U`. -/
def pushforwardMul (i j : ℤ) :
    SheafOfModules.BilinearMap.{u, u, u, u, u}
      ((Scheme.Modules.pushforward p).obj (A.piece i))
      ((Scheme.Modules.pushforward p).obj (A.piece j))
      ((Scheme.Modules.pushforward p).obj (A.piece (i + j))) where
  app U := (A.mul i j).app (op (p ⁻¹ᵁ U.unop))
  map_smul_left U _ x y := (A.mul i j).map_smul_left (op (p ⁻¹ᵁ U.unop)) _ x y
  map_smul_right U _ x y := (A.mul i j).map_smul_right (op (p ⁻¹ᵁ U.unop)) _ x y
  naturality f x y := (A.mul i j).naturality ((Opens.map p.base).op.map f) x y

/-- **The unit of `p_*A`**: the unit of `A`, read over the inverse images of the opens of `S`. -/
def pushforwardOne :
    ((Scheme.Modules.pushforward p).obj (A.piece 0)).sections :=
  PresheafOfModules.sectionsMk (fun U ↦ A.one.eval (op (p ⁻¹ᵁ U.unop)))
    (fun {_ _} f ↦ PresheafOfModules.sections_property A.one ((Opens.map p.base).op.map f))

/-! ### The direct image as a sheaf of graded algebras -/

/-- **The direct image `p_*A` of a sheaf of graded algebras along a morphism of schemes**, with
homogeneous pieces the direct images `p_*(A_n)`. -/
def pushforwardGradedAlgebra : SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf where
  piece n := (Scheme.Modules.pushforward p).obj (A.piece n)
  mul i j := pushforwardMul p A i j
  one := pushforwardOne p A
  mul_assoc i j k U x y z := A.mul_assoc i j k (op (p ⁻¹ᵁ U.unop)) x y z
  one_mul i U x := A.one_mul i (op (p ⁻¹ᵁ U.unop)) x
  mul_one i U x := A.mul_one i (op (p ⁻¹ᵁ U.unop)) x

/-! ### Commutativity and concentration in nonnegative degrees -/

/-- **Commutativity is inherited by the direct image.** -/
theorem isCommutative_pushforwardGradedAlgebra (hcomm : IsCommutative A) :
    IsCommutative (pushforwardGradedAlgebra p A) :=
  fun i j U a b ↦ hcomm i j (op (p ⁻¹ᵁ U.unop)) a b

end DCAG.AlgebraicGeometry.PushforwardGradedAlgebra

end
