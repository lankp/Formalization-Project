/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePullbackPart1/TensorPowerTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionRingGeometric.Basic
public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Tensor powers distribute over tensor products

`(A ⊗ B) ^⊗ ν ≅ A ^⊗ ν ⊗ B ^⊗ ν` for two invertible `𝒪_X`-modules and `ν ≥ 0`.

## Main definitions

* `DCAG.AmplePullbackPart1.natTensorPowCongr`: `A ≅ A'` implies `A ^⊗ n ≅ A' ^⊗ n`, for the
  `CategoryTheory.MonoidalCategory.tensorPow` powers of a monoidal category.
* `DCAG.AmplePullbackPart1.tensorMuIso`: the middle-four interchange
  `(A ⊗ B) ⊗ (K ⊗ N) ≅ (A ⊗ K) ⊗ (B ⊗ N)` of a braided monoidal category, as an isomorphism.
* `DCAG.AmplePullbackPart1.natTensorPowTensorIso`: `(A ⊗ B) ^⊗ n ≅ A ^⊗ n ⊗ B ^⊗ n` in a
  braided monoidal category.
* `DCAG.AmplePullbackPart1.tensorIsoTensorModules`: the monoidal tensor product of `X.Modules`
  is isomorphic to `DCAG.RelativeVeryAmple.tensorModules`.
* `DCAG.AmplePullbackPart1.natTensorPowIsoTensorPowModule`: the power
  `CategoryTheory.MonoidalCategory.tensorPow` and the integer power `DCAG.Ample.tensorPowModule`
  agree in nonnegative degree, as an isomorphism.
* `DCAG.AmplePullbackPart1.tensorPowModuleTensorIso`: `(A ⊗ B) ^⊗ ν ≅ A ^⊗ ν ⊗ B ^⊗ ν` with
  `DCAG.Ample.tensorPowModule` for the powers and `DCAG.RelativeVeryAmple.tensorModules` for
  the products.

## Main results

* `DCAG.AmplePullbackPart1.isInvertibleModule_tensorModules`: the tensor product
  `DCAG.RelativeVeryAmple.tensorModules X A B` of invertible `𝒪_X`-modules is invertible.

## Implementation notes

The isomorphism is built on `CategoryTheory.MonoidalCategory.tensorPow`, whose successor law holds
by `rfl`, in an arbitrary braided monoidal category, and is transported to
`DCAG.Ample.tensorPowModule` along the equality of the two powers in nonnegative degree. The
monoidal and braided structures on `X.Modules` are local instances.

## References

* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe v u

namespace DCAG.AmplePullbackPart1

/-! ### The categorical statement -/

section Categorical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- `A ≅ A'` implies `A ^⊗ n ≅ A' ^⊗ n`, for the natural-number tensor powers of a monoidal
category. By induction: the zeroth powers are both the monoidal unit, and the step tensors the
inductive hypothesis with the given isomorphism. -/
def natTensorPowCongr {A A' : C} (e : A ≅ A') :
    (n : ℕ) → tensorPow A n ≅ tensorPow A' n
  | 0 => Iso.refl _
  | n + 1 => natTensorPowCongr e n ⊗ᵢ e

variable [BraidedCategory C]

/-- The middle-four interchange `(A ⊗ B) ⊗ (K ⊗ N) ≅ (A ⊗ K) ⊗ (B ⊗ N)` of a braided monoidal
category, as an isomorphism with components `CategoryTheory.MonoidalCategory.tensorμ` and
`CategoryTheory.MonoidalCategory.tensorδ`. -/
def tensorMuIso (A B K N : C) : (A ⊗ B) ⊗ (K ⊗ N) ≅ (A ⊗ K) ⊗ (B ⊗ N) where
  hom := tensorμ A B K N
  inv := tensorδ A B K N

/-- **Tensor powers distribute over tensor products**: `(A ⊗ B) ^⊗ n ≅ A ^⊗ n ⊗ B ^⊗ n` in any
braided monoidal category. In degree zero it is the inverse of the left unitor; in degree `n + 1`
it tensors the isomorphism in degree `n` with `A ⊗ B` and then applies
`DCAG.AmplePullbackPart1.tensorMuIso`. -/
def natTensorPowTensorIso (A B : C) :
    (n : ℕ) → tensorPow (A ⊗ B) n ≅ tensorPow A n ⊗ tensorPow B n
  | 0 => (λ_ (𝟙_ C)).symm
  | n + 1 =>
      (natTensorPowTensorIso A B n ⊗ᵢ Iso.refl (A ⊗ B)) ≪≫ tensorMuIso _ _ _ _

end Categorical

/-! ### On a scheme -/

section Scheme

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable (X : Scheme.{u}) (A B : X.Modules)

/-- The monoidal tensor product of `X.Modules` is isomorphic to
`DCAG.RelativeVeryAmple.tensorModules`: this is `AlgebraicGeometry.SheafOfModules.tensorIso` at
the scheme-level monoidal instance. -/
def tensorIsoTensorModules : (A ⊗ B : X.Modules) ≅ DCAG.RelativeVeryAmple.tensorModules X A B :=
  AlgebraicGeometry.SheafOfModules.tensorIso X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) A B

/-- The tensor product `DCAG.RelativeVeryAmple.tensorModules X A B` of invertible
`𝒪_X`-modules is invertible. -/
instance isInvertibleModule_tensorModules [IsInvertibleModule X A] [IsInvertibleModule X B] :
    IsInvertibleModule X (DCAG.RelativeVeryAmple.tensorModules X A B) :=
  letI : IsInvertibleModule X (A ⊗ B) :=
    AlgebraicGeometry.SheafOfModules.isInvertible_tensor X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) A B
  DCAG.SheafOfModules.Invertible.isInvertible_of_iso _ _ (tensorIsoTensorModules X A B)

variable [IsInvertibleModule X A] [IsInvertibleModule X B]

/-- The tensor power `natTensorPow A n` and the integer tensor power `tensorPowModule X A n` agree
in nonnegative degree, as an isomorphism: the `eqToIso` of the equality
`DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow`. -/
def natTensorPowIsoTensorPowModule (n : ℕ) :
    (tensorPow A n : X.Modules) ≅ tensorPowModule X A (n : ℤ) :=
  eqToIso (DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) A n)

/-- `(A ⊗ B) ^⊗ ν ≅ A ^⊗ ν ⊗ B ^⊗ ν` for `ν ≥ 0`, where the powers are
`DCAG.Ample.tensorPowModule` and the products are `DCAG.RelativeVeryAmple.tensorModules`: the
isomorphism `DCAG.AmplePullbackPart1.natTensorPowTensorIso` conjugated by
`DCAG.AmplePullbackPart1.natTensorPowIsoTensorPowModule` and
`DCAG.AmplePullbackPart1.tensorIsoTensorModules`. -/
def tensorPowModuleTensorIso (ν : ℕ) :
    tensorPowModule X (DCAG.RelativeVeryAmple.tensorModules X A B) (ν : ℤ) ≅
      DCAG.RelativeVeryAmple.tensorModules X (tensorPowModule X A (ν : ℤ))
        (tensorPowModule X B (ν : ℤ)) :=
  (natTensorPowIsoTensorPowModule X (DCAG.RelativeVeryAmple.tensorModules X A B) ν).symm ≪≫
    natTensorPowCongr (tensorIsoTensorModules X A B).symm ν ≪≫
    natTensorPowTensorIso A B ν ≪≫
    (natTensorPowIsoTensorPowModule X A ν ⊗ᵢ natTensorPowIsoTensorPowModule X B ν) ≪≫
    tensorIsoTensorModules X (tensorPowModule X A (ν : ℤ)) (tensorPowModule X B (ν : ℤ))

end Scheme

end DCAG.AmplePullbackPart1

end
