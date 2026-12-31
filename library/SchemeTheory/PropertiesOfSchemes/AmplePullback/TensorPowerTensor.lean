/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePullbackPart1/TensorPowerTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.SectionRingGeometric.Basic

/-!
# Tensor powers of a tensor product

## Main definitions

* `DCAG.AmplePullbackPart1.natTensorPowTensorIso`: `(A ⊗ B)^⊗ n ≅ A^⊗ n ⊗ B^⊗ n` in a braided
  monoidal category
* `DCAG.AmplePullbackPart1.tensorIsoTensorModules`: the monoidal tensor product on `X.Modules` is
  `DCAG.RelativeVeryAmple.tensorModules`.
* `DCAG.AmplePullbackPart1.natTensorPowIsoTensorPowModule`: the natural and the integer tensor
  powers agree.
* `DCAG.AmplePullbackPart1.tensorPowModuleTensorIso`: `(A ⊗ B)^⊗ ν ≅ A^⊗ ν ⊗ B^⊗ ν` for invertible
  modules on a scheme and `ν ≥ 0`

## Main results

* `DCAG.AmplePullbackPart1.isInvertibleModule_tensorModules`: the tensor product of invertible
  modules is invertible.

## References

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

/-- An isomorphism `A ≅ A'` induces `A^⊗ n ≅ A'^⊗ n`. -/
def natTensorPowCongr {A A' : C} (e : A ≅ A') :
    (n : ℕ) → tensorPow A n ≅ tensorPow A' n
  | 0 => Iso.refl _
  | n + 1 => natTensorPowCongr e n ⊗ᵢ e

variable [BraidedCategory C]

/-- The isomorphism `(A ⊗ B) ⊗ (K ⊗ N) ≅ (A ⊗ K) ⊗ (B ⊗ N)` in a braided monoidal category. -/
def tensorMuIso (A B K N : C) : (A ⊗ B) ⊗ (K ⊗ N) ≅ (A ⊗ K) ⊗ (B ⊗ N) where
  hom := tensorμ A B K N
  inv := tensorδ A B K N

/-- The isomorphism `(A ⊗ B)^⊗ n ≅ A^⊗ n ⊗ B^⊗ n` in a braided monoidal category. -/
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

/-- The monoidal tensor product of modules on a scheme is `DCAG.RelativeVeryAmple.tensorModules`. -/
def tensorIsoTensorModules : (A ⊗ B : X.Modules) ≅ DCAG.RelativeVeryAmple.tensorModules X A B :=
  AlgebraicGeometry.SheafOfModules.tensorIso X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) A B

/-- The tensor product of invertible modules on a scheme is invertible. -/
instance isInvertibleModule_tensorModules [IsInvertibleModule X A] [IsInvertibleModule X B] :
    IsInvertibleModule X (DCAG.RelativeVeryAmple.tensorModules X A B) :=
  letI : IsInvertibleModule X (A ⊗ B) :=
    AlgebraicGeometry.SheafOfModules.isInvertible_tensor X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) A B
  DCAG.SheafOfModules.isInvertible_of_iso _ _ (tensorIsoTensorModules X A B)

variable [IsInvertibleModule X A] [IsInvertibleModule X B]

/-- The natural tensor power `A^⊗ n` is the integer tensor power. -/
def natTensorPowIsoTensorPowModule (n : ℕ) :
    (tensorPow A n : X.Modules) ≅ tensorPowModule X A (n : ℤ) :=
  eqToIso (DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) A n)

/-- The isomorphism `(A ⊗ B)^⊗ ν ≅ A^⊗ ν ⊗ B^⊗ ν` for invertible modules on a scheme and `ν ≥ 0`. -/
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
