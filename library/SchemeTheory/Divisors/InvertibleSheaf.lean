/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/InvertibleSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.InvertibleQuotient.Basic
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
import Preliminaries.Tags.StacksAttribute

/-!
# The invertible sheaf of an effective Cartier divisor

Let `D` be an effective Cartier divisor on a scheme `X`. The sheaf `𝒪_X(-D)` is the ideal sheaf of
`D`, and `𝒪_X(D)` is its dual. It is invertible, and the inclusion of the ideal sheaf in `𝒪_X` is
its canonical section.

## Main definitions

* `DCAG.Divisors.negativeTwist`: the sheaf `𝒪_X(-D)`.
* `DCAG.Divisors.invertibleSheaf`: the sheaf `𝒪_X(D)`.
* `DCAG.Divisors.canonicalSection`: the canonical section of `𝒪_X(D)`.
* `DCAG.Divisors.invertibleSheafPairing`: the isomorphism `𝒪_X(D) ⊗ 𝒪_X(-D) ≅ 𝒪_X`.

## Main results

* `DCAG.Divisors.isInvertible_invertibleSheaf`

## References

* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction (structureSheafHom)

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D D' : X.IdealSheafData)

/-- The sheaf `𝒪_X(-D)`: the ideal sheaf of `D`. -/
@[stacks 01WX "(3): O_S(-D) = I_D"]
noncomputable abbrev negativeTwist : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
  DCAG.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom

/-- The inclusion of the ideal sheaf of `D` in the structure sheaf. -/
noncomputable abbrev idealInclusion :
    negativeTwist D ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace) :=
  kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (structureSheafHom D.subschemeι.toLRSHom.toShHom))

/-- The sheaf `𝒪_X(D)`: the dual of the ideal sheaf of `D`. -/
@[stacks 01WX "(1): O_S(D) = SheafHom(I_D, O_S)"]
noncomputable abbrev invertibleSheaf : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
  DCAG.SheafOfModules.dualSheaf X.sheaf.obj (structureSheafRing X.toRingedSpace).property
    (negativeTwist D)

section EffectiveCartier

variable [hD : IsEffectiveCartierDivisor D]

/-- The ideal sheaf of an effective Cartier divisor is invertible over the structure presheaf. -/
theorem stacksIsInvertible_negativeTwist :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property (negativeTwist D) :=
  hD

/-- The isomorphism `𝒪_X(D) ⊗ 𝒪_X(-D) ≅ 𝒪_X` given by evaluation. -/
noncomputable def invertibleSheafPairing :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.sheaf.obj,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
          ((structureSheafRing X.toRingedSpace).property)⟩).obj ((invertibleSheaf D))).obj
      ((negativeTwist D))) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.sheaf.obj
        (structureSheafRing X.toRingedSpace).property) :=
  have := stacksIsInvertible_negativeTwist D
  DCAG.SheafOfModules.Scheme.evaluationIso X (negativeTwist D)

/-- The isomorphism `𝒪_X(-D) ⊗ 𝒪_X(D) ≅ 𝒪_X` given by evaluation. -/
noncomputable def invertibleSheafPairing' :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.sheaf.obj,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
          ((structureSheafRing X.toRingedSpace).property)⟩).obj ((negativeTwist D))).obj
      ((invertibleSheaf D))) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf X.sheaf.obj
        (structureSheafRing X.toRingedSpace).property) :=
  DCAG.SheafOfModules.tensorSheafBraiding X.sheaf.obj
    (structureSheafRing X.toRingedSpace).property (negativeTwist D) (invertibleSheaf D) ≪≫
      invertibleSheafPairing D

/-- The sheaf `𝒪_X(D)` of an effective Cartier divisor is invertible. -/
@[stacks 01WX "(1): O_S(D) is invertible"]
instance isInvertible_invertibleSheaf :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj
      (structureSheafRing X.toRingedSpace).property (invertibleSheaf D) :=
  DCAG.SheafOfModules.isInvertible_of_tensorIsoUnit X.sheaf.obj
    (structureSheafRing X.toRingedSpace).property (invertibleSheaf D) (negativeTwist D)
    (invertibleSheafPairing' D)

end EffectiveCartier

/-- The canonical section of `𝒪_X(D)`: the inclusion of the ideal sheaf in the structure sheaf. -/
@[stacks 01WX "(2): the canonical section"]
noncomputable def canonicalSection : (invertibleSheaf D).val.obj (op (⊤ : Opens X)) :=
  (restrFun X.sheaf.obj ⊤).map (idealInclusion D).val

/-- The value of the canonical section on a section of the ideal sheaf is the function that it
gives. -/
@[simp]
theorem evalSection_canonicalSection (x : (negativeTwist D).val.obj (op (⊤ : Opens X))) :
    DCAG.SheafOfModules.evalSection X.sheaf.obj (negativeTwist D).val
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val (op ⊤)
        (canonicalSection D) x =
      ((idealInclusion D).val.app (op ⊤)).hom x := rfl

end DCAG.Divisors

end
