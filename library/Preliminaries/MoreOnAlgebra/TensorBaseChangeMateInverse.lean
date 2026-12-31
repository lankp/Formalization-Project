/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeMateInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorBaseChangeIdentification

/-!
# The structure map of derived base change by the inverse of [stacks 0E1W]

Let `F : D(R) ⥤ D(A)` be derived extension of scalars.  The lax monoidal structure map is
`F X ⊗ᴸ F Y ⟶ F (X ⊗ᴸ Y)`; `Dualizing.tensorBaseChangeMor` is the candidate of [stacks 068I] for it.

## Main results

* `Dualizing.eq_derivedTensorBaseChange_iff_natIso_inv` — a morphism is the lax monoidal
  structure map exactly when the transposed equation holds with the inverse component of
  [stacks 0E1W].

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0E1X](https://stacks.math.columbia.edu/tag/0E1X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars
open CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace Dualizing

attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

include hF in
/-- A morphism is the lax monoidal structure map of derived base change exactly when the
transposed equation holds with the inverse component of [stacks 0E1W]. -/
theorem eq_derivedTensorBaseChange_iff_natIso_inv
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R))
    (g : (derivedHomAdjunctionOverRing.{uA, max uR uA uM, max uR uA uM + 1} A).tensor.obj
        (F.obj X, F.obj Y) ⟶
      F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).tensor.obj
        (X, Y))) :
    g = derivedTensorBaseChange.{uR, uA, uM} f F comparison X Y ↔
      ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app X ≫
            (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.map
              (((derivedHomAdjunctionOverRing.{uA, max uR uA uM,
                  max uR uA uM + 1} A).homEquiv (F.obj X) (F.obj Y)
                  (F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM,
                    max uR uA uM + 1} R).tensor.obj (X, Y)))).symm g)) ≫
          (DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F
              comparison).inv.app
            (Opposite.op Y, F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM,
              max uR uA uM + 1} R).tensor.obj (X, Y))) =
        ((derivedHomAdjunctionOverRing.{uR, max uR uA uM, max uR uA uM + 1} R).homEquiv X Y
            ((ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory.obj
              (F.obj ((derivedHomAdjunctionOverRing.{uR, max uR uA uM,
                max uR uA uM + 1} R).tensor.obj (X, Y))))).symm
          ((derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).unit.app
            ((derivedHomAdjunctionOverRing.{uR, max uR uA uM,
              max uR uA uM + 1} R).tensor.obj (X, Y))) := by
  rw [← unit_comp_homEquiv_symm_iff.{uR, uA, uM} f F comparison X Y g]
  exact (Iso.comp_inv_eq
    ((DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso.{uR, uA, uM} f F
      comparison).app (Opposite.op Y, F.obj
        ((derivedHomAdjunctionOverRing.{uR, max uR uA uM,
          max uR uA uM + 1} R).tensor.obj (X, Y))))).symm

end Dualizing
