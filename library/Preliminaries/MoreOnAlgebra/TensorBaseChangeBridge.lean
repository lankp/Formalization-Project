/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBaseChangeBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module
public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.BaseChangeComparison
public import Preliminaries.MoreOnAlgebra.TensorBifunctorIsoGeneral
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso

/-!
# Derived extension of scalars commutes with derived tensor products

Let `F` be a model of derived extension of scalars along `R → A`.  The isomorphism
`F X ⊗ᴸ_A F Y ≅ F (X ⊗ᴸ_R Y)` of [stacks 068I] is given for the tensor products of [stacks 0A63].

## Main results

* `Dualizing.canonicalTensorBaseChangeNatIso` — [stacks 068I] in the vocabulary of
  [stacks 0A63], for a total left derived model `D` of extension of scalars.
* `Dualizing.extensionModelIso` — any model `F` with the total-left-derived universal property
  is isomorphic to `D.functor`, by uniqueness of left derived functors.
* `Dualizing.tensorBaseChangeNatIso` — the same isomorphism of bifunctors at `F`, and
  `Dualizing.tensorBaseChangeMor` its component, invertible by
  `Dualizing.isIso_tensorBaseChangeMor`.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0E1X](https://stacks.math.columbia.edu/tag/0E1X)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open scoped MonoidalCategory
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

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
  (D : TotalDerivedExtensionScalars.{uR, max uR uA uM, uA, max uR uA uM + 1,
    max uR uA uM + 1} f)

/-- [Stacks 068I] read in the vocabulary of [stacks 0A63], for a total left derived model `D`
of extension of scalars. -/
noncomputable def canonicalTensorBaseChangeNatIso :
    (D.functor.prod D.functor ⋙
        (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uA, max uR uA uM,
          max uR uA uM + 1} A).tensor) ≅
      ((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
          max uR uA uM + 1} R).tensor ⋙ D.functor) :=
  Functor.isoWhiskerLeft (D.functor.prod D.functor)
      (derivedHomAdjunctionTensorNatIsoGeneral.{uA, max uR uA uM} A).symm ≪≫
    (derivedExtensionScalarsTensorIso.{uR, uA, max uR uA uM} f
      (canonicalDerivedTensorProductGeneral.{uR, max uR uA uM} R)
      (canonicalDerivedTensorProductGeneral.{uA, max uR uA uM} A) D).iso ≪≫
    Functor.isoWhiskerRight
      (derivedHomAdjunctionTensorNatIsoGeneral.{uR, max uR uA uM} R) D.functor

/-- Any left derived model of extension of scalars is the canonical one. -/
noncomputable def extensionModelIso : D.functor ≅ F :=
  @Functor.leftDerivedUnique _ _ _ _ _ _ F D.functor _ _
    D.comparison comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))
    inferInstance D.isLeftDerived hF

/-- [Stacks 068I] read in the vocabulary of [stacks 0A63], at an arbitrary left derived model
`F` of extension of scalars. -/
noncomputable def tensorBaseChangeNatIso :
    (F.prod F ⋙ (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uA, max uR uA uM,
        max uR uA uM + 1} A).tensor) ≅
      ((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
          max uR uA uM + 1} R).tensor ⋙ F) :=
  Functor.isoWhiskerRight
      (NatIso.prod (extensionModelIso.{uR, uA, uM} f F comparison D)
        (extensionModelIso.{uR, uA, uM} f F comparison D)).symm
      (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uA, max uR uA uM,
        max uR uA uM + 1} A).tensor ≪≫
    canonicalTensorBaseChangeNatIso.{uR, uA, uM} f D ≪≫
    Functor.isoWhiskerLeft
      (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
        max uR uA uM + 1} R).tensor (extensionModelIso.{uR, uA, uM} f F comparison D)

/-- The candidate lax monoidal structure map supplied by [stacks 068I]. -/
noncomputable abbrev tensorBaseChangeMor
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uA, max uR uA uM,
          max uR uA uM + 1} A).tensor.obj (F.obj X, F.obj Y) ⟶
      F.obj ((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
        max uR uA uM + 1} R).tensor.obj (X, Y)) :=
  (tensorBaseChangeNatIso.{uR, uA, uM} f F comparison D).hom.app (X, Y)

/-- The [stacks 068I] candidate is invertible, being a component of an isomorphism. -/
instance isIso_tensorBaseChangeMor
    (X Y : DerivedCategory (ModuleCat.{max uR uA uM} R)) :
    IsIso (tensorBaseChangeMor.{uR, uA, uM} f F comparison D X Y) :=
  inferInstanceAs (IsIso ((tensorBaseChangeNatIso.{uR, uA, uM} f F comparison D).hom.app (X, Y)))

end Dualizing
