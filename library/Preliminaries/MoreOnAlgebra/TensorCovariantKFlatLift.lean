/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorCovariantKFlatLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ChangeOfRingsTransposeLocalization
public import Preliminaries.MoreOnAlgebra.HomRestrictScalarsComponent
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeCanonicalValue

/-!
# The slots of [stacks 0E1W] at the K-flat descriptions of `L` and of `F (K ⊗ᴸ_R L)`

`DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso_hom_app_kFlatKInjective_Q`
computes the component of the change-of-rings isomorphism of [stacks 0E1W] at a pair of
`D(R)ᵒᵖ × D(A)`, relative to isomorphisms `eX`, `eY`, `e₁`, `e₂`, `e₃` identifying objects of
the derived categories of `ULift R`- and `ULift A`-modules with classes of cochain complexes.
This file supplies these witnesses at the pair `(Q L, F (Q K ⊗ᴸ_R Q L))` for K-flat complexes `K`
and `L`, through their K-flat descriptions:

* `F (Q K ⊗ᴸ_R Q L)` is the class of the complex `A ⊗_R (K ⊗_R L)`, by
  `CochainComplex.DerivedTensor.derivedTensor_comparison` and the comparison of the model `F`,
  which is invertible at the K-flat complex `K ⊗_R L`;
* the functor of `DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence` is derived
  restriction of scalars along `ULift.ringEquiv`, so it carries the class of a cochain complex to
  the class of its restriction, and it preserves K-flatness;
* the covariant witness is completed by a K-injective resolution of the resulting complex of
  `ULift A`-modules.

## Main definitions

* `DCAG.DerivedHom.BaseChange.scalarLiftQObjIso` — the scalar lift of the class of a cochain
  complex of `B`-modules is the class of its restriction of scalars along `ULift.ringEquiv`.
* `DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso` — the K-flat description of
  `F (Q K ⊗ᴸ_R Q L)` as the class of the degreewise extension of scalars of the total tensor
  complex `K ⊗_R L`.
* `DCAG.DerivedHom.BaseChange.tensorKFlatComparisonLiftIso` — the scalar lift of
  `F (Q K ⊗ᴸ_R Q L)` as the class of a cochain complex of `ULift A`-modules.
* `DCAG.DerivedHom.BaseChange.tensorKFlatKInjectiveLift` — the isomorphism of the scalar lift
  of `F (Q K ⊗ᴸ_R Q L)` with the class of a K-injective complex of `ULift A`-modules, factoring
  through the K-flat description.

## Main results

* `DCAG.DerivedHom.BaseChange.kFlat_scalarLift` — K-flatness survives the scalar lift.
* `DCAG.DerivedHom.BaseChange.tensorKFlatComparisonIso_hom` — the K-flat description is `F`
  applied to `CochainComplex.DerivedTensor.derivedTensor_comparison` followed by the model
  comparison.

## Implementation notes

The K-injective resolution is a hypothesis of
`DCAG.DerivedHom.BaseChange.tensorKFlatKInjectiveLift` rather than an existential, matching the
convention of `DCAG.DerivedHom.BaseChange.kFlatKInjectiveJoin`.
`DCAG.DerivedHom.BaseChange.kFlatKInjectiveJoin` itself does not apply: it is stated for two
rings of one universe, whereas here the rings live in `uR` and `uA` with modules at
`max uR uA uM`.

## References

* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 090Y](https://stacks.math.columbia.edu/tag/090Y)
* [Stacks Project, Tag 0795](https://stacks.math.columbia.edu/tag/0795)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom
open CochainComplex.DerivedTensor
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe uR uA uM

namespace DCAG.DerivedHom.BaseChange

section ScalarLift

universe u v

/-- **The scalar lift of the class of a cochain complex.**  The functor of
`DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence` is derived restriction of
scalars along the ring isomorphism `ULift B ≃+* B`, so it carries the class of a cochain complex
of `B`-modules to the class of its degreewise restriction. -/
noncomputable def scalarLiftQObjIso (B : Type u) [CommRing B]
    (X : CochainComplex (ModuleCat.{max u v} B) ℤ) :
    (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{u,
          v} B).functor.obj (DerivedCategory.Q.obj X) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars.{max u v}
          (ULift.ringEquiv : ULift.{v} B ≃+* B).toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj X) :=
  (ModuleCat.restrictScalars.{max u v}
    (ULift.ringEquiv : ULift.{v} B ≃+* B).toRingHom).mapDerivedCategoryFactors.app X

/-- **K-flatness survives the scalar lift.**  The complex of `ULift B`-modules carrying the scalar
lift of the class of a K-flat complex is again K-flat, in the sense of `CochainComplex.KFlat`. -/
theorem kFlat_scalarLift (B : Type u) [CommRing B]
    (X : CochainComplex (ModuleCat.{max u v} B) ℤ) (hX : IsKFlat.{u, v} X) :
    CochainComplex.KFlat.{max u v, max u v}
      (((ModuleCat.restrictScalars.{max u v}
        (ULift.ringEquiv : ULift.{v} B ≃+* B).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj X) := by
  have h := isKFlat_restrictScalars_of_ringEquiv (ULift.ringEquiv : ULift.{v} B ≃+* B) X hX
  exact (isKFlat_iff_kFlat.{max u v, max u v} _).mp (fun M hM => h M hM)

end ScalarLift

attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

variable (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
    DerivedCategory (ModuleCat.{max uR uA uM} A))
  (comparison : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [hF : F.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]

set_option linter.checkUnivs false in
/-- The total tensor complex of two K-flat complexes is K-flat, in the sense of
`CochainComplex.KFlat`. -/
theorem kFlat_tensorComplex (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    CochainComplex.KFlat.{uR, max uM uA} (tensorComplex.{uR, max uR uA uM} K L) :=
  (isKFlat_iff_kFlat.{uR, max uR uA uM} _).mp (isKFlat_tensor.{uR, max uR uA uM} K L hK hL)

include hF in
/-- **The K-flat description of `F (Q K ⊗ᴸ_R Q L)`.**  For `K`, `L` K-flat the [stacks 0A63]
derived tensor product of their classes is the class of the total tensor complex `K ⊗_R L`, and
`F (Q K ⊗ᴸ_R Q L)` is the class of the complex `A ⊗_R (K ⊗_R L)`. -/
noncomputable def tensorKFlatComparisonIso (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    F.obj ((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
          max uR uA uM + 1} R).tensor.obj
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) ≅
      DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L)) :=
  F.mapIso (derivedTensor_comparison.{uR, max uR uA uM} R K L hL) ≪≫
    @asIso _ _ _ _ (comparison.app (tensorComplex.{uR, max uR uA uM} K L))
      (CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat f F comparison _
        (kFlat_tensorComplex.{uR, uA, uM} K L hK hL))

include hF in
/-- The K-flat description of `F (Q K ⊗ᴸ_R Q L)` is `F` applied to
`CochainComplex.DerivedTensor.derivedTensor_comparison`, followed by the model comparison. -/
@[simp]
theorem tensorKFlatComparisonIso_hom (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    (tensorKFlatComparisonIso.{uR, uA, uM} f F comparison K L hK hL).hom =
      F.map (derivedTensor_comparison.{uR, max uR uA uM} R K L hL).hom ≫
        comparison.app (tensorComplex.{uR, max uR uA uM} K L) :=
  rfl

include hF in
/-- **The K-flat description of `F (Q K ⊗ᴸ_R Q L)`, transported into the scalar-lift world.**  The
scalar lift of `F (Q K ⊗ᴸ_R Q L)` is the class of the cochain complex of `ULift A`-modules
obtained from `A ⊗_R (K ⊗_R L)` by restricting scalars along `ULift A ≃+* A`. -/
noncomputable def tensorKFlatComparisonLiftIso
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L) :
    (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA,
          max uR uA uM} A).functor.obj
        (F.obj ((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
            max uR uA uM + 1} R).tensor.obj
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L))) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars.{max uR uA uM}
            (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
            (tensorComplex.{uR, max uR uA uM} K L))) :=
  (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA,
        max uR uA uM} A).functor.mapIso
      (tensorKFlatComparisonIso.{uR, uA, uM} f F comparison K L hK hL) ≪≫
    scalarLiftQObjIso.{uA, max uR uA uM} A
      ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
        (tensorComplex.{uR, max uR uA uM} K L))

include hF in
/-- **The scalar lift of `F (Q K ⊗ᴸ_R Q L)` as the class of a K-injective complex.** For K-flat
`K`, `L` and a K-injective resolution `n` of the complex of `ULift A`-modules underlying
`DCAG.DerivedHom.BaseChange.tensorKFlatComparisonLiftIso`, the isomorphism of the scalar lift
of `F (Q K ⊗ᴸ_R Q L)` with the class of the target of `n`. -/
noncomputable def tensorKFlatKInjectiveLift
    (K L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hK : IsKFlat.{uR, max uR uA uM} K) (hL : IsKFlat.{uR, max uR uA uM} L)
    (J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ) [J.IsKInjective]
    (n : ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} A ≃+* A).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj ((extensionOfScalarsCochain.{uR, uA, max uR uA uM} f).obj
            (tensorComplex.{uR, max uR uA uM} K L)) ⟶ J) [QuasiIso n] :
    (_root_.DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence.{uA,
          max uR uA uM} A).functor.obj
        (F.obj ((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max uR uA uM,
            max uR uA uM + 1} R).tensor.obj
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L))) ≅
      DerivedCategory.Q.obj J :=
  tensorKFlatComparisonLiftIso.{uR, uA, uM} f F comparison K L hK hL ≪≫
    asIso (DerivedCategory.Q.map n)

end DCAG.DerivedHom.BaseChange

end
