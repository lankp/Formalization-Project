/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsTransposeLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ChangeOfRingsTensorSide

/-!
# Localizing the two transposes of the chain-level change-of-rings comparison

`DCAG.DerivedHom.BaseChangeIso.homComplexChangeOfRingsMap_uncurry_monoidalIso` is an equation
between maps of cochain complexes `P ⊗_R K ⟶ I`: the transpose over [stacks 0GMT] of the inverse
monoidality isomorphism of degreewise extension of scalars followed by the uncurrying of a map
`s : A ⊗_R P ⟶ Hom^•_A(A ⊗_R K, J)`, followed by a map `q : J|_R ⟶ I`, equals the uncurrying of
the transpose of `s` followed by
`DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap`.  Two transposes occur in it: the
extension–restriction transpose of [stacks 0GMT], twice, and the tensor–Hom transpose of
[stacks 0A63], once over `R` and once over `A`.

Both transposes have derived-category counterparts, and this file localizes the equation: it
records the two transposes as statements about the localization functor and then transports the
chain equation across them.

* The transpose of [stacks 0GMT] localizes *unconditionally*.  The unit of
  `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction` at the class of a
  complex, composed with the comparison of the chosen model with degreewise extension of scalars,
  is the localized degreewise unit
  (`CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_unit_app`).
* The transpose of [stacks 0A63] localizes at a K-flat Hom-source and a K-injective target, by
  `DCAG.DerivedHom.DerivedInternalHom.Model.homEquiv_map_uncurry`.  Over `A` the Hom-source
  is `A ⊗_R K`, which is K-flat whenever `K` is, by
  `CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars`.

## Main results

* `CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction_homEquiv_Q_map` —
  **the transpose of [stacks 0GMT] on a localized chain map**: the transpose of
  `comparison.app X ≫ Q.map g` is the localization of the degreewise transpose of `g`, read
  through `CategoryTheory.Functor.mapDerivedCategoryFactors`.  Unconditional.
* `DCAG.DerivedHom.BaseChangeIso.derivedHomChangeOfRingsModelIso_hom_eq_homComplex` — the
  representative model comparison `DCAG.DerivedHom.BaseChange.derivedHomChangeOfRingsModelIso`,
  written in terms of the localized chain map
  `DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap`.

## References

* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CochainComplex.DerivedExtensionScalars

universe uR uA uM wR wA

/-- **The transpose of [stacks 0GMT] on a localized chain map.**  Let `F` be a total left derived
model of extension of scalars along `f : R → A`, with comparison `comparison` to degreewise
extension of scalars.  For a chain map `g : A ⊗_R X ⟶ W`, the adjoint transpose of
`comparison.app X ≫ Q.map g` under `derivedExtensionScalarsAdjunction` is the localization of the
degreewise transpose of `g` under the extension–restriction adjunction on cochain complexes, read
through `CategoryTheory.Functor.mapDerivedCategoryFactors`. -/
public theorem derivedExtensionScalarsAdjunction_homEquiv_Q_map
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    [HasDerivedCategory.{wR} (ModuleCat.{max uR uA uM} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max uR uA uM} A)] :
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
    letI : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
      (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
    letI : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).Additive :=
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).left_adjoint_additive
    ∀ (F : CategoryTheory.Functor (DerivedCategory (ModuleCat.{max uR uA uM} R))
      (DerivedCategory (ModuleCat.{max uR uA uM} A)))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))]
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (W : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (g : ((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj X ⟶ W),
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F comparison).homEquiv
        (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj W)
        (comparison.app X ≫ DerivedCategory.Q.map g) =
      DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).homEquiv X W g) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
          W := by
  let _ : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
  let _ : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).isRightAdjoint
  let _ : (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{max uR uM, uR, uA} f).isLeftAdjoint
  let _ : (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).left_adjoint_additive
  intro F comparison hF X W g
  have hnat := ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA}
    f).mapDerivedCategoryFactors.inv.naturality g)
  dsimp only [Functor.comp_map] at hnat
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    derivedExtensionScalarsAdjunction_unit_app.{uR, uA, uM} f F comparison X, Category.assoc,
    Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc, hnat]

end CochainComplex.DerivedExtensionScalars

namespace DCAG.DerivedHom.BaseChangeIso

open CochainComplex.ExtendScalars CochainComplex.DerivedExtensionScalars
open DCAG.DerivedHom

universe u wR wA

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)] [HasDerivedCategory.{wA} (ModuleCat.{u} A)]

/-- Extension of scalars along `f` is an additive functor. -/
local instance extendScalarsAdditive' : (ModuleCat.extendScalars.{u, u, u} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive

/-- Extension of scalars along `f` is a left adjoint, with right adjoint restriction of
scalars. -/
local instance extendScalarsLeftAdjoint' :
    (ModuleCat.extendScalars.{u, u, u} f).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).isLeftAdjoint

/-- Restriction of scalars along `f` is a right adjoint, with left adjoint extension of
scalars. -/
local instance restrictScalarsRightAdjoint' :
    (ModuleCat.restrictScalars.{u, u, u} f).IsRightAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).isRightAdjoint

/-- Restriction of scalars along `f` is a left adjoint, with right adjoint coextension of
scalars. -/
local instance restrictScalarsLeftAdjoint' :
    (ModuleCat.restrictScalars.{u, u, u} f).IsLeftAdjoint :=
  (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} f).isLeftAdjoint

end DCAG.DerivedHom.BaseChangeIso

section StandardModels

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedHom.BaseChangeIso

universe u

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- **The representative model comparison of [stacks 0E1W] is the localized chain-level
change-of-rings map, conjugated by the two representations.**  At a K-flat `K`, K-injective `J`
and `I` and a quasi-isomorphism `q`, `DCAG.DerivedHom.BaseChange.derivedHomChangeOfRingsModelIso`
is written in terms of the localization of
`DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap`. -/
public theorem derivedHomChangeOfRingsModelIso_hom_eq_homComplex
    (F : CategoryTheory.Functor (DerivedCategory (ModuleCat.{u} R))
      (DerivedCategory (ModuleCat.{u} A)))
    (α : DerivedCategory.Q ⋙ F ⟶
      CochainComplex.extendScalarsLarge.{u, u, u} f ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
    (I : CochainComplex (ModuleCat.{u} R) ℤ) [J.IsKInjective] [I.IsKInjective]
    (q : (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj J ⟶ I) [QuasiIso q]
    (hK : CochainComplex.KFlat.{u, u} K) :
    letI : IsIso (α.app K) :=
      BaseChange.isIso_extendScalarsCounit_app_of_kFlat f F α K hK
    letI := BaseChange.quasiIso_homComplexChangeOfRingsMap_of_kFlat.{u, u, u} f K J I q F α hK
    (BaseChange.derivedHomChangeOfRingsModelIso f F α K J I q hK).hom =
      (BaseChange.homModelIso K I (Iso.refl _)
          ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.app J ≪≫
            @asIso _ _ _ _ (DerivedCategory.Q.map q)
              ((DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 inferInstance))).hom ≫
        inv (DerivedCategory.Q.map
            (BaseChange.homComplexChangeOfRingsMap.{u, u, u} f K J I q)) ≫
          ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.app
              (CochainComplex.HomComplexR A
                ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj K) J)).inv ≫
            (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.map
              (BaseChange.homModelIso ((CochainComplex.extendScalarsLarge.{u, u, u} f).obj K) J
                (asIso (α.app K)) (Iso.refl _)).inv :=
  (BaseChange.modelRestrictScalarsNatIso_hom_app f F α K J I q hK).symm.trans
    (BaseChange.modelRestrictScalarsNatIso_hom_app_eq_homComplex f F α K J I q hK)

end DCAG.DerivedHom.BaseChangeIso

end StandardModels

end
