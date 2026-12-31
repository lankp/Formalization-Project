/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange

/-!
# Derived base change of an algebra

Let `A` and `R'` be Tor independent algebras over a commutative ring `R`. The derived extension of
scalars of `A` along `R → R'` is `A ⊗_R R'`, in degree zero.

## Main definitions

* `Dualizing.extendScalarsULiftUnitIso`: the extension of scalars of `A` along `A → B` is `B`.
* `Dualizing.derivedBaseChangeAlgebraIso`: the isomorphism above.

## Implementation notes

The rings and the modules have independent universes, so the rings occur as `ULift` in the universe
of the modules. The derived extensions of scalars are given by their universal properties.

## References

* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

universe uR uA uRp uS uT v w

namespace Dualizing

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Extension of scalars along a ring map is an additive functor. -/
local instance instAdditiveExtendScalars {S : Type uS} {T : Type uT} [CommRing S] [CommRing T]
    (f : S →+* T) :
    (ModuleCat.extendScalars.{uS, uT, w} f).Additive := by
  let := f.toAlgebra
  constructor
  intro X Y a b
  ext x
  change (1 : T) ⊗ₜ[S,f] ((a + b) x) =
    (1 : T) ⊗ₜ[S,f] a x + (1 : T) ⊗ₜ[S,f] b x
  rw [show (a + b : X ⟶ Y) x = a x + b x by rfl, TensorProduct.tmul_add]

/-- The extension of scalars of the module `A` along `h : A →+* B` is the module `B`. -/
noncomputable def extendScalarsULiftUnitIso
    {A : Type uS} {B : Type uT} [CommRing A] [CommRing B] (h : A →+* B) :
    (ModuleCat.extendScalars.{uS, uT, max w uS uT} h).obj
        (ModuleCat.of A (ULift.{max w uT} A)) ≅
      ModuleCat.of B (ULift.{max w uS} B) := by
  letI : Algebra A B := h.toAlgebra
  exact LinearEquiv.toModuleIso
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (ULift.moduleEquiv (R := A) (M := A))).trans
      ((TensorProduct.AlgebraTensorModule.rid A B B).trans ULift.moduleEquiv.symm))

/-- A left derived functor of the extension of scalars along `h : A →+* B` is the extension of
scalars on the free module `A` in degree zero. -/
theorem isIso_app_singleFunctor_uLift {A : Type uS} {B : Type uT} [CommRing A] [CommRing B]
    (h : A →+* B)
    (F : DerivedCategory (ModuleCat.{max w uS uT} A) ⥤ DerivedCategory (ModuleCat.{max w uS uT} B))
    (α : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uS, uT, max w uS uT} h).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (hF : F.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max w uS uT} A) (ComplexShape.up ℤ))) :
    IsIso (α.app ((CochainComplex.singleFunctor (ModuleCat.{max w uS uT} A) 0).obj
      (ModuleCat.of A (ULift.{max w uS uT} A)))) := by
  let UA : ModuleCat.{max w uS uT} A := ModuleCat.of A (ULift.{max w uS uT} A)
  let X := (CochainComplex.singleFunctor (ModuleCat.{max w uS uT} A) 0).obj UA
  have hflat (n : ℤ) : Module.Flat A (X.X n) := by
    by_cases hn : n = 0
    · subst hn
      exact Module.Flat.of_linearEquiv
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 UA).toLinearEquiv
    · have : Subsingleton (X.X n) := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 UA n hn)
      infer_instance
  exact @CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{uS, uT,
    max w uS} A B _ _ h _ _ F α hF X
    (CochainComplex.KFlat.kFlat_of_flat X 0)

/-- Let `A` and `R'` be Tor independent over `R`. The derived extension of scalars of `A` along
`R → R'` is `A ⊗_R R'`, in degree zero. -/
noncomputable def derivedBaseChangeAlgebraIso
    {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R']
    (hTor : RingTheory.TorIndependence.TorIndependent R A R')
    (baseChangeR :
      DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
        DerivedCategory (ModuleCat.{max v uR uA uRp} R'))
    (comparisonR :
      DerivedCategory.Q ⋙ baseChangeR ⟶
        (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerivedR : baseChangeR.IsLeftDerivedFunctor comparisonR
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ)))
    (baseChangeA :
      DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
        DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
    (comparisonA :
      DerivedCategory.Q ⋙ baseChangeA ⟶
        (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
          (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerivedA : baseChangeA.IsLeftDerivedFunctor comparisonA
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ))) :
    baseChangeR.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v uR uA uRp} R) 0).obj
          ((ModuleCat.restrictScalars (algebraMap R A)).obj
            (ModuleCat.of A (ULift.{max v uR uA uRp} A)))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{max v uR uA uRp} R') 0).obj
        ((ModuleCat.restrictScalars (algebraMap R' (TensorProduct R A R'))).obj
          (ModuleCat.of (TensorProduct R A R')
            (ULift.{max v uR uA uRp} (TensorProduct R A R')))) := by
  let f : R →+* A := algebraMap R A
  let h : A →+* TensorProduct R A R' := algebraMap A (TensorProduct R A R')
  let i : R' →+* TensorProduct R A R' := algebraMap R' (TensorProduct R A R')
  have sq : h.comp f = i.comp (algebraMap R R') :=
    (IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
      (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R'))
  let UA : ModuleCat.{max v uR uA uRp} A := ModuleCat.of A (ULift.{max v uR uA uRp} A)
  have hcA := isIso_app_singleFunctor_uLift.{uA, max uA uRp, max v uR} h baseChangeA comparisonA
    isLeftDerivedA
  let c := RingTheory.TorIndependence.derivedBaseChangeComparison f (algebraMap R R') h i sq
    baseChangeR baseChangeA comparisonR comparisonA
  have hc : IsIso c.2.1 :=
    RingTheory.TorIndependence.isIso_derivedBaseChangeComparison_of_torIndependent
      hTor baseChangeR baseChangeA comparisonR comparisonA
  exact baseChangeR.mapIso
      (((ModuleCat.restrictScalars f).mapDerivedCategorySingleFunctor 0).app UA).symm ≪≫
    asIso (c.2.1.app ((DerivedCategory.singleFunctor
      (ModuleCat.{max v uR uA uRp} A) 0).obj UA)) ≪≫
    (ModuleCat.restrictScalars i).mapDerivedCategory.mapIso
      (asIso (comparisonA.app _) ≪≫
        DerivedCategory.Q.mapIso
          ((HomologicalComplex.singleMapHomologicalComplex
            (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp} h)
            (ComplexShape.up ℤ) 0).app UA) ≪≫
        (DerivedCategory.singleFunctor
          (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')) 0).mapIso
          (extendScalarsULiftUnitIso.{uA, max uA uRp, max v uR uRp} h)) ≪≫
    ((ModuleCat.restrictScalars i).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of _ (ULift.{max v uR uA uRp} (TensorProduct R A R')))

end Dualizing
