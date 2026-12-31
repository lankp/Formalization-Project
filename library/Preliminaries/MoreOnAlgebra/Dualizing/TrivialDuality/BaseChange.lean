/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDuality/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange

/-!
# Base change for derived coextension of scalars

Let `R → A` and `R → R'` be Tor-independent homomorphisms of commutative rings and `A' = A ⊗_R R'`.
There is a base change map `RHom_R(A, K) ⊗ᴸ_A A' ⟶ RHom_{R'}(A', K ⊗ᴸ_R R')`, natural in the object
`K` of `D(R)`. It is the transpose of the derived base change of the evaluation `RHom_R(A, K) ⟶ K`.

## Main definitions

* `Dualizing.derivedHomComparison`: the map from coextension of complexes to its derived functor.
* `Dualizing.derivedHomAdjunction`: the adjunction of derived restriction and coextension of
  scalars.
* `Dualizing.restrictionBaseChangeIso`: restriction of scalars commutes with derived base change.
* `Dualizing.derivedHomBaseChange`: the base change map.

## Implementation notes

The derived extensions of scalars are given by their universal property.

## References

* [Stacks Project, Tag 0E29](https://stacks.math.columbia.edu/tag/0E29)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

universe uR uA uRp uS uT v w

namespace Dualizing

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Extension of scalars along a ring map is an additive functor. -/
local instance {S : Type uS} {T : Type uT} [CommRing S] [CommRing T] (f : S →+* T) :
    (ModuleCat.extendScalars.{uS, uT, w} f).Additive := by
  let := f.toAlgebra
  constructor
  intro X Y a b
  ext x
  change (1 : T) ⊗ₜ[S,f] ((a + b) x) =
    (1 : T) ⊗ₜ[S,f] a x + (1 : T) ⊗ₜ[S,f] b x
  rw [show (a + b : X ⟶ Y) x = a x + b x by rfl, TensorProduct.tmul_add]

/-- Coextension of scalars along a ring map is an additive functor. -/
local instance {S : Type uS} {T : Type uT} [CommRing S] [CommRing T] (f : S →+* T) :
    (ModuleCat.coextendScalars.{uS, uT, w} f).Additive where
  map_add := by intros; ext; rfl

/-- The map from coextension of scalars of complexes to its derived functor. -/
noncomputable def derivedHomComparison
    {A : Type uS} {B : Type uT} [CommRing A] [CommRing B] (f : A →+* B) :
    (ModuleCat.coextendScalars.{uS, uT, max v uS uT} f).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ derivedHom.{uS, v, uT} f := by
  have := coextendScalars_hasPointwiseRightDerivedFunctor.{uS, v, uT} f
  dsimp [derivedHom]
  exact Functor.totalRightDerivedUnit _ _ _

/-- Derived restriction of scalars is left adjoint to derived coextension of scalars. The unit and
the counit come from those for modules. -/
@[no_expose]
noncomputable def derivedHomAdjunction
    {A : Type uS} {B : Type uT} [CommRing A] [CommRing B] (f : A →+* B) :
    (ModuleCat.restrictScalars.{max v uS uT} f).mapDerivedCategory ⊣
      derivedHom.{uS, v, uT} f := by
  have := coextendScalars_hasPointwiseRightDerivedFunctor.{uS, v, uT} f
  have : (derivedHom.{uS, v, uT} f).IsRightDerivedFunctor (derivedHomComparison.{uS, uT, v} f)
      (HomotopyCategory.quasiIso (ModuleCat.{max v uS uT} A) (.up ℤ)) := by
    dsimp [derivedHom, derivedHomComparison]
    infer_instance
  exact restrictScalarsDerivedAdjunction.{uS, v, uT} f _ (derivedHomComparison.{uS, uT, v} f)

/-- Let `A` and `R'` be Tor-independent over `R`. The base change of `RHom_R(A, -)` along
`A → A ⊗_R R'`, over `R'`, is that of its restriction to `R` along `R → R'`. -/
noncomputable def restrictionBaseChangeIso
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
    derivedHom.{uR, max v uRp, uA} (algebraMap R A) ⋙ baseChangeA ⋙
        (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeRight :
            R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory ≅
      derivedHom.{uR, max v uRp, uA} (algebraMap R A) ⋙
        (ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory ⋙ baseChangeR := by
  let f := algebraMap R A
  let g := algebraMap R R'
  let h := algebraMap A (TensorProduct R A R')
  let i := algebraMap R' (TensorProduct R A R')
  let sq : h.comp f = i.comp g :=
    (IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
      (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R'))
  have := isLeftDerivedR
  have := isLeftDerivedA
  let c := RingTheory.TorIndependence.derivedBaseChangeComparison f g h i sq
    baseChangeR baseChangeA comparisonR comparisonA
  have hc : IsIso c.2.1 :=
    RingTheory.TorIndependence.isIso_derivedBaseChangeComparison_of_torIndependent
      hTor baseChangeR baseChangeA comparisonR comparisonA
  exact (Functor.associator _ _ _) ≪≫
    isoWhiskerLeft (derivedHom.{uR, max v uRp, uA} f) (asIso c.2.1).symm ≪≫
      (Functor.associator _ _ _).symm

/-- The base change map `RHom_R(A, -) ⊗ᴸ_A A' ⟶ RHom_{R'}(A', - ⊗ᴸ_R R')` for `A' = A ⊗_R R'`. -/
@[stacks 0E29]
noncomputable def derivedHomBaseChange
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
    derivedHom.{uR, max v uRp, uA} (algebraMap R A) ⋙ baseChangeA ⟶
      baseChangeR ⋙ derivedHom.{uRp, max v uR, max uA uRp}
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom :=
  let adjRA := derivedHomAdjunction.{uR, uA, max v uRp} (algebraMap R A)
  let adjR'A' := derivedHomAdjunction.{uRp, max uA uRp, max v uR}
    (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
  let e := restrictionBaseChangeIso hTor baseChangeR comparisonR isLeftDerivedR
    baseChangeA comparisonA isLeftDerivedA
  { app := fun K ↦ adjR'A'.homEquiv _ _
      (e.hom.app K ≫ baseChangeR.map (adjRA.counit.app K))
    naturality := by
      intro K L f
      apply adjR'A'.homEquiv_naturality_left_square
      change
        (derivedHom.{uR, max v uRp, uA} (algebraMap R A) ⋙ baseChangeA ⋙
            (ModuleCat.restrictScalars
              (Algebra.TensorProduct.includeRight :
                R' →ₐ[R] TensorProduct R A R').toRingHom).mapDerivedCategory).map f ≫
            e.hom.app L ≫ baseChangeR.map (adjRA.counit.app L) = _
      rw [e.hom.naturality_assoc]
      change e.hom.app K ≫
          baseChangeR.map
            ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.map
              ((derivedHom.{uR, max v uRp, uA} (algebraMap R A)).map f)) ≫
            baseChangeR.map (adjRA.counit.app L) = _
      rw [← baseChangeR.map_comp]
      change e.hom.app K ≫
        baseChangeR.map
          ((derivedHom.{uR, max v uRp, uA} (algebraMap R A) ⋙
            (ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory).map f ≫
              adjRA.counit.app L) = _
      rw [adjRA.counit.naturality]
      simp }

/-- The base change map is the transpose of the derived base change of the counit
`RHom_R(A, K) ⟶ K`. -/
theorem derivedHomBaseChange_eq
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
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ)))
    (K : DerivedCategory (ModuleCat.{max v uR uA uRp} R)) :
    (derivedHomBaseChange hTor baseChangeR comparisonR isLeftDerivedR baseChangeA comparisonA
        isLeftDerivedA).app K =
      (derivedHomAdjunction.{uRp, max uA uRp, max v uR}
        (Algebra.TensorProduct.includeRight :
          R' →ₐ[R] TensorProduct R A R').toRingHom).homEquiv _ _
        ((restrictionBaseChangeIso hTor baseChangeR comparisonR isLeftDerivedR
          baseChangeA comparisonA isLeftDerivedA).hom.app K ≫
            baseChangeR.map
              ((derivedHomAdjunction.{uR, uA, max v uRp} (algebraMap R A)).counit.app K)) :=
  rfl

end Dualizing
