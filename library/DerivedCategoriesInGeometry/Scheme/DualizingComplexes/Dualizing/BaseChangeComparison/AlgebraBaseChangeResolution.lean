/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/AlgebraBaseChangeResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.ResolvedProjectionFormula
public import Preliminaries.MoreOnAlgebra.AlgebraIsoComputation
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMate

/-!
# Base change of a resolution of an algebra

Let `A` and `R'` be Tor independent algebras over `R`. The derived base change to `R'` of `A` in
degree zero is `A ⊗_R R'` in degree zero. This isomorphism is the comparison of the derived with the
termwise base change, followed by a morphism of complexes. So a K-flat resolution `P ⟶ A` over `R`
gives a K-flat resolution `R' ⊗_R P ⟶ A ⊗_R R'` over `R'`.

## Main definitions

* `Dualizing.extendScalarsCompIsoOfEq`: the isomorphism of extension of scalars along `f` and then
  `h` with that along `hc = h ∘ f`.
* `Dualizing.algebraBaseChangeChain`: the morphism of complexes `R' ⊗_R A ⟶ A ⊗_R R'` in degree
  zero.
* `Dualizing.baseChangeResolution`: the base change of a resolution of `A`.

## Main results

* `Dualizing.derivedBaseChangeAlgebraIso_hom_eq_chain`: the isomorphism in terms of this morphism.
* `Dualizing.quasiIso_baseChangeResolution`: the base change of a K-flat resolution is a
  quasi-isomorphism.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe uR uA uRp v

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
  (hTor : RingTheory.TorIndependence.TorIndependent R A R')
  (baseChangeR :
    DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} R'))
  (comparisonR :
    DerivedCategory.Q ⋙ baseChangeR ⟶
      (ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (baseChangeA :
    DerivedCategory (ModuleCat.{max v uR uA uRp} A) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (comparisonA :
    DerivedCategory.Q ⋙ baseChangeA ⟶
      (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
        (algebraMap A (TensorProduct R A R'))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

/-- For ring maps with `h ∘ f = hc`, extension of scalars along `f` and then along `h` is extension
of scalars along `hc`. -/
def extendScalarsCompIsoOfEq {S : Type uR} {T : Type uA} {T' : Type uRp} [CommRing S]
    [CommRing T] [CommRing T'] (f : S →+* T) (h : T →+* T') (hc : S →+* T')
    (hfh : h.comp f = hc) :
    ModuleCat.extendScalars.{uR, uA, max v uR uA uRp} f ⋙
        ModuleCat.extendScalars.{uA, uRp, max v uR uA uRp} h ≅
      ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} hc :=
  (ModuleCat.extendScalarsCompLarge.{uR, uA, uRp, v} f h).symm ≪≫
    eqToIso (congrArg ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} hfh)

/-- The morphism of `extendScalarsCompIsoOfEq` is `extendScalarsCompInvOfEq`. -/
theorem extendScalarsCompIsoOfEq_hom {S : Type uR} {T : Type uA} {T' : Type uRp} [CommRing S]
    [CommRing T] [CommRing T'] (f : S →+* T) (h : T →+* T') (hc : S →+* T')
    (hfh : h.comp f = hc) :
    (extendScalarsCompIsoOfEq.{uR, uA, uRp, v} f h hc hfh).hom =
      RingTheory.TorIndependence.extendScalarsCompInvOfEq.{uR, uA, uRp, v} f h hc hfh :=
  rfl

variable [hA : baseChangeA.IsLeftDerivedFunctor comparisonA
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ))]
  [hR : baseChangeR.IsLeftDerivedFunctor comparisonR
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]

/-- The morphism `R' ⊗_R A ⟶ A ⊗_R R'` of complexes of `R'`-modules in degree zero. -/
def algebraBaseChangeChain :
    ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ) 0).obj
        ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).obj
          (ModuleCat.of A (ULift.{max v uR uA uRp} A)))) ⟶
      (HomologicalComplex.single (ModuleCat.{max v uR uA uRp} R') (ComplexShape.up ℤ) 0).obj
        ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R' (TensorProduct R A R'))).obj
          (ModuleCat.of (TensorProduct R A R') (ULift.{max v uR uA uRp} (TensorProduct R A R')))) :=
  ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
        (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((ModuleCat.restrictScalars.{max v uR uA uRp}
        (algebraMap R A)).mapCochainComplexSingleFunctor 0).inv.app
        (ModuleCat.of A (ULift.{max v uR uA uRp} A))) ≫
    (NatTrans.mapHomologicalComplex
      (RingTheory.TorIndependence.derivedBaseChangeComparison
        (algebraMap R A) (algebraMap R R')
        (algebraMap A (TensorProduct R A R')) (algebraMap R' (TensorProduct R A R'))
        ((IsScalarTower.algebraMap_eq R A (TensorProduct R A R')).symm.trans
          (IsScalarTower.algebraMap_eq R R' (TensorProduct R A R')))
        baseChangeR baseChangeA comparisonR comparisonA).1
      (ComplexShape.up ℤ)).app
      ((HomologicalComplex.single (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of A (ULift.{max v uR uA uRp} A))) ≫
    ((ModuleCat.restrictScalars.{max v uR uA uRp}
        (algebraMap R' (TensorProduct R A R'))).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
            (algebraMap A (TensorProduct R A R'))) (ComplexShape.up ℤ) 0).app
          (ModuleCat.of A (ULift.{max v uR uA uRp} A))).hom ≫
        (HomologicalComplex.single (ModuleCat.{max v uR uA uRp} (TensorProduct R A R'))
          (ComplexShape.up ℤ) 0).map
          (extendScalarsULiftUnitIso.{uA, max uA uRp, max v uR uRp}
            (algebraMap A (TensorProduct R A R'))).hom) ≫
    ((ModuleCat.restrictScalars.{max v uR uA uRp}
        (algebraMap R' (TensorProduct R A R'))).mapCochainComplexSingleFunctor 0).hom.app
      (ModuleCat.of (TensorProduct R A R') (ULift.{max v uR uA uRp} (TensorProduct R A R')))

include hA hR in
/-- The isomorphism of the derived base change of `A` with `A ⊗_R R'` is the comparison of the
derived with the termwise base change, followed by the class of `algebraBaseChangeChain`. -/
theorem derivedBaseChangeAlgebraIso_hom_eq_chain :
    (derivedBaseChangeAlgebraIso.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
        baseChangeA comparisonA hA).hom =
      comparisonR.app
          ((HomologicalComplex.single (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ) 0).obj
            ((ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R A)).obj
              (ModuleCat.of A (ULift.{max v uR uA uRp} A)))) ≫
        DerivedCategory.Q.map (algebraBaseChangeChain.{uR, uA, uRp, v} baseChangeR comparisonR
          baseChangeA comparisonA) := by
  rw [derivedBaseChangeAlgebraIso_hom_eq_single.{uR, uA, uRp, v} hTor baseChangeR comparisonR
    baseChangeA comparisonA]
  simp only [algebraBaseChangeChain, Functor.map_comp, Category.assoc]
  congr 3
  have h1 := ((ModuleCat.restrictScalars.{max v uR uA uRp}
    (algebraMap R' (TensorProduct R A R'))).mapDerivedCategoryFactors.inv.naturality
      ((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.extendScalars.{uA, max uA uRp, max v uR uA uRp}
            (algebraMap A (TensorProduct R A R'))) (ComplexShape.up ℤ) 0).app
          (ModuleCat.of A (ULift.{max v uR uA uRp} A))).hom)
  have h2 := ((ModuleCat.restrictScalars.{max v uR uA uRp}
    (algebraMap R' (TensorProduct R A R'))).mapDerivedCategoryFactors.inv.naturality
      ((HomologicalComplex.single (ModuleCat.{max v uR uA uRp} (TensorProduct R A R'))
          (ComplexShape.up ℤ) 0).map
          (extendScalarsULiftUnitIso.{uA, max uA uRp, max v uR uRp}
            (algebraMap A (TensorProduct R A R'))).hom))
  have h3 := Functor.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app
      (ModuleCat.restrictScalars.{max v uR uA uRp} (algebraMap R' (TensorProduct R A R')))
      (ModuleCat.of (TensorProduct R A R') (ULift.{max v uR uA uRp} (TensorProduct R A R')))
  dsimp only [Functor.comp_map] at h1 h2
  rw [← reassoc_of% h1]
  congr 1
  rw [← h3]
  exact ((reassoc_of% h2) _).symm

section Resolution

variable (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
  (p : P ⟶ algebraComplex.{max v uRp} (algebraMap R A))

/-- For `p : P ⟶ A` over `R`, the composite `R' ⊗_R P ⟶ R' ⊗_R A ⟶ A ⊗_R R'` over `R'`. -/
def baseChangeResolution :
    ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P ⟶
      algebraComplex.{max v uR}
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom :=
  ((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp} (algebraMap R R')).mapHomologicalComplex
      (ComplexShape.up ℤ)).map p ≫
    algebraBaseChangeChain.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA comparisonA

include hA hR in
/-- The comparison at `P`, followed by the class of `baseChangeResolution`, is the derived base
change of `p`, followed by the isomorphism with `A ⊗_R R'`. -/
theorem comparisonR_app_comp_Q_map_baseChangeResolution [QuasiIso p] :
    comparisonR.app P ≫ DerivedCategory.Q.map (baseChangeResolution.{uR, uA, uRp, v} baseChangeR
      comparisonR baseChangeA comparisonA P p) =
    baseChangeR.map (DerivedCategory.Q.map p) ≫
      (derivedBaseChangeAlgebraIso.{uR, uA, uRp, v} hTor baseChangeR comparisonR hR
        baseChangeA comparisonA hA).hom := by
  rw [derivedBaseChangeAlgebraIso_hom_eq_chain.{uR, uA, uRp, v} hTor baseChangeR comparisonR
    baseChangeA comparisonA, baseChangeResolution, DerivedCategory.Q.map_comp,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact (comparisonR.naturality p).symm

include hTor hA hR in
/-- The base change of a K-flat resolution of `A` is a quasi-isomorphism. -/
theorem quasiIso_baseChangeResolution [QuasiIso p]
    (hP : CochainComplex.KFlat.{uR, max v uA uRp} P) :
    QuasiIso (baseChangeResolution.{uR, uA, uRp, v} baseChangeR comparisonR baseChangeA
      comparisonA P p) := by
  have := CochainComplex.DerivedExtensionScalars.isIso_comparison_app_of_kFlat.{uR, uRp, max v uA}
    (algebraMap R R') baseChangeR comparisonR P hP
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  have h := comparisonR_app_comp_Q_map_baseChangeResolution.{uR, uA, uRp, v} hTor baseChangeR
    comparisonR baseChangeA comparisonA P p
  have : IsIso (comparisonR.app P ≫ DerivedCategory.Q.map (baseChangeResolution.{uR, uA, uRp, v}
      baseChangeR comparisonR baseChangeA comparisonA P p)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left (comparisonR.app P) _

end Resolution

end Dualizing
