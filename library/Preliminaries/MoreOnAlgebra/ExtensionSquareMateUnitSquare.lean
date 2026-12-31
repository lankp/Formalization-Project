/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ExtensionSquareMateUnitSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.RestrictionIsoComputation
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ComparisonMateDualizing
public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMate

/-!
# The composite comparisons of the base-change square at a complex

For ring maps `R → A` and `R → R'`, the two composite comparisons of models of derived extension of
scalars, along `R → R' → A ⊗_R R'` and `R → A → A ⊗_R R'`, at a cochain complex.

## Main results

* `Dualizing.compComparisonOfEq_app_eq_right`, `Dualizing.compComparisonOfEq_app_eq_left`: the
  composite comparison at a complex is the second model applied to the first comparison, followed by
  the second comparison and the composition isomorphism of complexes.

## References

* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 065Z](https://stacks.math.columbia.edu/tag/065Z)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

open RingTheory.TorIndependence (extendScalarsCompInvOfEq)

universe uR uA uRp v

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] extendScalarsAdditiveOfRingHom
attribute [local instance_reducible] CochainComplex.extendScalarsLarge

variable {R : Type uR} {A : Type uA} {R' : Type uRp} [CommRing R] [CommRing A] [CommRing R']
  [Algebra R A] [Algebra R R']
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
  (Ff : DerivedCategory (ModuleCat.{max v uR uA uRp} R) ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} A))
  (alphaf : DerivedCategory.Q ⋙ Ff ⟶
    (ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
      (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (Fi : DerivedCategory (ModuleCat.{max v uR uA uRp} R') ⥤
    DerivedCategory (ModuleCat.{max v uR uA uRp} (TensorProduct R A R')))
  (alphai : DerivedCategory.Q ⋙ Fi ⟶
    (ModuleCat.extendScalars.{uRp, max uA uRp, max v uR uA uRp}
      (Algebra.TensorProduct.includeRight :
        R' →ₐ[R] TensorProduct R A R').toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

/-- The composite comparison along `R → R' → A ⊗_R R'` at a cochain complex. -/
theorem compComparisonOfEq_app_eq_right (hcc : R →+* TensorProduct R A R')
    (hfg : (Algebra.TensorProduct.includeRight :
        R' →ₐ[R] TensorProduct R A R').toRingHom.comp (algebraMap R R') = hcc)
    (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    (DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{uR, uRp,
        max uA uRp, max v uA, max v uR uA uRp + 1, max v uR uA uRp + 1, max v uR uA uRp + 1}
        (algebraMap R R')
        (Algebra.TensorProduct.includeRight : R' →ₐ[R] TensorProduct R A R').toRingHom
        baseChangeR comparisonR Fi alphai hcc hfg).app P =
      Fi.map (comparisonR.app P) ≫
        alphai.app (((ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp}
          (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex
            (extendScalarsCompInvOfEq.{uR, uRp, max uA uRp, max v uA} (algebraMap R R')
              (Algebra.TensorProduct.includeRight :
                R' →ₐ[R] TensorProduct R A R').toRingHom hcc hfg)
            (ComplexShape.up ℤ)).app P) := by
  subst hfg
  simp only [comp_obj, AlgHom.toRingHom_eq_coe,
    DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq,
    DCAG.DerivedExtensionScalarsModelComp.compComparison, eqToHom_naturality, eqToHom_refl,
    Category.id_comp, NatTrans.comp_app, extendScalarsCompInvOfEq]
  rfl

/-- The composite comparison along `R → A → A ⊗_R R'` at a cochain complex. -/
theorem compComparisonOfEq_app_eq_left (hcc : R →+* TensorProduct R A R')
    (hfg : (algebraMap A (TensorProduct R A R')).comp (algebraMap R A) = hcc)
    (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ) :
    (DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{uR, uA,
        max uA uRp, max v uRp, max v uR uA uRp + 1, max v uR uA uRp + 1, max v uR uA uRp + 1}
        (algebraMap R A) (algebraMap A (TensorProduct R A R'))
        Ff alphaf baseChangeA comparisonA hcc hfg).app P =
      baseChangeA.map (alphaf.app P) ≫
        comparisonA.app (((ModuleCat.extendScalars.{uR, uA, max v uR uA uRp}
          (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex
            (extendScalarsCompInvOfEq.{uR, uA, max uA uRp, max v uRp} (algebraMap R A)
              (algebraMap A (TensorProduct R A R')) hcc hfg)
            (ComplexShape.up ℤ)).app P) := by
  subst hfg
  simp only [comp_obj, DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq,
    DCAG.DerivedExtensionScalarsModelComp.compComparison, eqToHom_refl, Category.comp_id,
    NatTrans.comp_app, extendScalarsCompInvOfEq]
  rfl

end Dualizing
