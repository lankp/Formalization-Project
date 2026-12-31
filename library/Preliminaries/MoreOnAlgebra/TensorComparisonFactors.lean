/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorComparisonFactors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.MoreOnAlgebra.AlgebraActionTensorComparison
public import Preliminaries.MoreOnAlgebra.BaseChangeSquareModels
public import Preliminaries.MoreOnAlgebra.ComparisonMateDualizing
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnitSquare
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeBridge
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeIdentification
public import Preliminaries.MoreOnAlgebra.TensorComparisonReduction
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport

/-!
# Base change in two steps at a K-flat complex

Let `R → A` and `R → R'` be homomorphisms of commutative rings. The morphism from the derived base
change of a complex of `R`-modules along `R → R' → A ⊗_R R'`, taken in two steps, to the base change
of the complex is an isomorphism for K-flat complexes.

## Main results

* `Dualizing.isIso_compComparisonOfEq_right_app_of_kFlat`: the statement above.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor DCAG.DerivedHom

namespace Dualizing

universe uR uA uRp v

attribute [local instance] HasDerivedCategory.standard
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

variable [hf : Ff.IsLeftDerivedFunctor alphaf
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]
  [hA : baseChangeA.IsLeftDerivedFunctor comparisonA
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} A) (ComplexShape.up ℤ))]
  [hR : baseChangeR.IsLeftDerivedFunctor comparisonR
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R) (ComplexShape.up ℤ))]
  [hi : Fi.IsLeftDerivedFunctor alphai
    (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp} R') (ComplexShape.up ℤ))]

include hR hi in
/-- Let `P` be a K-flat complex of `R`-modules. The morphism from the derived base change of `P`
along `R → R' → A ⊗_R R'` to the base change of the complex `P` is an isomorphism. -/
theorem isIso_compComparisonOfEq_right_app_of_kFlat
    (P : CochainComplex (ModuleCat.{max v uR uA uRp} R) ℤ)
    (hP : CochainComplex.KFlat.{uR, max v uA uRp} P) :
    IsIso ((DCAG.DerivedExtensionScalarsModelComp.compComparisonOfEq.{uR, uRp,
      max uA uRp, max v uA, max v uR uA uRp + 1, max v uR uA uRp + 1,
      max v uR uA uRp + 1}
      (algebraMap R R')
      (Algebra.TensorProduct.includeRight :
        R' →ₐ[R] TensorProduct R A R').toRingHom
      baseChangeR comparisonR Fi alphai
      (algebraMap R (TensorProduct R A R'))
      algebraMap_tensorProduct_comp_right).app P) :=
  @DCAG.DerivedExtensionScalarsModelComp.isIso_compComparisonOfEq_app_of_kFlat.{uR,
      uRp, max uA uRp, max v uA, max v uR uA uRp + 1, max v uR uA uRp + 1,
      max v uR uA uRp + 1}
    R R' (TensorProduct R A R') _ _ _ _ _ _
    (algebraMap R R')
    (Algebra.TensorProduct.includeRight :
      R' →ₐ[R] TensorProduct R A R').toRingHom
    baseChangeR comparisonR Fi alphai hR hi
    (algebraMap R (TensorProduct R A R'))
    algebraMap_tensorProduct_comp_right P hP

end Dualizing
