/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorComparisonFactors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComparisonReduction
public import Preliminaries.MoreOnAlgebra.RestrictionIsoComputation
public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarRestrictionTransport

/-!
# The factors of the tensor comparison at a K-flat complex

`Dualizing.tensorComparisonCompatibility_of_kFlat` reduces the obligation
`Dualizing.TensorComparisonCompatibility` to the classes of K-flat complexes of `R`-modules.  At
such a class the four factors of `DCAG.CategoryTheory.BaseChange.tensorComparisonOfIso` are
`pf.inv`, `Θ.inv`, `Rf'` of `γ.hom` and `pf'.hom`, and three of them were not available in the
shape the comparison reads them:

* `Dualizing.derivedBaseChangeSquareIso` had no component formula at all — only the equation
  `Dualizing.derivedBaseChangeSquareIso_hom_app_comp_comparison` against the composite comparison
  along the bottom-and-right edge.  That comparison is invertible at a K-flat complex, by
  `DCAG.DerivedExtensionScalarsModelComp.isIso_compComparisonOfEq_app_of_kFlat`, so the
  equation determines the component there.
* `Dualizing.restrictionBaseChangeIsoGeneral_inv_app_q_obj` computes `Θ.inv` at the class of a
  complex of `A`-modules, while the comparison reads it at `Ff X`.
* `Dualizing.derivedExtendRestrictScalarsTensorIso_hom_app_q_obj` computes `pf'.hom` at the class
  of a K-flat complex of `R'`-modules, while the comparison reads it at `baseChangeR X`.

Both mismatches are transports along a comparison morphism that is invertible at a K-flat
complex, and the complexes that appear — the degreewise extensions of scalars of a K-flat complex
along `R → A` and along `R → R'` — are themselves K-flat, by
`CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars`.  This file records the two
invertibilities and the three component formulas.

## Main results

* `Dualizing.isIso_compComparisonOfEq_right_app_of_kFlat` and
  `Dualizing.derivedBaseChangeSquareIso_hom_app_q_obj` — **the component formula for the
  base-change square isomorphism** at the class of a K-flat complex, and the invertibility that
  makes the characterizing equation determine it.

## Implementation notes

No `@[stacks]` attribute is placed here: `Dualizing.TensorComparisonCompatibility` is still open,
so nothing in this file covers a tag.  What is closed is the availability of its factors in the
shape the comparison consumes them.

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
/-- **The composite comparison along the bottom-and-right edge of the square is invertible at a
K-flat complex.**  This is
`DCAG.DerivedExtensionScalarsModelComp.isIso_compComparisonOfEq_app_of_kFlat` at the two
edges `R → R'` and `R' → A ⊗_R R'`; it is what makes
`Dualizing.derivedBaseChangeSquareIso_hom_app_comp_comparison` determine the component of the
square isomorphism. -/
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

end
