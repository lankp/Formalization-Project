/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/ScalarLiftExtendComparisonValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology
public import Preliminaries.MoreOnAlgebra.ScalarLiftUnitChain
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeExtendScalarsLift

/-!
# The isomorphism of lifted and extended scalars by its transpose

Let `f : R → A` be a homomorphism of commutative rings and `L` a complex of `R`-modules. The lift of
scalars to `ULift R`, followed by extension of scalars, is extension of scalars, followed by the
lift. The isomorphism is the unique morphism whose transpose under extension and restriction of
scalars is `m ↦ 1 ⊗ m`.

## Main results

* `DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain_eq`: the transpose of the isomorphism is
  `m ↦ 1 ⊗ m`.
* `DCAG.DerivedHom.BaseChange.eq_extendScalarsLiftChainIso`: it is the only such morphism.

## References

* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.DerivedTensor

namespace DCAG.DerivedHom.BaseChange

universe uR uA uM

attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- The transpose of `extendScalarsLiftChainIso` under extension and restriction of scalars is the
morphism `m ↦ 1 ⊗ m`. -/
theorem scalarLiftExtendUnitChain_eq (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ) :
    ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
            (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app
          (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L) ≫
        ((ModuleCat.restrictScalars.{max uR uA uM}
            (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (extendScalarsLiftChainIso.{uR, uA, uM} f L).hom =
      scalarLiftExtendUnitChain.{uR, uA, uM} f L := by
  refine HomologicalComplex.hom_ext _ _ (fun n ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext (fun m ↦ ?_))
  exact extendScalarsLiftNatIso_hom_app_one_tmul.{uR, uA, uM} f (L.X n) m

/-- A morphism whose transpose is `m ↦ 1 ⊗ m` is `extendScalarsLiftChainIso`. -/
theorem eq_extendScalarsLiftChainIso (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (c₀ : ((ModuleCat.extendScalars.{max uR uA uM, max uR uA uM, max uR uA uM}
            (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L) ⟶
        ((scalarLiftFunctor.{uA, max uR uM} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((extensionOfScalarsCochain.{uR, uA, uM} f).obj L))
    (hc : ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
              (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app
            (((scalarLiftFunctor.{uR, max uA uM} R).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj L) ≫
          ((ModuleCat.restrictScalars.{max uR uA uM}
              (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex (ComplexShape.up ℤ)).map c₀ =
        scalarLiftExtendUnitChain.{uR, uA, uM} f L) :
    c₀ = (extendScalarsLiftChainIso.{uR, uA, uM} f L).hom := by
  refine (((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM}
      (liftRingHom.{uR, uA, uM} f)).mapHomologicalComplex
    (ComplexShape.up ℤ)).homEquiv _ _).injective ?_
  refine (Adjunction.homEquiv_unit _ _ _ _).trans (hc.trans ?_)
  exact (scalarLiftExtendUnitChain_eq.{uR, uA, uM} f L).symm.trans
    (Adjunction.homEquiv_unit _ _ _ _).symm

end DCAG.DerivedHom.BaseChange
