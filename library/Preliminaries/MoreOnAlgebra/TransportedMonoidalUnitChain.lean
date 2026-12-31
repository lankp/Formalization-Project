/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TransportedMonoidalUnitChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.Categories.Adjunction.UniqueCompApp
public import Preliminaries.MoreOnAlgebra.ScalarLiftExtendComparisonValue
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorMonoidalTransport

/-!
# The unit of extension of scalars on a tensor product of complexes

Let `f : R → A` be a homomorphism of commutative rings and `f'` its lift to `ULift R → ULift A`.
Extension of scalars along `f'` is compatible with tensor products of complexes, and
`transportedMonoidalInv` is the inverse of that isomorphism, obtained from the one for `f`. The unit
of extension of scalars along `f'`, followed by this inverse, is computed by the unit for the lift
of scalars.

## Main definitions

* `CochainComplex.DerivedTensor.transportedMonoidalInvTail`: the inverse without its first factor.

## Main results

* `CochainComplex.DerivedTensor.unit_comp_restrict_transportedMonoidalInv`: the formula.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex.ExtendScalars

universe uR uA v

namespace CochainComplex.DerivedTensor

attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- Let `φ ⊣ ψ` be an adjunction with unit `η` and `g : X ⟶ Y`. Then `η_X`, followed by `ψ` of a
composition that begins with `φ(g)`, is `g`, followed by `η_Y` and `ψ` of the rest. -/
private theorem unitMapCompTail {C : Type*} {D : Type*} [Category* C] [Category* D]
    {φ : C ⥤ D} {ψ : D ⥤ C} (adj : φ ⊣ ψ) {X Y : C} (g : X ⟶ Y) {P P' Z : D}
    (c : φ.obj Y ⟶ P) (tl : P ⟶ P') (u : P' ⟶ Z) {s : Y ⟶ ψ.obj P}
    (hs : adj.unit.app Y ≫ ψ.map c = s) :
    adj.unit.app X ≫ ψ.map (((φ.map g ≫ c) ≫ tl) ≫ u) = g ≫ s ≫ ψ.map (tl ≫ u) := by
  subst hs
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc, adj.unit_naturality g, Category.assoc]

/-- The inverse `transportedMonoidalInv` of the compatibility of extension of scalars with tensor
products, without its first factor. -/
def transportedMonoidalInvTail (K L : CochainComplex (ModuleCat.{max uR uA v} R) ℤ)
    (e : tensorComplex.{uA, max uR v}
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, v} f).obj (tensorComplex.{uR, max uA v} K L)) :
    ((scalarLiftFunctor.{uA, max uR v} A).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj (tensorComplex.{uR, max uA v} K L)) ⟶
      (mapCochainComplex.{max uR uA v} (liftRingHom.{uR, uA, v} f)).obj
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ⊗
        (mapCochainComplex.{max uR uA v} (liftRingHom.{uR, uA, v} f)).obj
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L) :=
  (((scalarLiftFunctor.{uA, max uR v} A).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso e).inv ≫
    (restrictScalarsTensorComplexIso
        (ULift.ringEquiv : ULift.{max uR uA v} A ≃+* A)
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj L)).inv ≫
      (MonoidalCategory.tensorIso (extendScalarsLiftChainIso.{uR, uA, v} f K)
        (extendScalarsLiftChainIso.{uR, uA, v} f L)).inv

/-- The unit of extension of scalars at the tensor product of the lifts of `K` and `L`, followed by
`transportedMonoidalInv` and a morphism `u`, is the isomorphism of the tensor product of the lifts
with the lift of `K ⊗ L`, followed by the unit `m ↦ 1 ⊗ m` for `K ⊗ L`, by
`transportedMonoidalInvTail` and by `u`. -/
theorem unit_comp_restrict_transportedMonoidalInv
    (K L : CochainComplex (ModuleCat.{max uR uA v} R) ℤ)
    (e : tensorComplex.{uA, max uR v}
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, v} f).obj (tensorComplex.{uR, max uA v} K L))
    {Z : CochainComplex (ModuleCat.{max uR uA v} (ULift.{max uR uA v} A)) ℤ}
    (u : (mapCochainComplex.{max uR uA v} (liftRingHom.{uR, uA, v} f)).obj
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ⊗
        (mapCochainComplex.{max uR uA v} (liftRingHom.{uR, uA, v} f)).obj
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L) ⟶ Z) :
    ((ModuleCat.extendRestrictScalarsAdj.{max uR uA v}
            (liftRingHom.{uR, uA, v} f)).mapHomologicalComplex (ComplexShape.up ℤ)).unit.app
          ((((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K) ⊗
            (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj L)) ≫
        ((ModuleCat.restrictScalars.{max uR uA v}
            (liftRingHom.{uR, uA, v} f)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (transportedMonoidalInv.{uR, uA, v} f K L e ≫ u) =
      (restrictScalarsTensorComplexIso
            (ULift.ringEquiv : ULift.{max uR uA v} R ≃+* R) K L).hom ≫
        DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain.{uR, uA, v} f
            (tensorComplex.{uR, max uA v} K L) ≫
          ((ModuleCat.restrictScalars.{max uR uA v}
              (liftRingHom.{uR, uA, v} f)).mapHomologicalComplex (ComplexShape.up ℤ)).map
            (transportedMonoidalInvTail.{uR, uA, v} f K L e ≫ u) :=
  unitMapCompTail _ _ _ _ _
    (DCAG.DerivedHom.BaseChange.scalarLiftExtendUnitChain_eq.{uR, uA, v} f
      (tensorComplex.{uR, max uA v} K L))

end CochainComplex.DerivedTensor
