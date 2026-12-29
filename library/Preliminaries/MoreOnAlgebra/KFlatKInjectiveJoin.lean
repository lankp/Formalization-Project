/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/KFlatKInjectiveJoin.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.RestrictionIsoComputation
public import Preliminaries.MoreOnAlgebra.TensorMateFormula
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorInvertibleScalar

/-!
# Joining the K-flat and the K-injective description of one object

The descended change-of-rings comparison for derived Hom,
`DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso`, is a natural isomorphism on all of
`D(R)ᵒᵖ × D(A)`, and `DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso_hom_app` computes its
component at a pair `(Q K, Q J)` with `K` K-flat over `R` and `J` K-injective over `A`, where the
representative comparison `DCAG.DerivedHom.BaseChange.derivedHomChangeOfRingsModelIso` is
defined. This file computes the components at an arbitrary pair by naturality, and in particular
at a pair whose covariant variable is given by its K-flat description `A ⊗_R X` for a K-flat
complex `X` of `R`-modules.

## Main results

* `DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso_inv_app_of_iso`: the same statement for
  the inverse component.

## References

* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 090Y](https://stacks.math.columbia.edu/tag/090Y)
* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.DerivedHom.BaseChange

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
  (α : DerivedCategory.Q ⋙ F ⟶
    CochainComplex.extendScalarsLarge.{u, u, u} f ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))]

/-- A natural transformation on `Cᵒᵖ × D` is recovered at `(X, Y)` from its component at `(X', Y')`
by conjugating with isomorphisms `X ≅ X'` and `Y ≅ Y'`. -/
private theorem app_eq_map_comp_app_comp_map_of_iso {C D E : Type*} [Category C] [Category D]
    [Category E] {G H : Cᵒᵖ × D ⥤ E} (τ : G ⟶ H) {X X' : C} {Y Y' : D} (eX : X ≅ X')
    (eY : Y ≅ Y') :
    τ.app (Opposite.op X, Y) = G.map (CategoryTheory.Prod.mkHom eX.inv.op eY.hom) ≫
      τ.app (Opposite.op X', Y') ≫ H.map (CategoryTheory.Prod.mkHom eX.hom.op eY.inv) := by
  have hid : (CategoryTheory.Prod.mkHom eX.inv.op eY.hom :
      (Opposite.op X, Y) ⟶ (Opposite.op X', Y')) ≫
      CategoryTheory.Prod.mkHom eX.hom.op eY.inv = 𝟙 _ := by
    apply Prod.ext
    · exact Quiver.Hom.unop_inj (by simp)
    · simp
  rw [← Category.assoc, τ.naturality, Category.assoc, ← Functor.map_comp, hid,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The inverse component of the descended change-of-rings comparison at an arbitrary pair.**
With the data of `DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso_hom_app_of_iso`, the
inverse component at `(X, Y)` is the inverse of the representative comparison, conjugated by the
same two isomorphisms in the opposite order. -/
theorem modelRestrictScalarsNatIso_inv_app_of_iso
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
    (I : CochainComplex (ModuleCat.{u} R) ℤ) [J.IsKInjective] [I.IsKInjective]
    (q : (CochainComplex.restrictScalarsLarge.{u, u, u} f).obj J ⟶ I) [QuasiIso q]
    (hK : K.KFlat) {X : DerivedCategory (ModuleCat.{u} R)}
    {Y : DerivedCategory (ModuleCat.{u} A)}
    (eX : X ≅ DerivedCategory.Q.obj K) (eY : Y ≅ DerivedCategory.Q.obj J) :
    (modelRestrictScalarsNatIso f F α).inv.app (Opposite.op X, Y) =
      (homRestrictTarget f F).map (CategoryTheory.Prod.mkHom eX.inv.op eY.hom) ≫
        (derivedHomChangeOfRingsModelIso f F α K J I q hK).inv ≫
          (homRestrictSource f).map (CategoryTheory.Prod.mkHom eX.hom.op eY.inv) := by
  have hrep : (modelRestrictScalarsNatIso f F α).inv.app
      (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J) =
      (derivedHomChangeOfRingsModelIso f F α K J I q hK).inv :=
    (Iso.inv_eq_inv (Iso.app (modelRestrictScalarsNatIso f F α)
        (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J))
      (derivedHomChangeOfRingsModelIso f F α K J I q hK)).2
      (modelRestrictScalarsNatIso_hom_app f F α K J I q hK)
  rw [app_eq_map_comp_app_comp_map_of_iso _ eX eY, hrep]

end DCAG.DerivedHom.BaseChange

end
