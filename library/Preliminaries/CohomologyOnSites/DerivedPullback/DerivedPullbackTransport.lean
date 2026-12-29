/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfToposHom

/-!
# Transporting the derived pullback along an isomorphism of underived pullbacks

Let `h₁ h₂ : (Sh(C), O) ⟶ (Sh(C'), O')` be two morphisms of ringed topoi and let
`e : h₁^* ≅ h₂^*` be an isomorphism of the degreewise pullbacks of sheaves of modules. Both
derived pullbacks `Lh₁^*` and `Lh₂^*` of Tag 06YY are total left derived functors, and the
underived functors they derive are isomorphic through `e`, so the universal property gives a
canonical isomorphism `Lh₁^* ≅ Lh₂^*`.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackOnHomotopyIsoOfIso`: the isomorphism of
  the degreewise pullbacks followed by localization.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackIsoOfIso`: the induced isomorphism
  of derived pullbacks.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u w v' u' w'

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

open AlgebraicGeometry AlgebraicGeometry.RingedToposHom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (h₁ h₂ : RingedToposHom X Y)
  (e : h₁.toModulesHom.pullbackModules ≅ h₂.toModulesHom.pullbackModules)

/-- An isomorphism of degreewise pullbacks of sheaves of modules, read on the unbounded homotopy
categories and followed by localization. -/
def pullbackOnHomotopyIsoOfIso : pullbackOnHomotopy h₁ ≅ pullbackOnHomotopy h₂ :=
  Functor.isoWhiskerRight
    { hom := NatTrans.mapHomotopyCategory e.hom (ComplexShape.up ℤ)
      inv := NatTrans.mapHomotopyCategory e.inv (ComplexShape.up ℤ)
      hom_inv_id := by
        rw [← NatTrans.mapHomotopyCategory_comp, e.hom_inv_id,
          NatTrans.mapHomotopyCategory_id]
      inv_hom_id := by
        rw [← NatTrans.mapHomotopyCategory_comp, e.inv_hom_id,
          NatTrans.mapHomotopyCategory_id] }
    DerivedCategory.Qh

omit [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The component of `pullbackOnHomotopyIsoOfIso` at a complex `K` is the localization of the
component at `K` of `e.hom` applied degreewise. -/
@[simp]
theorem pullbackOnHomotopyIsoOfIso_hom_app
    (K : HomotopyCategory (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) :
    (pullbackOnHomotopyIsoOfIso h₁ h₂ e).hom.app K =
      DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory e.hom (ComplexShape.up ℤ)).app K) :=
  rfl

variable [(pullbackOnHomotopy h₁).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y))]
  [(pullbackOnHomotopy h₂).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y))]

/-- The isomorphism `Lh₁^* ≅ Lh₂^*` of derived pullbacks induced by an isomorphism `e` of the
underived pullbacks, given by the universal property of the total left derived functor. -/
def derivedPullbackIsoOfIso : derivedPullback h₁ ≅ derivedPullback h₂ :=
  Functor.leftDerivedNatIso (derivedPullback h₁) (derivedPullback h₂)
    (derivedPullbackComparison h₁) (derivedPullbackComparison h₂) (quasiIsoTarget (Y := Y))
    (pullbackOnHomotopyIsoOfIso h₁ h₂ e)

end DCAG.Cohomology.DerivedPullbackOfToposHom

end
