/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/CanonicalDerivedTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
import Mathlib.CategoryTheory.Generator.Preadditive
import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.UnboundedDerivedPushforward
public import Preliminaries.ModulesOnSites.Colimits
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction

/-!
# The canonical relative Mayer–Vietoris triangle

Every additive functor between the module categories of two ringed spaces has a right derived
functor on the unbounded derived category.  With these the relative Mayer–Vietoris triangle depends
only on the morphism and the cover.

## Main definitions

* `canonicalRightDerived F`: the right derived functor `D(𝒪_X) ⥤ D(𝒪_Y)`.
* `canonicalPushforwardTriangle`: the relative Mayer–Vietoris triangle of a cover by two open
  immersions.

## Main results

* `canonicalPushforwardTriangle_distinguished`: it is distinguished.

## References

* [Stacks Project, Tag 08HZ](https://stacks.math.columbia.edu/tag/08HZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Cohomology.RelativeMayerVietoris

attribute [local instance] HasDerivedCategory.standard

section Canonical

variable {X Y : RingedSpace.{u, u}}
  (F : SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Y))
  [F.Additive]

/-- Every additive functor on modules has a right derived functor on the unbounded derived
category. -/
instance homotopyToDerived_hasRightDerivedFunctor :
    (homotopyToDerived F).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :=
  have : (homotopyToDerived F).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, u + 1, u, u + 1, u + 1, u + 1} (homotopyToDerived F)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective X)).1
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- The canonical right derived functor `RF : D(𝒪_X) ⥤ D(𝒪_Y)` of an additive functor `F` on
modules: the total right derived functor of `F` applied degreewise. -/
def canonicalRightDerived :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) :=
  (homotopyToDerived F).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))

/-- The canonical comparison from the degreewise image of a complex to the canonical right
derived functor. -/
def canonicalRightDerivedUnit :
    homotopyToDerived F ⟶ DerivedCategory.Qh ⋙ canonicalRightDerived F :=
  (homotopyToDerived F).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))

/-- The canonical right derived functor, with its canonical comparison, is a right derived
functor. -/
instance canonicalRightDerived_isRightDerivedFunctor :
    (canonicalRightDerived F).IsRightDerivedFunctor (canonicalRightDerivedUnit F)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :=
  inferInstanceAs
    (((homotopyToDerived F).totalRightDerived DerivedCategory.Qh
        _).IsRightDerivedFunctor
      ((homotopyToDerived F).totalRightDerivedUnit DerivedCategory.Qh _) _)

end Canonical

section Triangle

attribute [local instance 2000] CategoryTheory.Abelian.hasBinaryBiproducts

variable {X Y U V W : RingedSpace.{u, u}} (f : X ⟶ Y)
  (iU : U ⟶ X) (iV : V ⟶ X) (iW : W ⟶ X)
  [SheafedSpace.IsOpenImmersion iU] [SheafedSpace.IsOpenImmersion iV]
  [SheafedSpace.IsOpenImmersion iW]
  (cover : Set.range iU.hom.base ∪ Set.range iV.hom.base = Set.univ)
  (intersection : Set.range iW.hom.base = Set.range iU.hom.base ∩ Set.range iV.hom.base)

/-- The relative Mayer--Vietoris triangle of a cover by two open immersions at an object `E` of
`D(𝒪_X)`: the triangle `Rf_*E ⟶ Ra_*(E|_U) ⊞ Rb_*(E|_V) ⟶ Rc_*(E|_{U ∩ V}) ⟶ (Rf_*E)⟦1⟧`
built from the canonical right derived functors and the canonical relative Mayer--Vietoris
sequence. -/
def canonicalPushforwardTriangle
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    Triangle (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :=
  pushforwardTriangle f iU iV iW
    (relativeMayerVietorisSequence f iU iV iW cover intersection)
    (canonicalRightDerived (modulePushforward f))
    (canonicalRightDerived (restrictedPushforwardAlong f iU))
    (canonicalRightDerived (restrictedPushforwardAlong f iV))
    (canonicalRightDerived (restrictedPushforwardAlong f iW))
    (canonicalRightDerivedUnit (modulePushforward f))
    (canonicalRightDerivedUnit (restrictedPushforwardAlong f iU))
    (canonicalRightDerivedUnit (restrictedPushforwardAlong f iV))
    (canonicalRightDerivedUnit (restrictedPushforwardAlong f iW)) E

/-- The canonical relative Mayer--Vietoris triangle is distinguished. -/
@[stacks 08HZ "for the canonical derived functors"]
theorem canonicalPushforwardTriangle_distinguished
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    canonicalPushforwardTriangle f iU iV iW cover intersection E ∈
      distTriang (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :=
  pushforwardTriangle_distinguished f iU iV iW _ _ _ _ _ _ _ _ _ E

/-- The first vertex of the canonical relative Mayer--Vietoris triangle is `Rf_*E`. -/
theorem canonicalPushforwardTriangle_obj₁
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (canonicalPushforwardTriangle f iU iV iW cover intersection E).obj₁ =
      (canonicalRightDerived (modulePushforward f)).obj E :=
  pushforwardTriangle_obj₁ f iU iV iW _ _ _ _ _ _ _ _ _ E

/-- The second vertex of the canonical relative Mayer--Vietoris triangle is the biproduct of the
two restricted direct images. -/
theorem canonicalPushforwardTriangle_obj₂
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (canonicalPushforwardTriangle f iU iV iW cover intersection E).obj₂ =
      ((canonicalRightDerived (restrictedPushforwardAlong f iU)).obj E ⊞
        (canonicalRightDerived (restrictedPushforwardAlong f iV)).obj E) :=
  pushforwardTriangle_obj₂ f iU iV iW _ _ _ _ _ _ _ _ _ E

/-- The third vertex of the canonical relative Mayer--Vietoris triangle is the direct image
restricted to the intersection of the two members of the cover. -/
theorem canonicalPushforwardTriangle_obj₃
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (canonicalPushforwardTriangle f iU iV iW cover intersection E).obj₃ =
      (canonicalRightDerived (restrictedPushforwardAlong f iW)).obj E :=
  pushforwardTriangle_obj₃ f iU iV iW _ _ _ _ _ _ _ _ _ E

end Triangle

end DCAG.Cohomology.RelativeMayerVietoris

end
