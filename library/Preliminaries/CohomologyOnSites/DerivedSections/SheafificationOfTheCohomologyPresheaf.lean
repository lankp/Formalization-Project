/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/
SheafificationOfTheCohomologyPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Preliminaries.Tags.StacksAttribute

/-!
# Sheafification of the cohomology presheaf on a ringed site

Let `(C, O)` be a ringed site and `K` an object of `D(O)`. The presheaf `U ↦ H^q(U, K)` is the
cohomology in degree `q` of the right derived functor of the forgetful functor from sheaves of
modules to presheaves of modules. The associated sheaf is the cohomology sheaf `H^q(K)`, naturally
in `K`.

## Main definitions

* `DCAG.Cohomology.SiteCohomologyPresheaf.derivedSectionsPresheaf`: the right derived functor of the
  forgetful functor.
* `DCAG.Cohomology.SiteCohomologyPresheaf.cohomologyPresheafEvaluationIso`: the value over `U` of
  the cohomology presheaf is `H^q(U, K)`.
* `DCAG.Cohomology.SiteCohomologyPresheaf.sheafificationCohomologyPresheafIso`: the sheaf associated
  to the cohomology presheaf is `H^q(K)`.

## References

* [Stacks Project, Tag 0BKV](https://stacks.math.columbia.edu/tag/0BKV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DCAG.Cohomology.SiteCohomologyPresheaf

universe u v w g

attribute [local instance] HasDerivedCategory.standard

section RingedSite

/-- The forgetful functor to presheaves of modules on the homotopy category, with values in the
derived category. -/
abbrev homotopySectionsPresheaf (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    HomotopyCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (.up ℤ) ⥤
      DerivedCategory (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :=
  letI : (SheafOfModules.forget.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Additive :=
    SheafOfModules.instAdditivePresheafOfModulesObjFunctorOppositeRingCatIsSheafForget
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  (SheafOfModules.forget.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomotopyCategory
    (.up ℤ) ⋙
    DerivedCategory.Qh

/-- The unbounded right derived functor of the forgetful functor from sheaves of modules to
presheaves of modules. Over an object `U` it is `RΓ(U, -)`. -/
abbrev derivedSectionsPresheaf (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(homotopySectionsPresheaf X).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (.up ℤ))] :
    DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      DerivedCategory (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :=
  (homotopySectionsPresheaf X).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (.up ℤ))

/-- The sheafification of presheaves of modules is additive. -/
instance additive_sheafification {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) [HasSheafify J AddCommGrpCat.{g}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{g}] :
    (PresheafOfModules.sheafification (𝟙 R.obj) :
      PresheafOfModules.{g} R.obj ⥤ SheafOfModules.{g} R).Additive :=
  HypercohomologyEdge.sheafification_additive R

/-- The sheafification of presheaves of modules preserves finite colimits. -/
instance preservesFiniteColimits_sheafification {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
    [HasSheafify J AddCommGrpCat.{g}] [J.WEqualsLocallyBijective AddCommGrpCat.{g}] :
    PreservesFiniteColimits (PresheafOfModules.sheafification (𝟙 R.obj) :
      PresheafOfModules.{g} R.obj ⥤ SheafOfModules.{g} R) :=
  HypercohomologyEdge.sheafification_preservesFiniteColimits R

/-- The sheaf associated to the cohomology of the complex of presheaves underlying a complex of
sheaves of modules is the cohomology sheaf of that complex. -/
def homotopySheafificationHomologyIso (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (q : ℤ) :
    (homotopySectionsPresheaf X ⋙
      DerivedCategory.homologyFunctor (PresheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q) ⋙
        PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ≅
      HomotopyCategory.homologyFunctor (SheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (.up ℤ) q :=
  HypercohomologyEdge.homotopySheafificationHomologyIso
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) q

end RingedSite

section AssociatedSheaf

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The cohomology functor on the derived category is the right derived functor of the cohomology
functor on the homotopy category. -/
theorem isRightDerivedFunctor_homologyFunctor (q : ℤ) :
    (DerivedCategory.homologyFunctor (SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q).IsRightDerivedFunctor
      (DerivedCategory.homologyFunctorFactorsh (SheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q).inv
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (.up ℤ)) :=
  HypercohomologyEdge.isRightDerivedFunctor_homologyFunctor
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) q

variable [IsGrothendieckAbelian.{g} (SheafOfModules.{w}
  (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]

/-- The sheaf associated to the presheaf `U ↦ H^q(U, K)` is the cohomology sheaf `H^q(K)`, naturally
in `K`. This is part of [Stacks, Tag 0BKV]. -/
@[stacks 0BKV "associated sheaf"]
def sheafificationCohomologyPresheafIso (q : ℤ) :
    derivedSectionsPresheaf X ⋙
          DerivedCategory.homologyFunctor (PresheafOfModules.{w}
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q ⋙
          PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) ≅
        DerivedCategory.homologyFunctor (SheafOfModules.{w}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) q :=
  HypercohomologyEdge.sheafificationCohomologyPresheafIso
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O) q

end AssociatedSheaf

section Evaluation

open DCAG.Cohomology.Localization

/-- The functor of sections over `U` of presheaves of modules, with values in abelian groups. -/
abbrev presheafSections (X : RingedSite.{u, u, u}) (U : X.C) :
    PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj ⥤ AddCommGrpCat.{u} :=
  PresheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj (Opposite.op U) ⋙
    forget₂ (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj
      (Opposite.op U))) AddCommGrpCat.{u}

/-- The value over `U` of the cohomology presheaf of `K` in degree `q` is `H^q(U, K)`, naturally in
`K`. This is part of [Stacks, Tag 0BKV]. -/
@[stacks 0BKV "values on objects"]
def cohomologyPresheafEvaluationIso (X : RingedSite.{u, u, u}) (U : X.C) (q : ℤ) :
    derivedSectionsPresheaf X ⋙
        DerivedCategory.homologyFunctor (PresheafOfModules.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q ⋙
        PresheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj
          (Opposite.op U) ⋙
        forget₂ (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj
          (Opposite.op U))) AddCommGrpCat.{u} ≅
      derivedSectionsOverObject X U ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} q :=
  let : (SheafOfModules.forget.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Additive :=
    SheafOfModules.instAdditivePresheafOfModulesObjFunctorOppositeRingCatIsSheafForget
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  Functor.rightDerivedNatIso _ _
    (Functor.whiskerRight ((homotopySectionsPresheaf X).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ)))
      (DerivedCategory.homologyFunctor (PresheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) q ⋙
        presheafSections X U))
    (Functor.whiskerRight ((homotopySectionsOverObject X U).totalRightDerivedUnit
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ)))
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q))
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))
    (DCAG.Homology.derivedSourceIso (SheafOfModules.forget.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (presheafSections X U) q)

end Evaluation

end DCAG.Cohomology.SiteCohomologyPresheaf

end
