/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/QuasiCoherentDerived/DirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings,
proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits

/-!
# Direct sums in the derived category with quasi-coherent cohomology

For a scheme `X`, the full subcategory of `D(𝒪_X)` of the objects whose cohomology sheaves are
quasi-coherent in every degree has arbitrary direct sums.

## Main definitions

* `AlgebraicGeometry.QuasicoherentDerivedCategory`: the full subcategory of `D(𝒪_X)` of the objects
  with quasi-coherent cohomology.

## Main results

* `AlgebraicGeometry.hasCoproducts_quasicoherentDerivedCategory`: it has arbitrary coproducts.

## References

* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- The full subcategory of the derived category of `𝒪_X`-modules consisting of objects whose
cohomology sheaves are quasi-coherent in every degree.  See also [SGA 4, XVII 5.5.32]. -/
abbrev QuasicoherentDerivedCategory (X : Scheme.{u}) : Type (u + 1) :=
  (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory

/-- The derived category of `𝒪_X`-modules with quasi-coherent cohomology has direct sums
([Stacks, Tag 08DT]). -/
@[stacks 08DT]
instance hasCoproducts_quasicoherentDerivedCategory (X : Scheme.{u}) :
    HasCoproducts.{u} (QuasicoherentDerivedCategory X) := by
  let P := SheafOfModules.isQuasicoherent X.ringCatSheaf
  have (I : Type u) : P.IsClosedUnderColimitsOfShape (Discrete I) :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape X
  let A := SheafOfModules.{u} X.ringCatSheaf
  have hH (I : Type u) (n : ℤ) :
      PreservesColimitsOfShape (Discrete I) (DerivedCategory.homologyFunctor A n) := by
    let : PreservesColimitsOfShape (Discrete I) (DerivedCategory.Q (C := A)) :=
      DCAG.Injectives.derivedCategoryQ_preservesCoproducts A I
    let := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor
      (A := A) (J := Discrete I) (ComplexShape.up ℤ) n
    have : PreservesColimitsOfShape (Discrete I)
        (DerivedCategory.Q (C := A) ⋙ DerivedCategory.homologyFunctor A n) :=
      preservesColimitsOfShape_of_natIso (DerivedCategory.homologyFunctorFactors A n).symm
    exact CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp
      (DerivedCategory.Q (C := A)) (DerivedCategory.homologyFunctor A n) I
  let Q := DerivedCategoryB.derivedCategoryB P
  have (I : Type u) : Q.IsClosedUnderColimitsOfShape (Discrete I) :=
    ⟨fun _ ⟨c⟩ n ↦
      have := hH I n
      P.prop_of_isColimit
        (isColimitOfPreserves (DerivedCategory.homologyFunctor A n) c.isColimit)
        (fun j ↦ c.prop_diag_obj j n)⟩
  intro I
  have : HasColimitsOfShape (Discrete I) (DerivedCategory A) :=
    DCAG.Injectives.hasCoproducts_derivedCategory A I
  exact hasColimitsOfShape_of_closedUnderColimits (Discrete I) Q

end AlgebraicGeometry

end
