/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeCohomologyDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.QuasiCoherentAdjoint.HomologyCoproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.Duality.CompactGeneration.HomologyDirectSums

/-!
# Derived restriction of scalars preserves direct sums

For an algebra `A` over a commutative ring `R`, the functor `D(A) ⥤ D(R)` that restriction of
scalars induces preserves direct sums.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Functor

universe u w

namespace RingTheory.TorIndependence

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- Restriction of scalars, on derived categories, preserves direct sums. -/
theorem preservesColimitsOfShape_mapDerivedCategory_restrictScalars (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (ModuleCat.restrictScalars.{u} (algebraMap R A)).mapDerivedCategory := by
  let F := ModuleCat.restrictScalars.{u} (algebraMap R A)
  let : PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := ModuleCat.{u} A)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (ModuleCat.{u} A) J
  let : PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := ModuleCat.{u} R)) :=
    DCAG.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts (ModuleCat.{u} R) J
  have hcomp : PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.Q (C := ModuleCat.{u} A) ⋙ F.mapDerivedCategory) :=
    (preservesColimitsOfShape_iff_of_natIso F.mapDerivedCategoryFactors).2 inferInstance
  exact CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp
    (DerivedCategory.Q (C := ModuleCat.{u} A)) F.mapDerivedCategory J

end RingTheory.TorIndependence
