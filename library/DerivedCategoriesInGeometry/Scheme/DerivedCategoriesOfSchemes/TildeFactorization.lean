/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/TildeFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.DerivedQCoh.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Grothendieck

/-!
# Derived sheafification factors through the derived category of quasi-coherent modules

For a commutative ring `R` the functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` induced by `M ↦ M̃` is the
equivalence `D(R) ≌ D(QCoh(𝒪_{Spec R}))` followed by the comparison functor
`D(QCoh(𝒪_{Spec R})) ⥤ D_QCoh(𝒪_{Spec R})` of [Stacks, Tag 06VT]. So it is an equivalence if and
only if the comparison functor is.

## Main definitions

* `DCAG.DerivedQCoh.hasDerivedCategoryQuasicoherent`: the locally small derived category of
  `QCoh(𝒪_X)`.
* `DCAG.DerivedQCoh.derivedTildeEquivCompComparisonIso`: the factorization.

## Main results

* `DCAG.DerivedQCoh.derivedTilde_isEquivalence_iff_comparison`: the two functors are equivalences
  together.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

-- The locally small models of `D(R)` and of `D(𝒪_X)`, not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u

namespace DCAG.DerivedQCoh

/-- The locally small derived category of the quasi-coherent `𝒪_X`-modules, a Grothendieck abelian
category. -/
instance hasDerivedCategoryQuasicoherent (X : Scheme.{u}) :
    HasDerivedCategory.{u} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian _

variable (R : CommRingCat.{u})

/-- The equivalence `D(R) ≌ D(QCoh(𝒪_{Spec R}))` followed by the comparison functor
`D(QCoh(𝒪_{Spec R})) ⥤ D_QCoh(𝒪_{Spec R})` is derived sheafification. -/
def derivedTildeEquivCompComparisonIso :
    (derivedTildeEquiv.{u, u} R).functor ⋙ derivedQuasicoherentComparison.{u} (Spec R) ≅
      derivedTilde R :=
  ((DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).fullyFaithfulι.whiskeringRight
        (DerivedCategory (ModuleCat.{u} R))).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (derivedQuasicoherentComparisonCompι.{u} (Spec R)) ≪≫
      Functor.mapDerivedCategoryCompIso
        (F := (tildeEquiv (R := R)).functor)
        (G := (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).ι) ≪≫
      (derivedTildeCompι R).symm)

/-- Derived sheafification `D(R) ⥤ D_QCoh(𝒪_{Spec R})` is an equivalence if and only if the
comparison functor `D(QCoh(𝒪_{Spec R})) ⥤ D_QCoh(𝒪_{Spec R})` is. -/
theorem derivedTilde_isEquivalence_iff_comparison :
    (derivedTilde R).IsEquivalence ↔
      (derivedQuasicoherentComparison.{u} (Spec R)).IsEquivalence := by
  have hEquiv : (derivedTildeEquiv.{u, u} R).functor.IsEquivalence :=
    (derivedTildeEquiv.{u, u} R).isEquivalence_functor
  have key := Functor.isEquivalence_iff_of_iso (derivedTildeEquivCompComparisonIso R)
  refine ⟨fun h ↦ ?_, fun h ↦ key.mp inferInstance⟩
  have := key.mpr h
  exact Functor.isEquivalence_of_comp_left (derivedTildeEquiv.{u, u} R).functor _

end DCAG.DerivedQCoh

end
