/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedTildeEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeEquivalence.Basic
public import Preliminaries.DerivedCategories.DerivedTildeEquivalence.DerivedAdjunction

/-!
# The adjunction between derived sheafification and derived global sections

For a commutative ring `R` derived sheafification `D(R) ⥤ D(𝒪_{Spec R})` is left adjoint to derived
global sections `RΓ(Spec R, -)`. The unit of the adjunction is the unit `M ⟶ Γ(Spec R, M̃)` followed
by the comparison from global sections to derived global sections.

## Main definitions

* `AlgebraicGeometry.derivedTildeGlobalSectionsAdjunction`: the adjunction, with its unit.

## Main results

* `AlgebraicGeometry.isIso_derivedTildeGlobalSectionsAdjunction_unit_app`: the unit is invertible if
  `Γ(Spec R, M̃) ⟶ RΓ(Spec R, M̃)` is for every complex `M`.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ u

namespace AlgebraicGeometry

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w₁} (Spec R).Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} R)]

/-- Derived sheafification is left adjoint to derived global sections on an affine scheme, and the
unit is the unit `M ⟶ Γ(Spec R, M̃)` followed by the comparison with derived global sections. -/
def derivedTildeGlobalSectionsAdjunction :
    { adj : (derivedTilde R ⋙
        (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι) ⊣
        derivedGlobalSectionsOver (𝟙 (Spec R)) //
      ∀ M : CochainComplex (ModuleCat.{u} R) ℤ,
        adj.unit.app (DerivedCategory.Q.obj M) ≫
            (derivedGlobalSectionsOver (𝟙 (Spec R))).map
              ((derivedTildeFactors R).hom.app M) =
          DerivedCategory.Q.map ((tildeGlobalSectionsComplexUnit R).app M) ≫
            globalSectionsComplexComparison (𝟙 (Spec R))
              (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) } :=
  ⟨DCAG.SmallDerivedCategory.derivedAdjunction (G := globalSectionsOver (𝟙 (Spec R)))
      (tilde.adjunction (R := R)) (derivedTildeCompι R)
      (derivedGlobalSectionsOverUnit (𝟙 (Spec R)))
      (Scheme.Modules.exists_quasiIso_isKInjective (Spec R)),
    fun M ↦ by
      rw [← globalSectionsComplexComparisonNatTrans_app]
      exact DCAG.SmallDerivedCategory.derivedAdjunction_unit_app_Q
        (G := globalSectionsOver (𝟙 (Spec R))) (tilde.adjunction (R := R))
        (derivedTildeCompι R) (derivedGlobalSectionsOverUnit (𝟙 (Spec R)))
        (Scheme.Modules.exists_quasiIso_isKInjective (Spec R)) M⟩

/-- The unit of `derivedTildeGlobalSectionsAdjunction` is invertible if the comparison
`Γ(Spec R, M̃) ⟶ RΓ(Spec R, M̃)` is invertible for every complex `M` of `R`-modules. -/
theorem isIso_derivedTildeGlobalSectionsAdjunction_unit_app
    (h : ∀ M : CochainComplex (ModuleCat.{u} R) ℤ,
      IsIso (globalSectionsComplexComparison (𝟙 (Spec R))
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)))
    (M : DerivedCategory (ModuleCat.{u} R)) :
    IsIso ((derivedTildeGlobalSectionsAdjunction R).val.unit.app M) := by
  obtain ⟨M', ⟨eM⟩⟩ : DerivedCategory.Q.essImage M :=
    Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) M
  refine (NatTrans.isIso_app_iff_of_iso _ eM).1 ?_
  have := h M'
  have : IsIso ((derivedTildeGlobalSectionsAdjunction R).val.unit.app
        (DerivedCategory.Q.obj M') ≫
      (derivedGlobalSectionsOver (𝟙 (Spec R))).map ((derivedTildeFactors R).hom.app M')) := by
    rw [(derivedTildeGlobalSectionsAdjunction R).2 M']
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((derivedGlobalSectionsOver (𝟙 (Spec R))).map ((derivedTildeFactors R).hom.app M'))

end AlgebraicGeometry

end
