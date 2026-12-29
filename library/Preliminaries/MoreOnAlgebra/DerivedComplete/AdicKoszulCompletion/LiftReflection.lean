/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/AdicKoszulCompletion/LiftReflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.Construction
import all Mathlib.CategoryTheory.Discrete.Basic
import all Mathlib.CategoryTheory.Functor.Basic
import all Mathlib.CategoryTheory.Functor.OfSequence
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Functorial Koszul power completion: reflection along universe enlargement

Universe enlargement of the derived category of modules reflects vanishing of cohomology,
isomorphisms, and vanishing of scalar-tower derived limits. This proves
`KoszulCompletion.UniverseLiftComparisonLaws`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace KoszulLiftReflectionAudit

attribute [local instance] KoszulCompletion.derivedCountableProducts

/-- An exact additive functor commutes with the cohomology objects of the derived category:
`Hⁿ(D(F)(X)) ≅ F(Hⁿ(X))`. The isomorphism is obtained by choosing a cochain complex
representing `X` and transporting the degreewise identification along the localization `Q`. -/
public noncomputable def homologyMapDerivedCategoryObjIso
    {C : Type*} {D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : DerivedCategory C) (degree : ℤ) :
    (DerivedCategory.homologyFunctor D degree).obj (F.mapDerivedCategory.obj X) ≅
      F.obj ((DerivedCategory.homologyFunctor C degree).obj X) := by
  let representative := DerivedCategory.Q.objPreimage X
  let comparison : DerivedCategory.Q.obj representative ≅ X :=
    DerivedCategory.Q.objObjPreimageIso X
  exact (DerivedCategory.homologyFunctor D degree).mapIso
      (F.mapDerivedCategory.mapIso comparison.symm) ≪≫
    (DerivedCategory.homologyFunctor D degree).mapIso
      (F.mapDerivedCategoryFactors.app representative) ≪≫
    (DerivedCategory.homologyFunctorFactors D degree).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj representative) ≪≫
    (representative.sc degree).mapHomologyIso F ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors C degree).app representative).symm ≪≫
    F.mapIso ((DerivedCategory.homologyFunctor C degree).mapIso comparison)

/-- A faithful exact functor reflects vanishing of cohomology. -/
theorem isZero_homology_mapDerivedCategory_iff
    {C : Type*} {D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Faithful] (X : DerivedCategory C) (degree : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor D degree).obj (F.mapDerivedCategory.obj X)) ↔
      IsZero ((DerivedCategory.homologyFunctor C degree).obj X) := by
  rw [(homologyMapDerivedCategoryObjIso F X degree).isZero_iff]
  refine ⟨fun vanishing ↦ (IsZero.iff_id_eq_zero _).mpr <| F.map_injective ?_, F.map_isZero⟩
  rw [F.map_id, F.map_zero]
  exact vanishing.eq_zero_of_src (𝟙 _)

end KoszulLiftReflectionAudit

end
