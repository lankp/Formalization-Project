/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryIsIsoOnComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisExtRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction

/-!
# Natural isomorphisms of exact functors on derived categories

## Main results

* `CategoryTheory.isIso_app_of_isIso_app_Q`: a natural transformation of functors on a derived
  category is invertible if it is invertible at every complex.
* `CategoryTheory.NatTrans.isIso_mapDerivedCategory_app`: a natural isomorphism of exact functors
  induces an isomorphism on derived categories.
* `CategoryTheory.Adjunction.isIso_mapDerivedCategory_unit_app`: if the unit of an adjunction of
  exact functors is invertible, then so is the unit of the adjunction between the derived
categories.  -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ v₁ v₂ v₄ u₁ u₂ u₄

namespace CategoryTheory

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

/-- A natural transformation of functors on a derived category is invertible at every object if it
is invertible at every complex. -/
theorem isIso_app_of_isIso_app_Q {E : Type u₄} [Category.{v₄} E]
    {Φ Ψ : DerivedCategory C₁ ⥤ E} (τ : Φ ⟶ Ψ)
    (h : ∀ K : CochainComplex C₁ ℤ, IsIso (τ.app (DerivedCategory.Q.obj K)))
    (X : DerivedCategory C₁) : IsIso (τ.app X) := by
  let e := DerivedCategory.Q.objObjPreimageIso X
  have := h (DerivedCategory.Q.objPreimage X)
  have hnat : τ.app X = Φ.map e.inv ≫ τ.app _ ≫ Ψ.map e.hom := by
    rw [τ.naturality_assoc, ← Ψ.map_comp, e.inv_hom_id, Ψ.map_id, Category.comp_id]
  rw [hnat]
  infer_instance

/-- A natural transformation that is invertible at every object is invertible at every complex. -/
private theorem isIso_mapHomologicalComplex_app_of_isIso_app {A : Type u₁} {B : Type u₂}
    [Category.{v₁} A] [Category.{v₂} B] [Preadditive A] [Preadditive B] {F G : A ⥤ B}
    [F.Additive] [G.Additive] (η : F ⟶ G) (hη : ∀ M : A, IsIso (η.app M))
    (K : CochainComplex A ℤ) :
    IsIso ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app K) :=
  have : ∀ n, IsIso (((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app K).f n) :=
    fun n ↦ hη (K.X n)
  HomologicalComplex.Hom.isIso_of_components _

variable {F G : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- If a natural transformation of exact functors is invertible at every object, then the one that
it induces on derived categories is invertible at every object. -/
theorem NatTrans.isIso_mapDerivedCategory_app (η : F ⟶ G) (hη : ∀ M : C₁, IsIso (η.app M))
    (X : DerivedCategory C₁) : IsIso ((NatTrans.mapDerivedCategory η).app X) := by
  refine isIso_app_of_isIso_app_Q (NatTrans.mapDerivedCategory η) (fun K ↦ ?_) X
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  have := isIso_mapHomologicalComplex_app_of_isIso_app η hη K
  infer_instance

section Adjunction

variable {L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L] [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- If the unit of an adjunction of exact functors is invertible at every object, then so is the
unit of the adjunction between the derived categories. -/
theorem Adjunction.isIso_mapDerivedCategory_unit_app (adj : L ⊣ R)
    (hη : ∀ M : C₁, IsIso (adj.unit.app M)) (X : DerivedCategory C₁) :
    IsIso ((Adjunction.mapDerivedCategory adj).unit.app X) := by
  refine isIso_app_of_isIso_app_Q (Adjunction.mapDerivedCategory adj).unit (fun K ↦ ?_) X
  rw [mapDerivedCategoryAdjunction_unit_app_Q]
  have := isIso_mapHomologicalComplex_app_of_isIso_app adj.unit hη K
  infer_instance

end Adjunction

end CategoryTheory
