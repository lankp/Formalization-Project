/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedCoherent/ExactFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.Opposite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory

/-!
# Exact functors and cohomological bounds in the derived category

An exact functor `F : 𝒜 ⥤ ℬ` of abelian categories induces `D(F) : D(𝒜) ⥤ D(ℬ)`. If `F` is an
equivalence, `D(F)` preserves and reflects cohomological bounds above.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryOpIso`: `D(F)` commutes with the equivalences
  `D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)` and `D(ℬ)ᵒᵖ ≌ D(ℬᵒᵖ)`.

## Main results

* `CategoryTheory.Functor.isLE_mapDerivedCategory_obj_iff`: for an exact equivalence, `D(F) K` is
  `≤ n` if and only if `K` is.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]

/-- For an exact equivalence `e` of abelian categories, the image of `K` in the derived category of
the target is `≤ n` if and only if `K` is `≤ n`. -/
lemma isLE_mapDerivedCategory_obj_iff (e : C ≌ D) [e.functor.Additive]
    [PreservesFiniteLimits e.functor] [PreservesFiniteColimits e.functor]
    (K : DerivedCategory C) (n : ℤ) :
    (e.functor.mapDerivedCategory.obj K).IsLE n ↔ K.IsLE n := by
  rw [DerivedCategory.isLE_iff, DerivedCategory.isLE_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hz : IsZero (e.functor.obj ((DerivedCategory.homologyFunctor C i).obj K)) :=
      (h i hi).of_iso ((e.functor.mapDerivedCategoryHomologyIso i).app K).symm
    refine (IsZero.iff_id_eq_zero _).2 (e.functor.map_injective ?_)
    simpa using (IsZero.iff_id_eq_zero _).mp hz
  · exact (e.functor.map_isZero (h i hi)).of_iso
      ((e.functor.mapDerivedCategoryHomologyIso i).app K)

section Opposite

universe wop wop'

attribute [local instance] preservesFiniteLimits_op preservesFiniteColimits_op

/-- The derived functor of an exact functor `F : C ⥤ D` commutes with the equivalences
`D(C)ᵒᵖ ≌ D(Cᵒᵖ)` and `D(D)ᵒᵖ ≌ D(Dᵒᵖ)`. -/
def mapDerivedCategoryOpIso [HasDerivedCategory.{wop} Cᵒᵖ] [HasDerivedCategory.{wop'} Dᵒᵖ]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.op ⋙ (DerivedCategory.derivedOpEquivalence (C := D)).functor ≅
      (DerivedCategory.derivedOpEquivalence (C := C)).functor ⋙ F.op.mapDerivedCategory := by
  let := DerivedCategory.isLocalization_opQ (C := C)
  let h : DerivedCategory.opQ (C := C) ⋙ F.mapDerivedCategory.op ≅
      F.op.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.opQ (C := D) :=
    Functor.isoWhiskerLeft (CochainComplex.opEquivalence C).inverse
      (NatIso.op F.mapDerivedCategoryFactors.symm)
  exact Localization.liftNatIso (DerivedCategory.opQ (C := C))
    (HomologicalComplex.quasiIso Cᵒᵖ (.up ℤ))
    (DerivedCategory.opQ ⋙ (F.mapDerivedCategory.op ⋙
      (DerivedCategory.derivedOpEquivalence (C := D)).functor))
    (DerivedCategory.opQ ⋙ ((DerivedCategory.derivedOpEquivalence (C := C)).functor ⋙
      F.op.mapDerivedCategory)) _ _ <|
    Functor.isoWhiskerRight h (DerivedCategory.derivedOpEquivalence (C := D)).functor ≪≫
    Functor.isoWhiskerLeft (F.op.mapHomologicalComplex (.up ℤ))
      DerivedCategory.opQCompDerivedOpEquivalenceFunctorIso ≪≫
    F.op.mapDerivedCategoryFactors.symm ≪≫
    (Functor.isoWhiskerRight DerivedCategory.opQCompDerivedOpEquivalenceFunctorIso
      F.op.mapDerivedCategory).symm

end Opposite

end CategoryTheory.Functor

end
