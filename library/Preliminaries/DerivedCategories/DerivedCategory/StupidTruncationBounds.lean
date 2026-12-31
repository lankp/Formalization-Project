/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/StupidTruncationBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjResKFlat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
public import Preliminaries.DerivedCategories.DerivedCategory.StupidTruncationTriangle
public import Preliminaries.MoreOnAlgebra.Homology.MapSingleShift

/-!
# The image of a bounded complex under a triangulated functor, from the images of its terms

Let `F : D(C) ⥤ D(D)` be a triangulated functor and `K` a bounded complex in `C`.

## Main results

* `DCAG.ExtremalDegrees.isGE_map_Q_of_terms`: if `F(Kⁱ[0])` lies in `D^{≥ b - i}` for every `i`,
  then `F(K)` lies in `D^{≥ b}`.
* `DCAG.ExtremalDegrees.prop_map_Q_of_terms`: if `F(Kⁱ[0])` lies in a triangulated subcategory for
  every `i`, then so does `F(K)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.ExtremalDegrees

universe u v w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type w} [Category.{w'} D] [Abelian D]

/-- Let `P` be a property of objects of `D(D)` that is closed under extensions and holds for zero
objects. If it holds for `F(Kⁱ[-i])` for every nonzero term of a bounded complex `K`, then it holds
for `F(K)`. -/
private theorem property_map_Q_of_terms (F : DerivedCategory C ⥤ DerivedCategory D)
    [F.CommShift ℤ] [F.IsTriangulated] (P : ObjectProperty (DerivedCategory D))
    [P.IsClosedUnderIsomorphisms] (hzero : ∀ X, IsZero X → P X)
    (hext : ∀ T ∈ distTriang (DerivedCategory D), P T.obj₁ → P T.obj₃ → P T.obj₂)
    (K : CochainComplex C ℤ) (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (h : ∀ i : ℤ, ¬ IsZero (K.X i) → P (F.obj ((singleFunctor C i).obj (K.X i)))) :
    P (F.obj (Q.obj K)) := by
  refine DCAG.DerivedCategory.BoundedInduction.property_of_bounded_complex_of_distTriang
    (fun A ↦ P (F.obj A)) (fun e ↦ P.prop_of_iso (F.mapIso e))
    (fun A hA ↦ hzero _ (F.map_isZero hA)) (fun T hT ↦ hext _ (F.map_distinguished _ hT)) K hK
    fun i ↦ ?_
  by_cases hi : IsZero (K.X i)
  · exact hzero _ (F.map_isZero ((singleFunctor C i).map_isZero hi))
  · exact h i hi

/-- Let `K` be a bounded complex. If `F(Kⁱ[0])` lies in `D^{≥ b - i}` for every nonzero term, then
`F(K)` lies in `D^{≥ b}`. -/
theorem isGE_map_Q_of_terms (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ]
    [F.IsTriangulated] (K : CochainComplex C ℤ) (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite) (b : ℤ)
    (h : ∀ i : ℤ, ¬ IsZero (K.X i) → (F.obj ((singleFunctor C 0).obj (K.X i))).IsGE (b - i)) :
    (F.obj (Q.obj K)).IsGE b := by
  refine ⟨property_map_Q_of_terms F (TStructure.t.ge b)
    (fun A hA ↦ (TStructure.t.isGE_of_isZero hA b).ge)
    (fun T hT h₁ h₃ ↦ (TStructure.t.isGE₂ T hT b ⟨h₁⟩ ⟨h₃⟩).ge) K hK fun i hi ↦ ?_⟩
  have := h i hi
  have := TStructure.t.isGE_shift (F.obj ((singleFunctor C 0).obj (K.X i))) (b - i) (-i) b
    (by lia)
  exact (TStructure.t.isGE_of_iso (mapSingleShiftIso F (K.X i) i).symm b).ge

/-- Let `K` be a bounded complex. If `F(Kⁱ[0])` lies in a triangulated subcategory `P` for every
nonzero term, then so does `F(K)`. -/
theorem prop_map_Q_of_terms (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ]
    [F.IsTriangulated] (P : ObjectProperty (DerivedCategory D)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (K : CochainComplex C ℤ)
    (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (h : ∀ i : ℤ, ¬ IsZero (K.X i) → P (F.obj ((singleFunctor C 0).obj (K.X i)))) :
    P (F.obj (Q.obj K)) :=
  property_map_Q_of_terms F P (fun _ ↦ P.prop_of_isZero)
    (fun T hT ↦ P.ext_of_isTriangulatedClosed₂ T hT) K hK fun i hi ↦
    P.prop_of_iso (mapSingleShiftIso F (K.X i) i).symm (P.le_shift (-i) _ (h i hi))

end DCAG.ExtremalDegrees

end
