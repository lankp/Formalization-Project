/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackOfRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the general statement on left
derived functors.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects

/-!
# Exactness of a left derived functor

Let `F` be an exact functor from the homotopy category `K(C)` of an abelian category to a
triangulated category `T`, and let `L` be a functor from `D(C)` to `T` with a natural transformation
from the composite of `L` with `K(C) ⟶ D(C)` to `F`. Let `P` be a class of complexes that is closed
under mapping cones, such that each complex has a quasi-isomorphism from a complex of `P`. If the
natural transformation is an isomorphism on `P`, then `L` is exact.

## Main results

* `DerivedCategory.isTriangulated_of_resolutions`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomotopyCategory (quotient)

namespace DerivedCategory

variable {C T : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] [Category* T]
    [HasZeroObject T]
  [Preadditive T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- A functor `L` on `D(C)` with a natural transformation `α` to an exact functor `F` on `K(C)` is
exact if there are resolutions by a class `P` of complexes that is closed under mapping cones, and
`α` is an isomorphism on `P`. -/
theorem isTriangulated_of_resolutions (P : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)))
    (hP : ∀ M, ∃ (K : _) (_ : P K) (s : K ⟶ M), HomotopyCategory.quasiIso C (ComplexShape.up ℤ) s)
    (hcone : ∀ {K L : CochainComplex C ℤ} (φ : K ⟶ L), P ((quotient _ _).obj K) →
      P ((quotient _ _).obj L) → P ((quotient _ _).obj (CochainComplex.mappingCone φ)))
    {F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ T} [F.CommShift ℤ] [F.IsTriangulated]
    (L : DerivedCategory C ⥤ T) [L.CommShift ℤ] (α : Qh ⋙ L ⟶ F) [NatTrans.CommShift α ℤ]
    (hα : ∀ M, P M → IsIso (α.app M)) : L.IsTriangulated := by
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  have : (LeftDerivedByResolutions.inclusionLocalizerMorphism W P).HasLeftResolutions := fun M ↦
    have ⟨K, hK, s, hs⟩ := hP M
    ⟨{ X₁ := ⟨K, hK⟩, w := s, hw := hs }⟩
  have := LeftDerivedByResolutions.isLocalizedEquivalence_inclusionLocalizerMorphism W P
  have := LeftDerivedByResolutions.hasRightCalculusOfFractions_inverseImage_ι W P
  have : (P.ι ⋙ Qh).IsLocalization (W.inverseImage P.ι) :=
    LocalizerMorphism.IsLocalizedEquivalence.isLocalization
      (LeftDerivedByResolutions.inclusionLocalizerMorphism W P) Qh
  have := Localization.essSurj_mapArrow_of_hasRightCalculusOfFractions (P.ι ⋙ Qh)
      (W.inverseImage P.ι)
  refine Functor.isTriangulated_of_rightExtension L α fun K M g ↦ ?_
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (P.ι ⋙ Qh).mapArrow) (Arrow.mk g)
  exact ⟨CochainComplex.mappingCone.triangleh (P.ι.map a.hom).out,
    HomotopyCategory.mappingCone_triangleh_distinguished _, hα _ a.left.property,
    hα _ a.right.property, hα _ (hcone (P.ι.map a.hom).out a.left.property a.right.property),
    ⟨eqToIso (congrArg (fun m ↦ Arrow.mk (Qh.map m))
      (HomotopyCategory.quotient_map_out (P.ι.map a.hom))) ≪≫ e⟩⟩

end DerivedCategory

end
