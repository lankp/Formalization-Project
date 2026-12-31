/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/PartialIdentityCone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.ShiftedBundleSummand
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.DerivedCategories.ConeOfZero
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward

/-!
# The cone of a morphism that restricts to a partial identity

Let `X` be a scheme, `U ⊆ X` an open and `α : E₁ ⟶ E` a morphism of perfect objects of `D(𝒪_X)`. If
`E₁|_U` and `E|_U` are both `A ⊕ B` and `α|_U` is the identity on `A` and zero on `B`, then the cone
of `α` is a perfect object that restricts to `B ⊕ B[1]`.

## Main results

* `CategoryTheory.Pretriangulated.nonempty_iso_biprod_shift_of_map_eq_biprod_map_id_zero`: the
  statement for a triangulated functor in place of the restriction.
* `DCAG.DerivedQCoh.OpenLift.exists_isPerfectComplex_restrict_iso_biprod_shift_of_partialId`: the
  statement for schemes.

## References

* [Stacks, Tag 08EG](https://stacks.math.columbia.edu/tag/08EG)
* [Stacks, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH)
* [Stacks, Tag 08EI](https://stacks.math.columbia.edu/tag/08EI)
* [Stacks, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open StrictlyPerfect
open DCAG.Cohomology.PerfectComplexes

universe u

namespace CategoryTheory.Pretriangulated

variable {C D : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasBinaryBiproducts D]

/-- Let `R` be a triangulated functor and `E₁ ⟶ E ⟶ Z ⟶ E₁[1]` a distinguished triangle with first
morphism `α`. If `R(E₁)` and `R(E)` are isomorphic to `A ⊕ B` such that `R(α)` is the identity on
`A` and zero on `B`, then `R(Z) ≅ B ⊕ B[1]`. -/
theorem nonempty_iso_biprod_shift_of_map_eq_biprod_map_id_zero (R : C ⥤ D) [R.CommShift ℤ]
    [R.IsTriangulated] {A B : D} {E₁ E Z : C} (α : E₁ ⟶ E) (g : E ⟶ Z)
    (h : Z ⟶ E₁⟦(1 : ℤ)⟧) (hT : Triangle.mk α g h ∈ distTriang C)
    (a : A ⊞ B ≅ R.obj E₁) (b : A ⊞ B ≅ R.obj E)
    (hα : a.hom ≫ R.map α = biprod.map (𝟙 A) (0 : B ⟶ B) ≫ b.hom) :
    Nonempty (B ⊞ B⟦(1 : ℤ)⟧ ≅ R.obj Z) := by
  have hT' : Triangle.mk (R.map α) (R.map g)
      (R.map h ≫ (R.commShiftIso (1 : ℤ)).hom.app E₁) ∈ distTriang D :=
    R.map_distinguished _ hT
  refine nonempty_iso_biprod_shift_of_cone_biprod_map_id_zero (b.hom ≫ R.map g)
    ((R.map h ≫ (R.commShiftIso (1 : ℤ)).hom.app E₁) ≫ a.inv⟦(1 : ℤ)⟧')
    (isomorphic_distinguished _ hT' _
      (Triangle.isoMk _ _ a b (Iso.refl _) hα.symm (Category.comp_id _) ?_))
  dsimp only [Triangle.mk_mor₃, Triangle.mk_obj₃, Iso.refl_hom]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
    Category.id_comp]
  exact congrArg (R.map h ≫ ·) (Category.comp_id _)

end CategoryTheory.Pretriangulated

namespace DCAG.DerivedQCoh.OpenLift

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let `X` be a scheme, `U ⊆ X` an open and `α : E₁ ⟶ E` a morphism of perfect objects of `D(𝒪_X)`.
If `E₁|_U` and `E|_U` are isomorphic to `A ⊕ B` such that `α|_U` is the identity on `A` and zero on
`B`, then `B ⊕ B[1]` is the restriction to `U` of a perfect complex of `𝒪_X`-modules. -/
theorem exists_isPerfectComplex_restrict_iso_biprod_shift_of_partialId
    (X : Scheme.{u}) (U : X.Opens)
    {A B : DerivedCategory U.toScheme.Modules}
    {E₁ E : DerivedCategory (OXMod.{u, u, u} X.toRingedSpace)}
    (hE₁ : IsPerfect (X := X.toRingedSpace) E₁) (hE : IsPerfect (X := X.toRingedSpace) E)
    (α : E₁ ⟶ E)
    (a : A ⊞ B ≅
      (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E₁)
    (b : A ⊞ B ≅
      (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E)
    (hα : a.hom ≫
        (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).map α =
      biprod.map (𝟙 A) (0 : B ⟶ B) ≫ b.hom) :
    ∃ P : CochainComplex (OXMod.{u, u, u} X.toRingedSpace) ℤ,
      IsPerfectComplex P ∧
      Nonempty ((B ⊞ B⟦(1 : ℤ)⟧) ≅ DerivedCategory.Q.obj
        (((AlgebraicGeometry.RingedSpace.restrictModules.{u, u} X.toRingedSpace
          U).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle α
  obtain ⟨P, hP, ⟨i⟩⟩ :=
    DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₃_of_distinguished _ hT hE₁ hE
  obtain ⟨e⟩ : Nonempty ((B ⊞ B⟦(1 : ℤ)⟧) ≅
      (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).obj Z) :=
    nonempty_iso_biprod_shift_of_map_eq_biprod_map_id_zero
      (AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U) α g h hT a b hα
  exact ⟨P, hP, ⟨e ≪≫
    ((AlgebraicGeometry.RingedSpace.derivedRestrictModules X.toRingedSpace U).mapIso i).symm ≪≫
    AlgebraicGeometry.RingedSpace.derivedRestrictModulesObjQIso X.toRingedSpace U P⟩⟩

end DCAG.DerivedQCoh.OpenLift
