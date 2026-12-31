/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/BrownRepresentabilityShrinkHoms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.Generators

/-!
# Brown representability for locally small triangulated categories

Brown representability asks for coproducts indexed by the universe of the morphisms. The derived
category of an abelian category may have its morphisms in a higher universe. This file gives a
version for categories that are locally small in a universe `u` and have coproducts indexed by
`Type u`.

## Main results

* `CategoryTheory.Pretriangulated.isLeftAdjoint_of_compact_generator`: an exact functor that
  preserves coproducts is a left adjoint if its source has a compact weak generator.
* `CategoryTheory.Pretriangulated.isWeakTriangulatedGenerator_obj_of_equivalence`: an equivalence
  that commutes with the shift preserves weak generators.
* `CategoryTheory.Pretriangulated.isomorphisms_hasLeftCalculusOfFractions`,
  `CategoryTheory.Pretriangulated.isomorphisms_isCompatibleWithTriangulation`: the isomorphisms have
  a left calculus of fractions and are compatible with the triangulation.

## References

* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
open Opposite
open scoped ZeroObject

universe u₁ u₂ u₃ v₁ v₂

namespace CategoryTheory.Pretriangulated

/-- The isomorphisms of a category have a left calculus of fractions. -/
theorem isomorphisms_hasLeftCalculusOfFractions
    (C : Type u₁) [Category.{v₁} C] :
    (MorphismProperty.isomorphisms C).HasLeftCalculusOfFractions := by
  constructor
  · intro X Y fraction
    have : IsIso fraction.s := fraction.hs
    exact ⟨MorphismProperty.LeftFraction.mk (inv fraction.s ≫ fraction.f)
      (𝟙 Y) inferInstance, by simp⟩
  · intro X' X Y first second denominator hdenominator equality
    have : IsIso denominator := hdenominator
    exact ⟨Y, 𝟙 Y, inferInstance, by simpa using (cancel_epi denominator).1 equality⟩

/-- The isomorphisms of a category with a shift are compatible with the shift. -/
theorem isomorphisms_isCompatibleWithShift (C : Type u₁) [Category.{v₁} C]
    [HasShift C ℤ] :
    (MorphismProperty.isomorphisms C).IsCompatibleWithShift ℤ := by
  constructor
  intro n
  ext X Y morphism
  change IsIso ((shiftFunctor C n).map morphism) ↔ IsIso morphism
  constructor
  · intro h
    have := h
    exact isIso_of_reflects_iso morphism (shiftFunctor C n)
  · intro h
    have := h
    infer_instance

/-- The isomorphisms of a pretriangulated category are compatible with the triangulation. -/
theorem isomorphisms_isCompatibleWithTriangulation
    (C : Type u₁) [Category.{v₁} C] [HasShift C ℤ] [Preadditive C]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :
    (MorphismProperty.isomorphisms C).IsCompatibleWithTriangulation := by
  let := isomorphisms_isCompatibleWithShift C
  constructor
  intro first second hfirst hsecond firstMap secondMap hfirstMap hsecondMap equality
  let morphism := completeDistinguishedTriangleMorphism first second hfirst hsecond
    firstMap secondMap equality
  exact ⟨morphism.hom₃, isIso₃_of_isIso₁₂ morphism hfirst hsecond hfirstMap hsecondMap,
    morphism.comm₂, morphism.comm₃⟩

/-- An equivalence that commutes with the shift maps a weak generator to a weak generator. -/
theorem isWeakTriangulatedGenerator_obj_of_equivalence
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasShift C ℤ] [HasShift D ℤ]
    (equivalence : C ≌ D) [equivalence.functor.CommShift ℤ]
    [equivalence.functor.PreservesZeroMorphisms] (generator : C)
    (hgenerator : (ObjectProperty.singleton generator).IsWeakTriangulatedGenerator) :
    (ObjectProperty.singleton (equivalence.functor.obj generator)).IsWeakTriangulatedGenerator := by
  intro target htarget
  have horthogonal : ((ObjectProperty.singleton generator).shiftClosure ℤ).rightOrthogonal
      (equivalence.inverse.obj target) := by
    intro source morphism hsource
    obtain ⟨object, shift, iso, hobject⟩ :=
      (ObjectProperty.prop_shiftClosure_iff (ObjectProperty.singleton generator) source).1 hsource
    have equality : object = generator :=
      (ObjectProperty.singleton_iff generator object).1 hobject |>.symm
    subst object
    have hsource' : (ObjectProperty.singleton (equivalence.functor.obj generator)).shiftClosure ℤ
        (equivalence.functor.obj source) :=
      (ObjectProperty.prop_shiftClosure_iff _ _).2
        ⟨equivalence.functor.obj generator, shift, equivalence.functor.mapIso iso ≪≫
          (equivalence.functor.commShiftIso shift).app generator, by simp⟩
    apply equivalence.functor.map_injective
    exact (cancel_mono (equivalence.counitIso.hom.app target)).1 (by simpa using
      (htarget (equivalence.functor.map morphism ≫ equivalence.counitIso.hom.app target) hsource'))
  exact IsZero.of_iso (Functor.map_isZero equivalence.functor (hgenerator _ horthogonal))
    (equivalence.counitIso.app target).symm

/-- The shift functors of the target of an additive localization functor that commutes with the
shift are additive. -/
private theorem shiftFunctor_additive_of_isLocalization
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
    [W.HasLeftCalculusOfFractions] [L.CommShift ℤ] [L.Additive] (n : ℤ) :
    (shiftFunctor D n).Additive := by
  rw [Localization.functor_additive_iff L W]
  exact Functor.additive_of_iso (L.commShiftIso n)

/-- A preadditive category that is equivalent to a pretriangulated one by an additive functor has a
pretriangulated structure for which the equivalence is exact. -/
private theorem exists_pretriangulated_of_equivalence
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] [HasZeroObject C]
    [Preadditive C] [Preadditive D] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (e : C ≌ D) [e.functor.Additive] :
    ∃ (_ : HasZeroObject D) (_ : HasShift D ℤ) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive)
      (_ : Pretriangulated D) (_ : e.functor.CommShift ℤ),
      e.functor.IsTriangulated ∧ (IsTriangulated C → IsTriangulated D) := by
  let W := MorphismProperty.isomorphisms C
  have := isomorphisms_hasLeftCalculusOfFractions C
  have := isomorphisms_isCompatibleWithTriangulation C
  have := Functor.IsLocalization.of_isEquivalence e.functor W le_rfl
  let := HasShift.localized e.functor W ℤ
  let := Functor.CommShift.localized e.functor W ℤ
  have := e.functor.hasZeroObject_of_additive
  have (n : ℤ) := shiftFunctor_additive_of_isLocalization e.functor W n
  let := Triangulated.Localization.pretriangulated e.functor W
  have := Triangulated.Localization.isTriangulated_functor e.functor W
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ ↦ Triangulated.Localization.isTriangulated e.functor W⟩

/-- The case of `isLeftAdjoint_of_compact_generator` in which the morphisms and the coproducts are
in one universe. -/
private theorem isLeftAdjoint_of_compact_generator_of_hasCoproducts
    {C : Type u₁} {D : Type u₂} [Category.{u₃} C] [Category.{u₃} D]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [HasCoproducts.{u₃} C]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ I : Type u₃, PreservesColimitsOfShape (Discrete I) F] (E : C) [IsCompactObject.{u₃} E]
    (hE : (ObjectProperty.singleton E).IsWeakTriangulatedGenerator) : F.IsLeftAdjoint := by
  have (I : Type u₃) := preservesColimitsOfShape_discrete_of_isCompactObject E I
  have h : ObjectProperty.ofObj (fun _ : PUnit.{u₃ + 1} ↦ E) = ObjectProperty.singleton E := by
    ext X
    simp [ObjectProperty.ofObj_iff]
  obtain ⟨_, adjunction, _, _⟩ :=
    exists_isTriangulated_rightAdjoint_of_compactlyGenerated F (fun _ ↦ E) (h ▸ hE)
  exact adjunction.isLeftAdjoint

/-- Let `C` be a triangulated category and `D` a pretriangulated category, both locally small in
`u₃`, such that `C` has coproducts indexed by `Type u₃` and a compact weak generator. Then an exact
functor `C ⥤ D` that preserves coproducts is a left adjoint. -/
theorem isLeftAdjoint_of_compact_generator
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [LocallySmall.{u₃} C] [LocallySmall.{u₃} D]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [HasCoproducts.{u₃} C]
    (functor : C ⥤ D) (functorShift : functor.CommShift ℤ)
    (functorTriangulated : @Functor.IsTriangulated _ _ _ _ _ _ functor functorShift
      _ _ _ _ _ _ _ _)
    [∀ I : Type u₃, PreservesColimitsOfShape (Discrete I) functor]
    (generator : C) [IsCompactObject.{u₃} generator]
    (hgenerator : (ObjectProperty.singleton generator).IsWeakTriangulatedGenerator) :
    functor.IsLeftAdjoint := by
  let : functor.CommShift ℤ := functorShift
  have : functor.IsTriangulated := functorTriangulated
  let e := ShrinkHoms.equivalence.{u₃} C
  let e' := ShrinkHoms.equivalence.{u₃} D
  have : e.functor.Additive := ShrinkHoms.instAdditiveFunctor C
  have : e'.functor.Additive := ShrinkHoms.instAdditiveFunctor D
  obtain ⟨_, _, _, _, _, _, hC⟩ := exists_pretriangulated_of_equivalence e
  obtain ⟨_, _, _, _, _, _, -⟩ := exists_pretriangulated_of_equivalence e'
  have := hC inferInstance
  let := e.commShiftInverse ℤ
  have := e.commShift_of_functor ℤ
  have : e.inverse.IsTriangulated := e.toAdjunction.isTriangulated_rightAdjoint
  have : HasCoproducts.{u₃} (ShrinkHoms C) :=
    fun I ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  have : IsCompactObject.{u₃} (e.functor.obj generator) :=
    (isCompactObject_iff_isCompactObject_obj e.functor generator).1 inferInstance
  have h := isLeftAdjoint_of_compact_generator_of_hasCoproducts (e.inverse ⋙ functor ⋙ e'.functor)
    (e.functor.obj generator)
    (isWeakTriangulatedGenerator_obj_of_equivalence e generator hgenerator)
  exact (Functor.isLeftAdjoint_comp_iff_left functor e'.functor).1
    ((Functor.isLeftAdjoint_comp_iff_right e.inverse (functor ⋙ e'.functor)).1 h)

end CategoryTheory.Pretriangulated

end
