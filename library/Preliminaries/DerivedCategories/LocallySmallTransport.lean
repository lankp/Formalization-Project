/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/LocallySmallTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import Preliminaries.DerivedCategories.CompactLift
public import Preliminaries.DerivedCategories.LocalizingAdmissible
public import Preliminaries.DerivedCategories.ShrinkHomsTriangulated
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Compactly generated triangulated categories that are locally small

Let `T` be a triangulated category that is locally small in `w` and has coproducts indexed by
`Type w`. It is equivalent to a triangulated category with morphisms in `Type w`, by
`CategoryTheory.Pretriangulated.exists_triangulatedEquivalence_of_locallySmall`. This file
transports results on compactly generated categories along the equivalence.

## Main results

* `CategoryTheory.Pretriangulated.exists_isCompactObject_iso_biprod_shift_of_locallySmall`: the sum
  of a compact object of a localization with its shift lifts to a compact object.
* `CategoryTheory.Pretriangulated.exists_distTriang_localizingClosure_rightOrthogonal`: every object
  is an extension of an object right orthogonal to a family of compact objects by an object of the
  localizing subcategory the family generates.
* `CategoryTheory.Pretriangulated.exists_isTriangulated_rightAdjoint_of_compact_generator`: Brown
  representability, with an exact right adjoint.

## References

* [Stacks Project, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
* [Stacks Project, Tag 0A8D](https://stacks.math.columbia.edu/tag/0A8D)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
open Opposite
open scoped ZeroObject

universe w v v' u u'

namespace CategoryTheory.Pretriangulated

section Transport

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.Additive]

/-- Let `e` be an equivalence that commutes with the shift. If `X` is right orthogonal to the shifts
of the objects `e(K i)`, then `e⁻¹(X)` is right orthogonal to the shifts of the objects `K i`. -/
theorem rightOrthogonal_shiftClosure_ofObj_inverse {ι : Type*} (K : ι → C) (X : D)
    (hX : ((ofObj fun i ↦ e.functor.obj (K i)).shiftClosure ℤ).rightOrthogonal X) :
    ((ofObj K).shiftClosure ℤ).rightOrthogonal (e.inverse.obj X) := by
  rw [rightOrthogonal_shiftClosure_ofObj_iff] at hX ⊢
  intro i a f
  have h := hX i a (((e.functor.commShiftIso a).app (K i)).inv ≫ e.functor.map f ≫
    e.counit.app X)
  have h' : e.functor.map f = 0 := by
    rw [← cancel_epi ((e.functor.commShiftIso a).app (K i)).inv,
      ← cancel_mono (e.counit.app X)]
    simpa using h
  exact e.functor.map_injective (h'.trans (e.functor.map_zero _ _).symm)

/-- An equivalence that commutes with the shift maps a weakly generating family to a weakly
generating family. -/
theorem isWeakTriangulatedGenerator_ofObj_of_equivalence [HasZeroObject C] [HasZeroObject D]
    {ι : Type*} (K : ι → C) (hK : (ofObj K).IsWeakTriangulatedGenerator) :
    (ofObj fun i ↦ e.functor.obj (K i)).IsWeakTriangulatedGenerator := fun X hX ↦
  (Functor.map_isZero e.functor (hK _ (rightOrthogonal_shiftClosure_ofObj_inverse e K X hX))).of_iso
    (e.counitIso.app X).symm

/-- Let `L ⊣ G` be an adjunction such that `G` is fully faithful and the objects without nonzero
morphisms from the shifts of the objects `K i` are in the image of `G`. The same holds for the
adjunction and the objects given by equivalences `e` and `e'` such that `e` commutes with the
shift. -/
theorem isIso_unit_app_of_equivalence {C' D' : Type*} [Category* C'] [Category* D'] {L : C ⥤ C'}
    {G : C' ⥤ C} (adj : L ⊣ G) [G.Full] [G.Faithful] {ι : Type*} (K : ι → C)
    (hloc : ∀ E : C, (∀ i (n : ℤ) (g : (K i)⟦n⟧ ⟶ E), g = 0) → IsIso (adj.unit.app E))
    (e' : C' ≌ D') (E : D) (hE : ∀ i (n : ℤ) (g : (e.functor.obj (K i))⟦n⟧ ⟶ E), g = 0) :
    IsIso ((e.symm.toAdjunction.comp (adj.comp e'.toAdjunction)).unit.app E) := by
  have hE0 := rightOrthogonal_shiftClosure_ofObj_inverse e K E
    ((rightOrthogonal_shiftClosure_ofObj_iff _ _).2 hE)
  rw [rightOrthogonal_shiftClosure_ofObj_iff] at hE0
  obtain ⟨Y, ⟨eY⟩⟩ := (adj.isIso_unit_app_iff_mem_essImage).1 (hloc _ hE0)
  exact (Adjunction.isIso_unit_app_iff_mem_essImage _).2 ⟨e'.functor.obj Y,
    ⟨e.functor.mapIso (G.mapIso (e'.unitIso.app Y).symm ≪≫ eY) ≪≫ e.counitIso.app E⟩⟩

end Transport

section CompactLift

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
  [LocallySmall.{w} T] [HasCoproducts.{w} T]
  {T' : Type u'} [Category.{v'} T'] [Preadditive T'] [HasZeroObject T'] [HasShift T' ℤ]
  [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T'] [IsTriangulated T']
  [LocallySmall.{w} T'] [HasCoproducts.{w} T']

/-- Let `L ⊣ G` be an adjunction of locally small triangulated categories with coproducts such that
`L` is exact and `G` is fully faithful and preserves coproducts. Let the source of `L` have a weakly
generating family of compact objects, and let `K i` be compact objects killed by `L` such that an
object without nonzero morphisms from their shifts is in the image of `G`. Then for every compact
object `P` of the target there is a compact object `c` with `L(c) ≅ P ⊞ P⟦1⟧`. -/
theorem exists_isCompactObject_iso_biprod_shift_of_locallySmall
    {L : T ⥤ T'} {G : T' ⥤ T} (adj : L ⊣ G) [L.CommShift ℤ] [L.IsTriangulated]
    [IsIso adj.counit] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G]
    {ι : Type w} (K : ι → T)
    (hK : ∀ i, IsCompactObject.{w} (K i)) (hLK : ∀ i, IsZero (L.obj (K i)))
    (hloc : ∀ E : T, (∀ i (n : ℤ) (g : (K i)⟦n⟧ ⟶ E), g = 0) → IsIso (adj.unit.app E))
    {ι₀ : Type w} [Nonempty ι₀] (G₀ : ι₀ → T) (hG₀c : ∀ j, IsCompactObject.{w} (G₀ j))
    (hG₀ : (ofObj G₀).IsWeakTriangulatedGenerator) (P : T') (hP : IsCompactObject.{w} P) :
    ∃ c : T, IsCompactObject.{w} c ∧ Nonempty (L.obj c ≅ P ⊞ P⟦(1 : ℤ)⟧) := by
  obtain ⟨D, _, _, _, _, _, _, e, _, _, _, _, _, _, hD⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} T
  have := hD inferInstance
  obtain ⟨D', _, _, _, _, _, _, e', _, _, _, _, _, _, hD'⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} T'
  have := hD' inferInstance
  have : HasCoproducts.{w} D := fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  have : HasCoproducts.{w} D' := fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e'.inverse
  have : G.Full := adj.fullyFaithfulROfIsIsoCounit.full
  have : G.Faithful := adj.fullyFaithfulROfIsIsoCounit.faithful
  let adjs : e.inverse ⋙ L ⋙ e'.functor ⊣ e'.inverse ⋙ G ⋙ e.functor :=
    e.symm.toAdjunction.comp (adj.comp e'.toAdjunction)
  have : IsIso adjs.counit := inferInstance
  obtain ⟨c, hc, ⟨ec⟩⟩ := exists_isCompactObject_iso_biprod_shift adjs
    (fun i ↦ e.functor.obj (K i))
    (fun i ↦ (isCompactObject_iff_isCompactObject_obj e.functor (K i)).1 (hK i))
    (fun i ↦ e'.functor.map_isZero ((hLK i).of_iso (L.mapIso (e.unitIso.app (K i)).symm)))
    (isIso_unit_app_of_equivalence e adj K hloc e')
    (fun j ↦ e.functor.obj (G₀ j))
    (fun j ↦ (isCompactObject_iff_isCompactObject_obj e.functor (G₀ j)).1 (hG₀c j))
    (isWeakTriangulatedGenerator_ofObj_of_equivalence e G₀ hG₀)
    (e'.functor.obj P) ((isCompactObject_iff_isCompactObject_obj e'.functor P).1 hP)
  refine ⟨e.inverse.obj c, (isCompactObject_iff_isCompactObject_obj e.inverse c).1 hc, ⟨?_⟩⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts e'.functor
  refine e'.fullyFaithfulFunctor.preimageIso (ec ≪≫ ?_)
  exact (biprod.mapIso (Iso.refl _) ((e'.functor.commShiftIso (1 : ℤ)).app P).symm) ≪≫
    (e'.functor.mapBiprod P (P⟦(1 : ℤ)⟧)).symm

end CompactLift

section Bousfield

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
  [LocallySmall.{w} T] [HasCoproducts.{w} T]

omit [IsTriangulated T] [LocallySmall.{w} T] in
/-- An exact equivalence maps the localizing subcategory generated by a property into the one
generated by the image of the property. -/
theorem localizingClosure_obj_of_equivalence {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : D ⥤ T) [F.IsEquivalence] [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty D) {X : D} (hX : P.localizingClosure.{w} X) :
    (P.map F).localizingClosure.{w} (F.obj X) := by
  induction hX with
  | of_mem hX => exact le_localizingClosure _ _ ⟨_, hX, ⟨Iso.refl _⟩⟩
  | of_iso e _ ih => exact prop_of_iso _ (F.mapIso e) ih
  | of_shift n _ ih =>
    exact prop_of_iso _ ((F.commShiftIso n).app _).symm (le_shift _ n _ ih)
  | of_retract r _ ih => exact prop_of_retract _ (r.map F) ih
  | of_ext T hT _ _ ih₁ ih₃ =>
    exact ext_of_isTriangulatedClosed₂ _ _ (F.map_distinguished _ hT) ih₁ ih₃
  | of_colimitPresentation pres _ ih =>
    exact prop_of_isColimit _ (isColimitOfPreserves F pres.isColimit) ih

/-- Let `K i` be compact objects of a locally small triangulated category with coproducts. Every
object `E` has a distinguished triangle `E' ⟶ E ⟶ E'' ⟶ E'⟦1⟧` such that `E'` lies in the localizing
subcategory generated by the `K i` and `E''` is right orthogonal to their shifts. -/
theorem exists_distTriang_localizingClosure_rightOrthogonal
    {ι : Type w} (K : ι → T) (hK : ∀ i, IsCompactObject.{w} (K i)) (E : T) :
    ∃ (E' E'' : T) (f : E' ⟶ E) (g : E ⟶ E'') (h : E'' ⟶ E'⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang T ∧ (ofObj K).localizingClosure.{w} E' ∧
        ((ofObj K).shiftClosure ℤ).rightOrthogonal E'' := by
  obtain ⟨D, _, _, _, _, _, _, e, _, _, _, _, _, _, hD⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} T
  have := hD inferInstance
  have : HasCoproducts.{w} D := fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  let Ks : ι → D := fun i ↦ e.functor.obj (K i)
  have : ∀ i, IsCompactObject.{w} (Ks i) := fun i ↦
    (isCompactObject_iff_isCompactObject_obj e.functor (K i)).1 (hK i)
  have : ∀ (i : ι) (α : Type w),
      PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op (Ks i))) :=
    fun i α ↦ preservesColimitsOfShape_discrete_of_isCompactObject (Ks i) α
  obtain ⟨Y, Z, f, g, h, hT, hY, hZ⟩ :=
    (extensionProduct_localizingClosure_rightOrthogonal_eq_top Ks).ge (e.functor.obj E) trivial
  have hT' : Triangle.mk (e.inverse.map f) (e.inverse.map g)
      (e.inverse.map h ≫ (e.inverse.commShiftIso (1 : ℤ)).hom.app Y) ∈ distTriang T :=
    e.inverse.map_distinguished _ hT
  refine ⟨e.inverse.obj Y, e.inverse.obj Z, e.inverse.map f ≫ e.unitIso.inv.app E,
    e.unitIso.hom.app E ≫ e.inverse.map g,
    e.inverse.map h ≫ (e.inverse.commShiftIso (1 : ℤ)).hom.app Y, ?_, ?_, ?_⟩
  · exact isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ (Iso.refl _)
      (e.unitIso.app E) (Iso.refl _) (by simp) (by simp) (by simp))
  · have hle : (ofObj Ks).map e.inverse ≤ (ofObj K).localizingClosure.{w} := by
      rintro _ ⟨_, ⟨i⟩, ⟨eX⟩⟩
      exact prop_of_iso _ (e.unitIso.app (K i) ≪≫ eX)
        (le_localizingClosure (ofObj K) (K i) ⟨i⟩)
    exact localizingClosure_le hle _ (localizingClosure_obj_of_equivalence e.inverse _ hY)
  · exact rightOrthogonal_shiftClosure_ofObj_inverse e K Z fun A φ hA ↦
      hZ φ (shiftClosure_le_localizingClosure _ _ hA)

end Bousfield

section Brown

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- Let `C` be a triangulated category and `D` a pretriangulated category, both locally small in
`w`, such that `C` has coproducts indexed by `Type w` and a compact weak generator. Then an exact
functor `C ⥤ D` that preserves coproducts has an exact right adjoint. -/
@[sga "4 XVII 2.2.13.1" "Triangulated case"]
theorem exists_isTriangulated_rightAdjoint_of_compact_generator
    [LocallySmall.{w} C] [LocallySmall.{w} D] [IsTriangulated C] [HasCoproducts.{w} C]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [∀ I : Type w, PreservesColimitsOfShape (Discrete I) F]
    (generator : C) [IsCompactObject.{w} generator]
    (hgenerator : (ObjectProperty.singleton generator).IsWeakTriangulatedGenerator) :
    ∃ (G : D ⥤ C) (adj : F ⊣ G) (_ : G.CommShift ℤ), adj.IsTriangulated :=
  have : F.IsLeftAdjoint :=
    isLeftAdjoint_of_compact_generator F inferInstance inferInstance generator hgenerator
  exists_isTriangulated_rightAdjoint_of_isLeftAdjoint F

end Brown

end CategoryTheory.Pretriangulated

end
