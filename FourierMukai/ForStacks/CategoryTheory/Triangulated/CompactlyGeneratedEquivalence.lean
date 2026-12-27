/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.CategoryTheory.Triangulated.CoproductsRetracts
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorFullyFaithful
public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallTransport
public import StacksFrontier.Homology.Devissage.CompactGeneratedHomologicalNatTrans
public import StacksFrontier.Homology.Devissage.HomBijectionDevissage

/-!
# Exact functors that are equivalences on generators

Let `F : C ⥤ D` be an exact functor of triangulated categories which commutes with direct sums. If
`F` is bijective on the groups of morphisms between sufficiently many compact generators of `C`,
and carries these to compact objects, then `F` is fully faithful; if moreover its essential image
contains generators of `D`, then `F` is an equivalence. The direct sums are indexed by `Type w`,
for a universe `w` which need not be that of the morphisms.

## Main results

* `CategoryTheory.ObjectProperty.localizingClosure_ofObj_eq_top`: a family of compact objects
  detecting zero generates by shifts, extensions, retracts and direct sums.
* `CategoryTheory.ObjectProperty.triangEnvelope_ofObj_of_isCompactObject`: such a family generates
  the compact objects by shifts, extensions and retracts.
* `CategoryTheory.Functor.homBijectiveRight_eq_top`,
  `CategoryTheory.Functor.homBijectiveLeft_eq_top`: the objects on which `F` is bijective on
  morphisms, in the second and in the first variable.
* `CategoryTheory.Functor.full_and_faithful_of_localizingClosure`: full faithfulness is detected on
  compact generators.
* `CategoryTheory.Functor.isEquivalence_of_localizingClosure`: the essential image.

## References

* [Bal09, Lemma 7.12]
* [Stacks Project, Tag 09SN](https://stacks.math.columbia.edu/tag/09SN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe w v u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- In a locally small triangulated category with direct sums, a family of compact objects such that
an object receiving only zero morphisms from their shifts is zero generates the category as a
localizing subcategory. This is AxiomMath's
`exists_distTriang_localizingClosure_rightOrthogonal`. -/
theorem ObjectProperty.localizingClosure_ofObj_eq_top [IsTriangulated C] [LocallySmall.{w} C]
    [HasCoproducts.{w} C] {ι : Type w} (G : ι → C) (hGc : ∀ i, IsCompactObject.{w} (G i))
    (hG : (ObjectProperty.ofObj G).IsWeakTriangulatedGenerator) :
    (ObjectProperty.ofObj G).localizingClosure.{w} = ⊤ := by
  ext X
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  obtain ⟨A, B, f, g, h, hT, hA, hB⟩ :=
    exists_distTriang_localizingClosure_rightOrthogonal G hGc X
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hG B hB)
  exact .of_iso (asIso f) hA

/-- **Compact weak generators finitely build the compact objects** ([Stacks, Tag 09SR]), for a
locally small triangulated category with direct sums and a family of generators. This is AxiomMath's
`ObjectProperty.triangEnvelope_eq_isCompactObject_of_isWeakTriangulatedGenerator_ofObj`, read
through an equivalence with a category with small groups of morphisms. -/
theorem ObjectProperty.triangEnvelope_ofObj_of_isCompactObject [IsTriangulated C]
    [LocallySmall.{w} C] [HasCoproducts.{w} C] {ι : Type w} [Nonempty ι] (G : ι → C)
    (hGc : ∀ i, IsCompactObject.{w} (G i))
    (hG : (ObjectProperty.ofObj G).IsWeakTriangulatedGenerator) {X : C}
    (hX : IsCompactObject.{w} X) : (ObjectProperty.ofObj G).triangEnvelope X := by
  obtain ⟨D, _, _, _, _, _, _, e, _, _, _, _, _, _, hD⟩ :=
    exists_triangulatedEquivalence_of_locallySmall.{w} C
  have := hD inferInstance
  have : HasCoproducts.{w} D := fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  have (i : ι) : IsCompactObject.{w} (e.functor.obj (G i)) :=
    (isCompactObject_iff_isCompactObject_obj e.functor (G i)).1 (hGc i)
  have h := (ObjectProperty.triangEnvelope_eq_isCompactObject_of_isWeakTriangulatedGenerator_ofObj
    (fun i ↦ e.functor.obj (G i)) (isWeakTriangulatedGenerator_ofObj_of_equivalence e G hG)).ge
      (e.functor.obj X) ((isCompactObject_iff_isCompactObject_obj e.functor X).1 hX)
  let P := (ObjectProperty.ofObj G).triangEnvelope
  let Q := P.inverseImage e.inverse
  have : Q.IsStableUnderRetracts := ⟨fun r hB ↦ P.prop_of_retract (r.map e.inverse) hB⟩
  have hle : (ObjectProperty.ofObj fun i ↦ e.functor.obj (G i)).triangEnvelope ≤ Q := by
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.ofObj_le_iff]
    exact fun i ↦ P.prop_of_iso (e.unitIso.app (G i))
      (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.ofObj_apply G i))
  exact P.prop_of_iso (e.unitIso.app X).symm (hle _ h)

/-- A full subcategory closed under isomorphisms, shifts, retracts, cones and direct sums which
contains generators for these operations contains every object. -/
theorem ObjectProperty.eq_top_of_localizingClosure_eq_top {P Q : ObjectProperty C}
    (hP : P.localizingClosure.{w} = ⊤) (h : P ≤ Q) (hshift : ∀ X (n : ℤ), Q X → Q (X⟦n⟧))
    (hretract : ∀ X Y, Retract X Y → Q Y → Q X)
    (hcone : ∀ T ∈ distTriang C, Q T.obj₁ → Q T.obj₂ → Q T.obj₃)
    (hsum : ∀ (J : Type w) X, Q.colimitsOfShape (Discrete J) X → Q X) : Q = ⊤ := by
  have : Q.IsStableUnderRetracts := ⟨fun r ↦ hretract _ _ r⟩
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e ↦ hretract _ _ (Retract.ofIso e.symm)⟩
  have : Q.IsStableUnderShift ℤ := ⟨fun n ↦ ⟨fun X ↦ hshift X n⟩⟩
  have : Q.IsTriangulatedClosed₃ := .mk' hcone
  have : Q.IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  have (J : Type w) : Q.IsClosedUnderColimitsOfShape (Discrete J) := ⟨fun X ↦ hsum J X⟩
  exact top_le_iff.1 (hP.ge.trans (ObjectProperty.localizingClosure_le h))

/-- A colimit cocone on a discrete category, as a cofan. -/
def Limits.IsColimit.toCofan {J : Type w} {G : Discrete J ⥤ C} {c : Cocone G} (hc : IsColimit c) :
    IsColimit (Cofan.mk c.pt fun j ↦ c.ι.app ⟨j⟩) :=
  Cofan.IsColimit.mk _ (fun t ↦ hc.desc (.mk t.pt (Discrete.natTrans fun j ↦ t.inj j.as)))
    (fun _ j ↦ hc.fac _ ⟨j⟩) fun t m hm ↦
      hc.uniq (.mk t.pt (Discrete.natTrans fun j ↦ t.inj j.as)) m fun j ↦ hm j.as

namespace Functor

variable {D : Type u'} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D)

/-- The objects `B` such that `F` is bijective on the morphisms from `A` to every shift of `B`. -/
def homBijectiveRight (A : C) : ObjectProperty C :=
  fun B ↦ ∀ n : ℤ, Function.Bijective (F.map : (A ⟶ B⟦n⟧) → (F.obj A ⟶ F.obj (B⟦n⟧)))

/-- The objects `A` such that `F` is bijective on the morphisms from every shift of `A` to `B`. -/
def homBijectiveLeft (B : C) : ObjectProperty C :=
  fun A ↦ ∀ n : ℤ, Function.Bijective (F.map : (A⟦n⟧ ⟶ B) → (F.obj (A⟦n⟧) ⟶ F.obj B))

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- If `A` and `F(A)` are compact and `F` commutes with a direct sum, then `F` is bijective on the
morphisms from `A` to the sum as soon as it is on those to the summands. -/
theorem bijective_map_of_isColimit_cofan [F.Additive] {A : C} (hA : IsCompactObject.{w} A)
    (hFA : IsCompactObject.{w} (F.obj A)) {J : Type w} [PreservesColimitsOfShape (Discrete J) F]
    {E : J → C} {S : C} (j : ∀ i, E i ⟶ S) (hS : IsColimit (Cofan.mk S j))
    (h : ∀ i, Function.Bijective (F.map : (A ⟶ E i) → (F.obj A ⟶ F.obj (E i)))) :
    Function.Bijective (F.map : (A ⟶ S) → (F.obj A ⟶ F.obj S)) := by
  classical
  let φ : ∀ i, (A ⟶ E i) →+ (F.obj A ⟶ F.obj (E i)) := fun i ↦ F.mapAddHom
  have hφ : Function.Bijective (DirectSum.map φ) :=
    ⟨(DirectSum.map_injective φ).2 fun i ↦ (h i).1, (DirectSum.map_surjective φ).2 fun i ↦ (h i).2⟩
  have h₁ := bijective_cofanMap A hA j hS
  have h₂ := bijective_cofanMap (F.obj A) hFA (fun i ↦ F.map (j i))
    (isColimitMapCoconeCofanMkEquiv F E j (isColimitOfPreserves F hS))
  have he : (F.mapAddHom : (A ⟶ S) →+ _).comp (cofanMap A j) =
      (cofanMap (F.obj A) fun i ↦ F.map (j i)).comp (DirectSum.map φ) := by
    ext i x
    simp [cofanMap_of, φ]
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  have h₃ := h₂.comp hφ
  rwa [← AddMonoidHom.coe_comp, ← he] at h₃

/-- The map induced by an additive functor `F` on the morphisms out of `A`, natural in the
target. -/
def coyonedaMap [F.Additive] (A : C) :
    preadditiveCoyoneda.obj (op A) ⟶ F ⋙ preadditiveCoyoneda.obj (op (F.obj A)) where
  app B := AddCommGrpCat.ofHom F.mapAddHom
  naturality B B' f := by
    ext g
    exact F.map_comp g f

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- For an additive functor `F`, the transformation $\operatorname{Hom}(A, -) \to
\operatorname{Hom}(F(A), F(-))$ is an isomorphism at `B` if and only if `F` is bijective on the
morphisms from `A` to `B`. -/
theorem isIso_coyonedaMap_app_iff [F.Additive] (A B : C) :
    IsIso ((F.coyonedaMap A).app B) ↔
      Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) :=
  ConcreteCategory.isIso_iff_bijective ((F.coyonedaMap A).app B)

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Bijectivity of `F` on morphisms passes to retracts of the target. -/
theorem bijective_map_of_retract_right {A B B' : C} (r : Retract B B')
    (h : Function.Bijective (F.map : (A ⟶ B') → (F.obj A ⟶ F.obj B'))) :
    Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
  refine ⟨fun g g' hg ↦ ?_, fun g ↦ ?_⟩
  · have hi : g ≫ r.i = g' ≫ r.i := h.1 (by rw [F.map_comp, F.map_comp, hg])
    simpa using hi =≫ r.r
  · obtain ⟨x, hx⟩ := h.2 (g ≫ F.map r.i)
    exact ⟨x ≫ r.r, by rw [F.map_comp, hx, Category.assoc, ← F.map_comp, r.retract]; simp⟩

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Bijectivity of `F` on morphisms passes to retracts of the source. -/
theorem bijective_map_of_retract_left {A A' B : C} (r : Retract A A')
    (h : Function.Bijective (F.map : (A' ⟶ B) → (F.obj A' ⟶ F.obj B))) :
    Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
  refine ⟨fun g g' hg ↦ ?_, fun g ↦ ?_⟩
  · have hr : r.r ≫ g = r.r ≫ g' := h.1 (by rw [F.map_comp, F.map_comp, hg])
    simpa using r.i ≫= hr
  · obtain ⟨x, hx⟩ := h.2 (F.map r.r ≫ g)
    exact ⟨r.i ≫ x, by rw [F.map_comp, hx, ← Category.assoc, ← F.map_comp, r.retract]; simp⟩

variable [F.CommShift ℤ] [F.IsTriangulated] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]

/-- If `F` commutes with direct sums and `A` and `F(A)` are compact, and `F` is bijective on the
morphisms from `A` to the shifts of generators, then it is so on all morphisms out of `A`. -/
theorem homBijectiveRight_eq_top {A : C} (hA : IsCompactObject.{w} A)
    (hFA : IsCompactObject.{w} (F.obj A)) {P : ObjectProperty C}
    (hP : P.localizingClosure.{w} = ⊤) (h : P ≤ F.homBijectiveRight A) :
    F.homBijectiveRight A = ⊤ := by
  refine ObjectProperty.eq_top_of_localizingClosure_eq_top hP h (fun X m hX n ↦ ?_)
    (fun X Y r hY n ↦ F.bijective_map_of_retract_right (r.map (shiftFunctor C n)) (hY n))
    (fun T hT h₁ h₂ n ↦ ?_) fun J X ⟨p⟩ n ↦ ?_
  · exact F.bijective_map_of_retract_right
      (Retract.ofIso ((shiftFunctorAdd' C m n (m + n) rfl).app X).symm) (hX (m + n))
  · simp only [homBijectiveRight, ← isIso_coyonedaMap_app_iff] at h₁ h₂ ⊢
    exact StacksDraft.HomologicalDevissage.isIso_app_shift_obj₃ (F.coyonedaMap A) T hT h₁ h₂ n
  · have hc : IsColimit (Cofan.mk (X⟦n⟧) fun j ↦ (p.ι.app ⟨j⟩)⟦n⟧') :=
      (isColimitOfPreserves (shiftFunctor C n) p.isColimit).toCofan
    exact F.bijective_map_of_isColimit_cofan hA hFA _ hc fun j ↦ p.prop_diag_obj ⟨j⟩ n

/-- If `F` commutes with direct sums and is bijective on the morphisms from the shifts of
generators to `B`, then it is so on all morphisms into `B`. -/
theorem homBijectiveLeft_eq_top {B : C} {P : ObjectProperty C}
    (hP : P.localizingClosure.{w} = ⊤) (h : P ≤ F.homBijectiveLeft B) :
    F.homBijectiveLeft B = ⊤ := by
  have hnat {L L' : C} (l : L ⟶ L') (x : (𝟭 C).obj L' ⟶ B) :
      F.map ((𝟭 C).map l ≫ x) = F.map l ≫ F.map x := F.map_comp l x
  exact ObjectProperty.eq_top_of_localizingClosure_eq_top hP h
    (StacksDraft.CompactDevissage.shiftBijective_shift (𝟭 C) F (fun _ ↦ F.map) hnat)
    (fun X Y r hY n ↦ F.bijective_map_of_retract_left (r.map (shiftFunctor C n)) (hY n))
    (StacksDraft.CompactDevissage.shiftBijective_obj₃ (𝟭 C) F (fun _ ↦ F.map) hnat
      fun _ _ _ ↦ F.map_add)
    fun J X hX ↦ StacksDraft.CompactDevissage.shiftBijective_of_colimitsOfShape (𝟭 C) F
      (fun _ ↦ F.map) hnat X hX

/-- **Full faithfulness is detected on compact generators.** Let `F` be an exact functor which
commutes with direct sums. Suppose that each member `A` of a generating family of compact objects
is carried to a compact object, and that `F` is bijective on the morphisms from `A` to the shifts of
the members of a generating family, which may depend on `A`. Then `F` is fully faithful. -/
theorem full_and_faithful_of_localizingClosure {P : ObjectProperty C}
    (hP : P.localizingClosure.{w} = ⊤) (hPc : ∀ A, P A → IsCompactObject.{w} A)
    (hFP : ∀ A, P A → IsCompactObject.{w} (F.obj A))
    (h : ∀ A, P A → ∃ Q : ObjectProperty C, Q.localizingClosure.{w} = ⊤ ∧
      Q ≤ F.homBijectiveRight A) : F.Full ∧ F.Faithful := by
  have key (A B : C) : Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
    refine F.bijective_map_of_retract_left (.ofIso ((shiftFunctorZero C ℤ).app A).symm)
      ((F.homBijectiveLeft_eq_top hP (fun A hA n ↦ ?_)).ge A trivial 0)
    obtain ⟨Q, hQ, hQA⟩ := h A hA
    have hB := (F.homBijectiveRight_eq_top (hPc A hA) (hFP A hA) hQ hQA).ge B trivial (-n)
    exact F.bijective_map_of_retract_right
      (.ofIso ((shiftFunctorCompIsoId C (-n) n (by lia)).app B).symm) (F.bijective_map_shift n hB)
  exact ⟨⟨fun f ↦ (key _ _).2 f⟩, ⟨fun h ↦ (key _ _).1 h⟩⟩

omit [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] in
/-- If the objects of `P` finitely build the source of the exact functor `F`, and `F` carries them
into a thick subcategory `Q`, then `F` has values in `Q`. -/
theorem prop_obj_of_triangEnvelope_eq_top {P : ObjectProperty C} (hP : P.triangEnvelope = ⊤)
    (Q : ObjectProperty D) [Q.IsTriangulated] [Q.IsStableUnderRetracts]
    (h : ∀ X, P X → Q (F.obj X)) (X : C) : Q (F.obj X) := by
  have : (Q.inverseImage F).IsStableUnderRetracts := ⟨fun r hY ↦ Q.prop_of_retract (r.map F) hY⟩
  exact (ObjectProperty.triangEnvelope_le_iff (Q := Q.inverseImage F) P).2 h X (hP.ge X trivial)

/-- **The essential image.** Let `F` be a fully faithful exact functor which commutes with direct
sums. If its essential image contains generators of the target, then `F` is an equivalence. -/
theorem isEquivalence_of_localizingClosure [HasCoproducts.{w} C] [HasCoproducts.{w} D] [F.Full]
    [F.Faithful] {P : ObjectProperty D}
    (hP : P.localizingClosure.{w} = ⊤) (h : P ≤ F.essImage) : F.IsEquivalence := by
  have := F.essImage.isStableUnderRetracts_of_isClosedUnderCoproducts.{w}
  exact { essSurj := ⟨fun Y ↦ ObjectProperty.localizingClosure_le h Y (hP.ge Y trivial)⟩ }

end Functor

end CategoryTheory
