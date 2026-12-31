/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Localization/Pretriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Preliminaries.Categories.Localization.Saturated.Closure
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

/-!
# Localization of a pretriangulated category

A multiplicative system `W` of a pretriangulated category `C` is compatible with the triangulation
if it is stable under the shifts (MS5) and if two morphisms of `W` between the first two terms of
distinguished triangles, forming a commutative square, extend to a morphism of triangles whose third
component is in `W` (MS6). The morphisms inverted by an exact functor and the quasi-isomorphisms of
a homological functor form such systems, and they are saturated. An exact functor that inverts `W`
induces an exact functor on the localization.

## Main results

* `CategoryTheory.Functor.isSaturated_and_isCompatibleWithTriangulation_inverseImage_isomorphisms`:
  the morphisms inverted by an exact functor form a saturated multiplicative system compatible with
  the triangulation.
* `CategoryTheory.Functor.isSaturated_and_isCompatibleWithTriangulation`: so do the morphisms `f`
  such that `Hⁱ(f)` is an isomorphism for all `i`, where `H` is a homological functor.
* `CategoryTheory.Functor.isTriangulated_of_localization`: the functor that an exact functor induces
  on the localization is exact.

## Implementation notes

A saturated multiplicative system is `MorphismProperty.IsSaturated`, and the compatibility with the
triangulation is `MorphismProperty.IsCompatibleWithTriangulation`. Mathlib shows that
`ObjectProperty.trW` has calculi of fractions in a triangulated category; here the category is only
pretriangulated, and `P.trW` is assumed to be multiplicative.

## References

* [Stacks Project, Tag 05Q8](https://stacks.math.columbia.edu/tag/05Q8)
* [Stacks Project, Tag 05R2](https://stacks.math.columbia.edu/tag/05R2)
* [Stacks Project, Tag 05R4](https://stacks.math.columbia.edu/tag/05R4)
* [Stacks Project, Tag 05R5](https://stacks.math.columbia.edu/tag/05R5)
* [Stacks Project, Tag 05R7](https://stacks.math.columbia.edu/tag/05R7)
-/

@[expose] public section

universe v₁ v₂ v₃ v u₁ u₂ u₃ u

/-! ### Compatibility with the triangulated structure: MS5 and MS6 -/

add_to_stacks 05R2 "a multiplicative system compatible with the triangulated structure"
  CategoryTheory.MorphismProperty.IsCompatibleWithTriangulation
add_to_stacks 05R2 "MS5, for all shifts `[n]`"
  CategoryTheory.MorphismProperty.IsCompatibleWithTriangulation.toIsCompatibleWithShift
add_to_stacks 05R2 "MS6"
  CategoryTheory.MorphismProperty.IsCompatibleWithTriangulation.compatible_with_triangulation

/-! ### The calculi of fractions of `P.trW` over a pre-triangulated category -/

section Shared

open CategoryTheory Limits Pretriangulated MorphismProperty

/-- If `f ≫ g` and `g ≫ h` are isomorphisms, then so is `g`. -/
private lemma isIso_of_isIso_comp_of_isIso_comp {C : Type u₁} [Category.{v₁} C] {X Y Z T : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) (hfg : IsIso (f ≫ g)) (hgh : IsIso (g ≫ h)) :
    IsIso g := by
  have : IsSplitEpi g := ⟨⟨inv (f ≫ g) ≫ f, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
  have : IsSplitMono g := ⟨⟨h ≫ inv (g ≫ h), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩
  exact isIso_of_mono_of_isSplitEpi g

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `P` be a triangulated subcategory. If the morphisms with cone in `P` are closed under
composition, then they have a left calculus of fractions. -/
private lemma trW_hasLeftCalculusOfFractions (P : ObjectProperty C) [P.IsTriangulated]
    [P.trW.IsMultiplicative] : P.trW.HasLeftCalculusOfFractions where
  exists_leftFraction X Y φ := by
    obtain ⟨Z, f, g, hT, mem⟩ := φ.hs
    obtain ⟨Y', s', f', mem'⟩ := distinguished_cocone_triangle₂ (g ≫ φ.f⟦(1 : ℤ)⟧')
    obtain ⟨b, ⟨hb₁, _⟩⟩ :=
      complete_distinguished_triangle_morphism₂ _ _ hT mem' φ.f (𝟙 Z) (by simp)
    exact ⟨MorphismProperty.LeftFraction.mk b s' ⟨_, _, _, mem', mem⟩, hb₁.symm⟩
  ext := by
    rintro X' X Y f₁ f₂ s ⟨Z, g, h, hT, mem⟩ hf₁
    have hf₂ : s ≫ (f₁ - f₂) = 0 := by rw [Preadditive.comp_sub, hf₁, sub_self]
    obtain ⟨q, hq⟩ := Triangle.yoneda_exact₂ _ hT _ hf₂
    obtain ⟨Y', r, t, mem'⟩ := distinguished_cocone_triangle q
    refine ⟨Y', r, ⟨_, _, _, rot_of_distTriang _ mem', P.le_shift _ _ mem⟩, ?_⟩
    have eq := comp_distTriang_mor_zero₁₂ _ mem'
    dsimp at eq
    rw [← sub_eq_zero, ← Preadditive.sub_comp, hq, Category.assoc, eq, comp_zero]

/-- Let `P` be a triangulated subcategory. If the morphisms with cone in `P` are closed under
composition, then they have a right calculus of fractions. -/
private lemma trW_hasRightCalculusOfFractions (P : ObjectProperty C) [P.IsTriangulated]
    [P.trW.IsMultiplicative] : P.trW.HasRightCalculusOfFractions where
  exists_rightFraction X Y φ := by
    obtain ⟨Z, f, g, hT, mem⟩ := φ.hs
    obtain ⟨X', f', h', mem'⟩ := distinguished_cocone_triangle₁ (φ.f ≫ f)
    obtain ⟨a, ⟨ha₁, _⟩⟩ :=
      complete_distinguished_triangle_morphism₁ _ _ mem' hT φ.f (𝟙 Z) (by simp)
    exact ⟨MorphismProperty.RightFraction.mk f' ⟨_, _, _, mem', mem⟩ a, ha₁⟩
  ext Y Z Z' f₁ f₂ s hs hf₁ := by
    rw [P.trW_iff'] at hs
    obtain ⟨Z, g, h, hT, mem⟩ := hs
    have hf₂ : (f₁ - f₂) ≫ s = 0 := by rw [Preadditive.sub_comp, hf₁, sub_self]
    obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₂ _ hT _ hf₂
    obtain ⟨Y', r, t, mem'⟩ := distinguished_cocone_triangle₁ q
    refine ⟨Y', r, ⟨_, _, _, mem', mem⟩, ?_⟩
    have eq := comp_distTriang_mor_zero₁₂ _ mem'
    dsimp at eq
    rw [← sub_eq_zero, ← Preadditive.comp_sub, hq, reassoc_of% eq, zero_comp]

/-- Let `W` be stable under the shifts. If the third component of a morphism of distinguished
triangles is in `W` whenever the first two are, then `W` is compatible with the triangulation. -/
private lemma isCompatibleWithTriangulation_of_hom₃ (W : MorphismProperty C)
    [W.IsCompatibleWithShift ℤ]
    (h : ∀ {T₁ T₂ : Triangle C} (φ : T₁ ⟶ T₂), T₁ ∈ distTriang C → T₂ ∈ distTriang C →
      W φ.hom₁ → W φ.hom₂ → W φ.hom₃) : W.IsCompatibleWithTriangulation where
  compatible_with_triangulation T₁ T₂ hT₁ hT₂ a b ha hb comm := by
    obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ a b comm
    exact ⟨c, h (Triangle.homMk T₁ T₂ a b c comm hc₂ hc₃) hT₁ hT₂ ha hb, hc₂, hc₃⟩

end Shared

/-! ### The morphisms inverted by an exact functor -/

section InverseImage

open CategoryTheory Limits Pretriangulated MorphismProperty

section

variable {D : Type u₂} [Category.{v₂} D]

/-- Zero objects are closed under isomorphisms. -/
private instance isZero_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (IsZero (C := D)) where
  of_iso e h := h.of_iso e.symm

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The zero objects form a triangulated subcategory. -/
private instance isZero_isTriangulated :
    ObjectProperty.IsTriangulated (IsZero (C := D)) where
  isStableUnderShiftBy a := ⟨fun _ h ↦ (shiftFunctor D a).map_isZero h⟩
  ext₂' T hT h₁ h₃ := ⟨T.obj₂, Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃, ⟨Iso.refl _⟩⟩

/-- The morphisms whose cone is zero are the isomorphisms. -/
private lemma trW_isZero :
    ObjectProperty.trW (IsZero (C := D)) = isomorphisms D := by
  ext X Y f
  rw [isomorphisms.iff]
  constructor
  · rintro ⟨Z, g, h, hT, mem⟩
    exact (Triangle.isZero₃_iff_isIso₁ (Triangle.mk f g h) hT).1 mem
  · intro hf
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
    exact ⟨Z, g, h, hT, (Triangle.isZero₃_iff_isIso₁ _ hT).2 hf⟩

end

section

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- If a functor `F` inverts `f ≫ g` and `g ≫ h`, then it inverts `g`. -/
private lemma inverseImage_isomorphisms_mem_of_comp_mem_comp (F : C ⥤ D) {X Y Z T : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) (hfg : (isomorphisms D).inverseImage F (f ≫ g))
    (hgh : (isomorphisms D).inverseImage F (g ≫ h)) :
    (isomorphisms D).inverseImage F g := by
  rw [inverseImage_iff, isomorphisms.iff] at hfg hgh ⊢
  rw [F.map_comp] at hfg hgh
  exact isIso_of_isIso_comp_of_isIso_comp _ _ _ hfg hgh

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- An exact functor `F` inverts a morphism if and only if it maps its cone to zero. -/
private lemma trW_kernel (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    ObjectProperty.trW F.kernel = (isomorphisms D).inverseImage F := by
  ext X Y f
  rw [ObjectProperty.inverseImage_trW_iff, trW_isZero, inverseImage_iff]

/-- The morphisms inverted by an exact functor form a class compatible with the triangulation. -/
private lemma inverseImage_isomorphisms_isCompatibleWithTriangulation
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    ((isomorphisms D).inverseImage F).IsCompatibleWithTriangulation :=
  have : ((isomorphisms D).inverseImage F).IsCompatibleWithShift ℤ := trW_kernel F ▸ inferInstance
  isCompatibleWithTriangulation_of_hom₃ _ fun φ hT₁ hT₂ ha hb ↦ by
    rw [inverseImage_iff, isomorphisms.iff] at ha hb ⊢
    exact isIso₃_of_isIso₁₂ (F.mapTriangle.map φ) (F.map_distinguished _ hT₁)
      (F.map_distinguished _ hT₂) ha hb

end

namespace CategoryTheory

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- Let `F` be an exact functor of pretriangulated categories. The morphisms inverted by `F` form
a saturated multiplicative system compatible with the triangulation. -/
@[stacks 05R4, sga "4½ Etat_0 2.2" "partial"]
theorem Functor.isSaturated_and_isCompatibleWithTriangulation_inverseImage_isomorphisms
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    ((isomorphisms D).inverseImage F).IsSaturated ∧
      ((isomorphisms D).inverseImage F).IsCompatibleWithTriangulation := by
  have h := trW_kernel F
  have : (ObjectProperty.trW F.kernel).IsMultiplicative := h ▸ inferInstance
  exact ⟨⟨h ▸ trW_hasLeftCalculusOfFractions F.kernel,
      h ▸ trW_hasRightCalculusOfFractions F.kernel,
      inverseImage_isomorphisms_mem_of_comp_mem_comp F⟩,
    inverseImage_isomorphisms_isCompatibleWithTriangulation F⟩

end CategoryTheory

end InverseImage

/-! ### The quasi-isomorphisms of a homological functor -/

section Homological

open CategoryTheory Limits Pretriangulated ComposableArrows

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A : Type u₂} [Category.{v₂} A] [Abelian A] (H : D ⥤ A) [H.IsHomological] [H.ShiftSequence ℤ]

/-- Let `H` be a homological functor and `φ` a morphism of distinguished triangles. If `Hⁱ(φ₁)` and
`Hⁱ(φ₂)` are isomorphisms for all `i`, then so is `Hⁿ(φ₃)`. -/
private lemma isIso_shift_map_hom₃ {T₁ T₂ : Triangle D} (hT₁ : T₁ ∈ distTriang D)
    (hT₂ : T₂ ∈ distTriang D) (φ : T₁ ⟶ T₂)
    (h₁ : ∀ i : ℤ, IsIso ((H.shift i).map φ.hom₁))
    (h₂ : ∀ i : ℤ, IsIso ((H.shift i).map φ.hom₂)) (n : ℤ) :
    IsIso ((H.shift n).map φ.hom₃) := by
  have := h₁ n
  have := h₁ (n + 1)
  have := h₂ n
  have := h₂ (n + 1)
  let Φ : H.homologySequenceComposableArrows₅ T₁ n (n + 1) rfl ⟶
      H.homologySequenceComposableArrows₅ T₂ n (n + 1) rfl :=
    homMk₅ ((H.shift n).map φ.hom₁) ((H.shift n).map φ.hom₂) ((H.shift n).map φ.hom₃)
      ((H.shift (n + 1)).map φ.hom₁) ((H.shift (n + 1)).map φ.hom₂)
      ((H.shift (n + 1)).map φ.hom₃)
      ((CommSq.mk φ.comm₁).map (H.shift n)).w ((CommSq.mk φ.comm₂).map (H.shift n)).w
      (H.homologySequenceδ_naturality φ n (n + 1) rfl).symm
      ((CommSq.mk φ.comm₁).map (H.shift (n + 1))).w
      ((CommSq.mk φ.comm₂).map (H.shift (n + 1))).w
  refine Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono' (k := 0) (by lia)
    (H.homologySequenceComposableArrows₅_exact T₁ hT₁ n (n + 1) rfl)
    (H.homologySequenceComposableArrows₅_exact T₂ hT₂ n (n + 1) rfl) Φ
    0 1 2 3 4 rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ <;> dsimp [Φ] <;> infer_instance

/-- The quasi-isomorphisms of a homological functor are closed under composition. -/
private lemma homologicalKernel_trW_isMultiplicative :
    H.homologicalKernel.trW.IsMultiplicative where
  id_mem X := H.homologicalKernel.trW_of_isIso (𝟙 X)
  comp_mem f g hf hg := by
    rw [H.mem_homologicalKernel_trW_iff] at hf hg ⊢
    intro n
    have := hf n
    have := hg n
    rw [Functor.map_comp]
    infer_instance

/-- If `f ≫ g` and `g ≫ h` are quasi-isomorphisms of `H`, then so is `g`. -/
private lemma homologicalKernel_trW_mem_of_comp_mem_comp {X Y Z T : D} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ T) (hfg : H.homologicalKernel.trW (f ≫ g))
    (hgh : H.homologicalKernel.trW (g ≫ h)) : H.homologicalKernel.trW g := by
  rw [H.mem_homologicalKernel_trW_iff] at hfg hgh ⊢
  exact fun n ↦ isIso_of_isIso_comp_of_isIso_comp ((H.shift n).map f) _ ((H.shift n).map h)
    (by simpa using hfg n) (by simpa using hgh n)

/-- The quasi-isomorphisms of a homological functor are compatible with the triangulation. -/
private lemma homologicalKernel_trW_isCompatibleWithTriangulation :
    H.homologicalKernel.trW.IsCompatibleWithTriangulation :=
  isCompatibleWithTriangulation_of_hom₃ _ fun φ hT₁ hT₂ ha hb ↦
    (H.mem_homologicalKernel_trW_iff _).2 fun n ↦ isIso_shift_map_hom₃ H hT₁ hT₂ φ
      ((H.mem_homologicalKernel_trW_iff _).1 ha) ((H.mem_homologicalKernel_trW_iff _).1 hb) n

end Homological

section HomologicalMain

open CategoryTheory Limits Pretriangulated

/-- Let `H : D ⥤ A` be a homological functor from a pretriangulated to an abelian category. The
morphisms `f` such that `Hⁱ(f)` is an isomorphism for all `i ∈ ℤ` form a saturated multiplicative
system compatible with the triangulation. -/
@[stacks 05R5]
theorem CategoryTheory.Functor.isSaturated_and_isCompatibleWithTriangulation
    {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {A : Type u₂} [Category.{v₂} A] [Abelian A] (H : D ⥤ A) [H.IsHomological]
    (S : MorphismProperty D)
    (hS : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), S f ↔ ∀ i : ℤ, IsIso (H.map (f⟦i⟧'))) :
    S.IsSaturated ∧ S.IsCompatibleWithTriangulation := by
  let _ : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  have hSW : S = H.homologicalKernel.trW := by
    ext X Y f
    exact (hS f).trans (H.mem_homologicalKernel_trW_iff f).symm
  subst hSW
  have := homologicalKernel_trW_isMultiplicative H
  exact ⟨⟨trW_hasLeftCalculusOfFractions _, trW_hasRightCalculusOfFractions _,
      homologicalKernel_trW_mem_of_comp_mem_comp H⟩,
    homologicalKernel_trW_isCompatibleWithTriangulation H⟩

end HomologicalMain

/-! ### Exactness of a functor factoring through the localization -/

section Factorization

open CategoryTheory Limits Pretriangulated Localization

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] (L : C ⥤ D)
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [L.CommShift ℤ] [L.IsTriangulated] [L.mapArrow.EssSurj]
  (W : MorphismProperty C) [L.IsLocalization W]

/-- Let `W` be a multiplicative system compatible with the triangulation of `C`, and let `L : C ⥤ D`
be the localization functor. If an exact functor `F` factors through `L` as `F'`, then `F'` is exact
for the commutation with the shift that it inherits from `F`. -/
@[stacks 05R7 "(2)", sga "4½ Etat_0 Problem2" "G is exact", sga "4½ Etat_0 2.3.2" "partial"]
theorem isTriangulated_of_localization
    {E : Type u₃} [Category.{v₃} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (F : C ⥤ E) [F.CommShift ℤ] [F.IsTriangulated] (F' : D ⥤ E) [Lifting L W F F'] :
    letI := commShiftOfLocalization L W ℤ F F'
    F'.IsTriangulated :=
  let := commShiftOfLocalization L W ℤ F F'
  isTriangulated_of_precomp_iso (Lifting.iso L W F F')

end CategoryTheory.Functor

add_to_stacks 05R7 "(1)" CategoryTheory.Functor.isHomological_of_localization

end Factorization

end
