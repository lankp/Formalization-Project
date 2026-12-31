/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Quotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.Categories.Localization.Saturated.Defs
public import Preliminaries.DerivedCategories.ZeroRetract
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Preliminaries.DerivedCategories.Localization.IndexCategory
import Preliminaries.DerivedCategories.Localization.Pretriangulated
import Preliminaries.DerivedCategories.Localization.Resolutions

/-!
# Quotients of a triangulated category

Let `P` be a full triangulated subcategory of a triangulated category `C`. The quotient `C/P` is the
localization of `C` at the class `P.trW` of the morphisms whose cone lies in `P`.

## Main definitions

* `CategoryTheory.ObjectProperty.IsSaturated`: saturated subcategories, also called thick
  subcategories.
* `CategoryTheory.ObjectProperty.verdierQuotient`: the quotient category.

## Main results

* `CategoryTheory.Functor.isTriangulated_and_isSaturated_kernel`: the kernel of an exact functor is
  a saturated pretriangulated subcategory.
* `CategoryTheory.Functor.isTriangulated_and_isSaturated_homologicalKernel`: the kernel of a
  homological functor is a saturated pretriangulated subcategory.
* `CategoryTheory.ObjectProperty.kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel`: the kernel
  of a quotient functor consists of the direct summands of the objects of `P`. It is the smallest
  strictly full, saturated triangulated subcategory that contains `P`.
* `CategoryTheory.ObjectProperty.isLeast_trW_kernel_and_kernel_eq_self`: saturated multiplicative
  systems and strictly full, saturated triangulated subcategories determine each other.
* `CategoryTheory.Functor.isSaturated_homologicalKernel_and_mem_trW_iff_and_exists_lift`: a
  homological functor `H` factors through the quotient by its kernel, which is the localization at
  the morphisms `f` such that all `Hⁱ(f)` are isomorphisms.

## Implementation notes

A pretriangulated subcategory is a property of objects with
`CategoryTheory.ObjectProperty.IsTriangulated`. It is strictly full if it is
`CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms`, which is not assumed. A quotient functor
is any functor `L` with `L.IsLocalization P.trW`.

## References

* [Stacks Project, Tag 05RB](https://stacks.math.columbia.edu/tag/05RB)
* [Stacks Project, Tag 05RC](https://stacks.math.columbia.edu/tag/05RC)
* [Stacks Project, Tag 05RD](https://stacks.math.columbia.edu/tag/05RD)
* [Stacks Project, Tag 05RI](https://stacks.math.columbia.edu/tag/05RI)
* [Stacks Project, Tag 05RK](https://stacks.math.columbia.edu/tag/05RK)
* [Stacks Project, Tag 05RL](https://stacks.math.columbia.edu/tag/05RL)
* [Stacks Project, Tag 05RM](https://stacks.math.columbia.edu/tag/05RM)
-/

@[expose] public section

universe v v' v'' v₁ v₂ u u' u'' u₁ u₂

/-! ### Saturated properties of objects -/

section Saturated

namespace CategoryTheory.ObjectProperty

open Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (P : ObjectProperty C)

/-- A property `P` of objects of a category with zero morphisms is saturated if `X` and `Y` are
isomorphic to objects of `P` whenever `X ⊞ Y` is. A saturated pretriangulated subcategory is also
called thick. -/
@[stacks 05RB, sga "4½ Etat_0 2.1.1" "partial"]
class IsSaturated : Prop where
  /-- If `X ⊞ Y` is isomorphic to an object satisfying `P`, then so is `X`. -/
  isoClosure_of_biprod_left {X Y : C} [HasBinaryBiproduct X Y] (h : P.isoClosure (X ⊞ Y)) :
    P.isoClosure X
  /-- If `X ⊞ Y` is isomorphic to an object satisfying `P`, then so is `Y`. -/
  isoClosure_of_biprod_right {X Y : C} [HasBinaryBiproduct X Y] (h : P.isoClosure (X ⊞ Y)) :
    P.isoClosure Y

/-- A property of objects that is stable under retracts is saturated. -/
lemma IsSaturated.of_isStableUnderRetracts [P.IsStableUnderRetracts] : P.IsSaturated where
  isoClosure_of_biprod_left h := by
    rw [P.isoClosure_eq_self] at h ⊢
    exact IsStableUnderRetracts.of_biprod_left P h
  isoClosure_of_biprod_right h := by
    rw [P.isoClosure_eq_self] at h ⊢
    exact IsStableUnderRetracts.of_biprod_right P h

end CategoryTheory.ObjectProperty

end Saturated

/-! ### Retracts, saturation, and the kernel of a functor -/

section Retracts

open CategoryTheory Limits ObjectProperty

variable {C : Type u} [Category.{v} C]

namespace CategoryTheory.ObjectProperty

/-- If the closure of `P` under isomorphisms is stable under retracts, then `P` is saturated. -/
theorem isSaturated_of_isStableUnderRetracts_isoClosure [HasZeroMorphisms C]
    (P : ObjectProperty C) [P.isoClosure.IsStableUnderRetracts] : P.IsSaturated where
  isoClosure_of_biprod_left := IsStableUnderRetracts.of_biprod_left _
  isoClosure_of_biprod_right := IsStableUnderRetracts.of_biprod_right _

end CategoryTheory.ObjectProperty

/-- The kernel of a functor `F` on a category with shifts, which consists of the objects `X` with
`F(X⟦n⟧) = 0` for all `n`, is stable under retracts. -/
private theorem isStableUnderRetracts_homologicalKernel {A : Type u'} [Category.{v'} A]
    [HasShift C ℤ] [HasZeroMorphisms A] (F : C ⥤ A) :
    F.homologicalKernel.IsStableUnderRetracts where
  of_retract h hY n := (hY n).of_retract (h.map (shiftFunctor C n ⋙ F))

end Retracts

/-! ### The kernel of a localization functor -/

section Model

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C]

/-- An equivalence of categories preserves and reflects zero objects. -/
private theorem isZero_functor_obj_iff {D₁ : Type u₁} {D₂ : Type u₂} [Category.{v₁} D₁]
    [Category.{v₂} D₂] (e : D₁ ≌ D₂) (X : D₁) : IsZero (e.functor.obj X) ↔ IsZero X :=
  ⟨fun h ↦ IsZero.of_full_of_faithful_of_isZero e.functor X h,
    fun h ↦ IsZero.of_full_of_faithful_of_isZero e.inverse _
      (h.of_iso (e.unitIso.app X).symm)⟩

/-- Two localization functors for the same class of morphisms have the same kernel. -/
private theorem kernel_eq_of_isLocalization {D₁ : Type u₁} {D₂ : Type u₂} [Category.{v₁} D₁]
    [Category.{v₂} D₂] (W : MorphismProperty C) (L₁ : C ⥤ D₁) (L₂ : C ⥤ D₂)
    [L₁.IsLocalization W] [L₂.IsLocalization W] : L₁.kernel = L₂.kernel := by
  ext Z
  exact (isZero_functor_obj_iff (Localization.uniq L₁ L₂ W) (L₁.obj Z)).symm.trans
    ((Localization.compUniqFunctor L₁ L₂ W).app Z).isZero_iff

/-- The kernel of a functor is closed under isomorphisms. -/
private theorem isClosedUnderIsomorphisms_kernel {D₁ : Type u₁} [Category.{v₁} D₁]
    (L : C ⥤ D₁) : L.kernel.IsClosedUnderIsomorphisms where
  of_iso e h := h.of_iso (L.mapIso e).symm

end Model

/-! ### The kernel of an exact functor -/

section KernelExact

open CategoryTheory Limits Pretriangulated ObjectProperty ZeroObject

section

variable {D : Type u'} [Category.{v'} D]

/-- The zero objects are stable under retracts. -/
private theorem isStableUnderRetracts_isZero :
    IsStableUnderRetracts (IsZero : ObjectProperty D) where
  of_retract h hY := hY.of_iso
    { hom := h.i, inv := h.r, hom_inv_id := h.retract, inv_hom_id := hY.eq_of_src _ _ }

/-- The zero objects are stable under shifts that preserve zero morphisms. -/
private theorem isStableUnderShift_isZero {A : Type*} [AddMonoid A] [HasShift D A]
    [HasZeroMorphisms D] [∀ a : A, (shiftFunctor D a).PreservesZeroMorphisms] :
    IsStableUnderShift (IsZero : ObjectProperty D) A where
  isStableUnderShiftBy a := ⟨fun _ hX ↦ (shiftFunctor D a).map_isZero hX⟩

end

section

variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- If two of the objects of a distinguished triangle, the first and the third, are zero, then so is
the second. -/
private theorem isTriangulatedClosed₂_isZero :
    IsTriangulatedClosed₂ (IsZero : ObjectProperty D) :=
  .mk' fun T hT ↦ Triangle.isZero₂_of_isZero₁₃ T hT

/-- The zero objects of a pretriangulated category form a triangulated subcategory. -/
private theorem isTriangulated_isZero :
    ObjectProperty.IsTriangulated (IsZero : ObjectProperty D) where
  toIsStableUnderShift := isStableUnderShift_isZero
  toIsTriangulatedClosed₂ := isTriangulatedClosed₂_isZero

end

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- Let `F : C ⥤ D` be an exact functor of pretriangulated categories. The objects `X` with
`F(X) = 0` form a saturated pretriangulated subcategory of `C`. -/
@[stacks 05RC, sga "4½ Etat_0 2.2" "thickness"]
theorem isTriangulated_and_isSaturated_kernel (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] :
    F.kernel.IsTriangulated ∧ F.kernel.IsSaturated :=
  have := isTriangulated_isZero (D := D)
  have := isStableUnderRetracts_isZero (D := D)
  have := isStableUnderRetracts_inverseImage IsZero F
  ⟨inferInstance, IsSaturated.of_isStableUnderRetracts F.kernel⟩

end CategoryTheory.Functor

end KernelExact

/-! ### The kernel of a homological functor -/

section KernelHomological

open CategoryTheory Limits Pretriangulated ObjectProperty

namespace CategoryTheory.Functor

variable {C : Type u} {A : Type u'} [Category.{v} C] [Category.{v'} A]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Abelian A]

/-- Let `H : C ⥤ A` be a homological functor from a pretriangulated to an abelian category. The
objects `X` with `H(X⟦n⟧) = 0` for all `n` form a saturated pretriangulated subcategory of `C`. -/
@[stacks 05RD, sga "4½ Etat_0 2.4.1" "thickness"]
theorem isTriangulated_and_isSaturated_homologicalKernel (H : C ⥤ A) [H.IsHomological] :
    H.homologicalKernel.IsTriangulated ∧ H.homologicalKernel.IsSaturated :=
  have := isStableUnderRetracts_homologicalKernel H
  ⟨inferInstance, IsSaturated.of_isStableUnderRetracts _⟩

end CategoryTheory.Functor

end KernelHomological

/-! ### The quotient category -/

section QuotientCategory

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The quotient `C/P` of a pretriangulated category `C` by a subcategory `P`: the localization of
`C` at the class `P.trW` of the morphisms whose cone lies in `P`. The quotient functor is `P.trW.Q`.
If `C` is triangulated and `P` is a full triangulated subcategory, then `P.trW` is a multiplicative
system. -/
@[stacks 05RI, sga "4½ Etat_0 2.3.3", sga "4½ Etat_0 2.5"]
abbrev verdierQuotient (P : ObjectProperty C) : Type u :=
  P.trW.Localization

end CategoryTheory.ObjectProperty

end QuotientCategory

/-! ### The kernel of a quotient functor -/

section QuotientKernel

open CategoryTheory Limits Pretriangulated ObjectProperty ZeroObject

section

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- If a localization of `C` at `P.trW` sends `Z` to zero, then there is an object `Z'` such that
`Z ⊞ Z'` is isomorphic to an object of `P`. This is a part of [Stacks, Tag 05R8]. -/
private lemma exists_isoClosure_biprod (P : ObjectProperty C) [P.IsTriangulated]
    [IsTriangulated C] (L : C ⥤ D) [L.IsLocalization P.trW] {Z : C} (hZ : IsZero (L.obj Z)) :
    ∃ Z' : C, P.isoClosure (Z ⊞ Z') := by
  obtain ⟨Y, s, hs, fac⟩ :=
    (MorphismProperty.map_eq_iff_precomp L P.trW (𝟙 Z) 0).1 (hZ.eq_of_src _ _)
  rw [Category.comp_id, comp_zero] at fac
  rw [fac] at hs
  obtain ⟨W, g, h, hT, hW⟩ := (P.trW_iff _).1 hs
  obtain ⟨e, -, -⟩ :=
    exists_iso_binaryBiproduct_of_distTriang _ (rot_of_distTriang _ hT) (by aesop_cat)
  exact ⟨_, P.isoClosure.prop_of_iso e (P.le_isoClosure _ hW)⟩

/-- The objects of `P` lie in the kernel of an additive localization of `C` at `P.trW`. -/
private lemma le_kernel (P : ObjectProperty C) [P.IsTriangulated] (L : C ⥤ D) [Preadditive D]
    [L.Additive] [L.IsLocalization P.trW] : P ≤ L.kernel := by
  intro X hX
  have h : P.trW (0 : X ⟶ 0) :=
    ObjectProperty.trW.mk P (rot_of_distTriang _ (contractible_distinguished X))
      (IsStableUnderShiftBy.le_shift (a := (1 : ℤ)) X hX)
  have := Localization.inverts L P.trW _ h
  exact (L.map_isZero (isZero_zero C)).of_iso (asIso (L.map (0 : X ⟶ (0 : C))))

end

namespace CategoryTheory.ObjectProperty

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]

/-- Let `P` be a full triangulated subcategory of a triangulated category `C`, and let `L` be a
localization of `C` at `P.trW`. An object `Z` lies in the kernel of `L` if and only if there is an
object `Z'` such that `Z ⊞ Z'` is isomorphic to an object of `P`. The kernel of `L` is the smallest
strictly full, saturated triangulated subcategory that contains `P`. -/
@[stacks 05RK]
theorem kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel
    (P : ObjectProperty C) [P.IsTriangulated] (L : C ⥤ D) [L.IsLocalization P.trW] :
    (∀ Z : C, L.kernel Z ↔ ∃ Z' : C, P.isoClosure (Z ⊞ Z')) ∧
      IsLeast {P' : ObjectProperty C | P'.IsClosedUnderIsomorphisms ∧ P'.IsTriangulated ∧
        P'.IsSaturated ∧ P ≤ P'} L.kernel := by
  obtain ⟨htri, hsat⟩ := Functor.isTriangulated_and_isSaturated_kernel P.trW.Q
  have hP : P ≤ P.trW.Q.kernel := le_kernel P P.trW.Q
  have hker : L.kernel = P.trW.Q.kernel := kernel_eq_of_isLocalization P.trW L P.trW.Q
  have := isClosedUnderIsomorphisms_kernel L
  have htriL : L.kernel.IsTriangulated := by rw [hker]; exact htri
  have hsatL : L.kernel.IsSaturated := by rw [hker]; exact hsat
  have hle : P ≤ L.kernel := by rw [hker]; exact hP
  have key : ∀ (P' : ObjectProperty C) [P'.IsClosedUnderIsomorphisms] [P'.IsSaturated],
      P ≤ P' → ∀ Z : C, (∃ Z' : C, P.isoClosure (Z ⊞ Z')) → P' Z :=
    fun P' _ _ hP' Z ⟨_, hZ'⟩ ↦ P'.isoClosure_eq_self.le _
      (IsSaturated.isoClosure_of_biprod_left (monotone_isoClosure hP' _ hZ'))
  have hiff : ∀ Z : C, L.kernel Z ↔ ∃ Z' : C, P.isoClosure (Z ⊞ Z') :=
    fun Z ↦ ⟨fun hZ ↦ exists_isoClosure_biprod P L hZ, key _ hle Z⟩
  refine ⟨hiff, ⟨⟨inferInstance, htriL, hsatL, hle⟩, ?_⟩⟩
  intro P' hP'
  obtain ⟨h₁, -, h₃, h₄⟩ := hP'
  exact fun Z hZ ↦ key P' h₄ Z ((hiff Z).1 hZ)

end CategoryTheory.ObjectProperty

end QuotientKernel

/-! ### The correspondence between multiplicative systems and thick subcategories -/

section Correspondence

open CategoryTheory Limits Pretriangulated MorphismProperty

section

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- Let `L` be an exact functor. The cone of a morphism `f` lies in the kernel of `L` if and only if
`L(f)` is an isomorphism. -/
private theorem trW_kernel_iff_isIso_map (L : C ⥤ D) [L.CommShift ℤ]
    [L.IsTriangulated] {X Y : C} (f : X ⟶ Y) : L.kernel.trW f ↔ IsIso (L.map f) := by
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  exact (ObjectProperty.trW_iff_of_distinguished L.kernel (Triangle.mk f g h) hT).trans
    ((Triangle.isZero₃_iff_isIso₁ (L.mapTriangle.obj (Triangle.mk f g h))
      (L.map_distinguished _ hT)).trans (by rfl))

end

section

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Let `S` be a multiplicative system compatible with the triangulated structure, and let `L` be a
localization of `C` at `S`. The cone of a morphism lies in the kernel of `L` if and only if the
morphism lies in the saturation of `S`. -/
private theorem trW_kernel_eq_invertedClosure (S : MorphismProperty C)
    [S.HasLeftCalculusOfFractions] [S.IsCompatibleWithTriangulation] (L : C ⥤ D)
    [L.IsLocalization S] : L.kernel.trW = S.invertedClosure := by
  rw [kernel_eq_of_isLocalization S L S.Q]
  ext X Y f
  exact trW_kernel_iff_isIso_map S.Q f

end

namespace CategoryTheory.ObjectProperty

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]

/-- Let `C` be a triangulated category. For a multiplicative system `S` compatible with the
triangulated structure and a localization `L` of `C` at `S`, the morphisms whose cone lies in the
kernel of `L` form the smallest saturated multiplicative system that contains `S`. For a strictly
full, saturated triangulated subcategory `P`, the kernel of a localization of `C` at `P.trW` is
`P`. -/
theorem isLeast_trW_kernel_and_kernel_eq_self :
    (∀ (S : MorphismProperty C) [S.HasLeftCalculusOfFractions]
        [S.HasRightCalculusOfFractions] [S.IsCompatibleWithTriangulation]
        (L : C ⥤ D) [L.IsLocalization S],
      IsLeast {S' : MorphismProperty C | S'.IsSaturated ∧ S ≤ S'} L.kernel.trW) ∧
    (∀ (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsSaturated]
        (L : C ⥤ D) [L.IsLocalization P.trW],
      L.kernel = P) := by
  refine ⟨fun S _ _ _ L _ ↦ ?_, fun P _ _ _ L _ ↦ ?_⟩
  · rw [trW_kernel_eq_invertedClosure S L]
    exact ⟨⟨MorphismProperty.isSaturated_invertedClosure S,
        MorphismProperty.le_invertedClosure S⟩,
      fun S' hS' ↦ MorphismProperty.invertedClosure_le_of_isSaturated S S' hS'.1 hS'.2⟩
  · obtain ⟨-, hmem, hlb⟩ :=
      kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel P L
    exact le_antisymm (hlb ⟨inferInstance, inferInstance, inferInstance, le_rfl⟩) hmem.2.2.2

end CategoryTheory.ObjectProperty

end Correspondence

/-! ### The quasi-isomorphisms of a homological functor -/

section Quasi

open CategoryTheory Limits Pretriangulated ObjectProperty

section

variable {C : Type u} {A : Type u'} {D : Type u''} [Category.{v} C] [Category.{v'} A]
  [Category.{v''} D]

/-- A functor that inverts the morphisms of `W` factors through a localization at `W`. -/
private theorem exists_lift_of_isInvertedBy {W : MorphismProperty C} {F : C ⥤ A}
    (hF : W.IsInvertedBy F) (L : C ⥤ D) [L.IsLocalization W] :
    ∃ F' : D ⥤ A, Nonempty (L ⋙ F' ≅ F) :=
  ⟨Localization.lift F hF L, ⟨Localization.fac F hF L⟩⟩

end

section

variable {C : Type u} {A : Type u'} [Category.{v} C] [Category.{v'} A] [HasZeroObject C]
  [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Abelian A]

/-- Let `H` be a homological functor. The cone of a morphism `f` lies in the kernel of `H` if and
only if `H(f⟦i⟧)` is an isomorphism for all `i`. -/
private theorem homologicalKernel_trW_iff_isIso_map (H : C ⥤ A) [H.IsHomological] {X Y : C}
    (f : X ⟶ Y) : H.homologicalKernel.trW f ↔ ∀ i : ℤ, IsIso (H.map (f⟦i⟧')) := by
  let _ : H.ShiftSequence ℤ := Functor.ShiftSequence.tautological H ℤ
  exact H.mem_homologicalKernel_trW_iff f

/-- The functor `Hⁱ` inverts the morphisms whose cone lies in the kernel of `H`. -/
private theorem isInvertedBy_shift_of_homologicalKernel_trW (H : C ⥤ A) [H.IsHomological]
    (i : ℤ) : H.homologicalKernel.trW.IsInvertedBy (shiftFunctor C i ⋙ H) :=
  fun _ _ f hf ↦ ((homologicalKernel_trW_iff_isIso_map H f).1 hf) i

/-- The functor `H` inverts the morphisms whose cone lies in the kernel of `H`. -/
private theorem isInvertedBy_of_homologicalKernel_trW (H : C ⥤ A) [H.IsHomological] :
    H.homologicalKernel.trW.IsInvertedBy H :=
  (MorphismProperty.IsInvertedBy.iff_of_iso _
    (Functor.isoWhiskerRight (shiftFunctorZero C ℤ) H ≪≫ H.leftUnitor)).1
      (isInvertedBy_shift_of_homologicalKernel_trW H 0)

/-- The morphisms whose cone lies in the kernel of `H` form a saturated class. -/
private theorem isSaturated_homologicalKernel_trW (H : C ⥤ A) [H.IsHomological] :
    H.homologicalKernel.trW.IsSaturated :=
  (CategoryTheory.Functor.isSaturated_and_isCompatibleWithTriangulation H
    H.homologicalKernel.trW fun _ _ f ↦ homologicalKernel_trW_iff_isIso_map H f).1

end

namespace CategoryTheory.Functor

variable {C : Type u} {A : Type u'} {D : Type u''} [Category.{v} C] [Category.{v'} A]
  [Category.{v''} D] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [Abelian A]

/-- Let `H` be a homological functor from a triangulated to an abelian category, let `Hⁱ = H(-⟦i⟧)`,
and let `L` be a localization of `C` at the morphisms whose cone lies in the kernel of `H`. The
kernel of `H` is a strictly full, saturated triangulated subcategory. The multiplicative system of
these morphisms is saturated and compatible with the triangulated structure, and it consists of the
`f` such that `Hⁱ(f)` is an isomorphism for all `i`. The functor `H` and all `Hⁱ` factor through
`L`. -/
@[stacks 05RM, sga "4½ Etat_0 2.4.1", sga "4½ Etat_0 3.1.6" "factors through quotient"]
theorem isSaturated_homologicalKernel_and_mem_trW_iff_and_exists_lift
    (H : C ⥤ A) [H.IsHomological] (L : C ⥤ D)
    [L.IsLocalization H.homologicalKernel.trW] :
    (H.homologicalKernel.IsClosedUnderIsomorphisms ∧ H.homologicalKernel.IsTriangulated ∧
        H.homologicalKernel.IsSaturated) ∧
      (H.homologicalKernel.trW.IsSaturated ∧
          H.homologicalKernel.trW.IsCompatibleWithTriangulation ∧
          ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
            H.homologicalKernel.trW f ↔ ∀ i : ℤ, IsIso (H.map (f⟦i⟧'))) ∧
      (∃ H' : D ⥤ A, Nonempty (L ⋙ H' ≅ H)) ∧
      ∀ i : ℤ, ∃ H' : D ⥤ A, Nonempty (L ⋙ H' ≅ shiftFunctor C i ⋙ H) :=
  have := isStableUnderRetracts_homologicalKernel H
  ⟨⟨inferInstance, inferInstance, IsSaturated.of_isStableUnderRetracts _⟩,
    ⟨isSaturated_homologicalKernel_trW H, inferInstance,
      fun _ _ f ↦ homologicalKernel_trW_iff_isIso_map H f⟩,
    exists_lift_of_isInvertedBy (isInvertedBy_of_homologicalKernel_trW H) L,
    fun i ↦ exists_lift_of_isInvertedBy (isInvertedBy_shift_of_homologicalKernel_trW H i) L⟩

end CategoryTheory.Functor

end Quasi

end
