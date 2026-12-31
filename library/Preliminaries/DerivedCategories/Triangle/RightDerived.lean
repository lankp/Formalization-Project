/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Triangle/RightDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Opposite.Basic
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Preliminaries.Categories.EssentiallyConstant.Cofinal
import Preliminaries.Categories.EssentiallyConstant.IndObject
public import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.DerivedCategories.Morphisms
public import Preliminaries.Categories.Localization.Saturated.Defs
import Preliminaries.DerivedCategories.Localization.Pretriangulated
import Preliminaries.DerivedCategories.Localization.IndexCategory
import Preliminaries.DerivedCategories.Localization.Resolutions
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.Triangle.EssentiallyConstant

/-!
# The right derived functor along a distinguished triangle

Let `F : C ⥤ H` be an exact functor of pretriangulated categories and `W` a saturated multiplicative
system of `C` compatible with the triangulation. If the right derived functor `RF` is defined at two
vertices of a distinguished triangle, then it is defined at the third, and the values form a
distinguished triangle.

## Main results

* `DerivedFunctorValues.exists_isRightDerivedValueAt_and_triangle_distinguished`

## References

* [Stacks Project, Tag 05SC](https://stacks.math.columbia.edu/tag/05SC)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped CategoryTheory.Pretriangulated.Opposite

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace DerivedFunctorValues

section Triangulated

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {H : Type u₂} [Category.{v₂} H] [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject H] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] in
/-- The shift of a section is a section of the shift. -/
private lemma shift_comp_eq_id {P Q : H} {f : P ⟶ Q} {g : Q ⟶ P} (h : f ≫ g = 𝟙 P) (n : ℤ) :
    (f⟦n⟧') ≫ (g⟦n⟧') = 𝟙 (P⟦n⟧) := by
  rw [← (shiftFunctor H n).map_comp, h, (shiftFunctor H n).map_id]

/-- A split monomorphism can be cancelled. -/
private lemma eq_of_comp_eq_of_split {D : Type*} [Category D] {P Q V : D} {f : P ⟶ Q} {g : Q ⟶ P}
    (h : f ≫ g = 𝟙 P) {x y : V ⟶ P} (hxy : x ≫ f = y ≫ f) : x = y :=
  have := IsSplitMono.mk' ⟨g, h⟩
  (cancel_mono f).1 hxy

omit [HasZeroObject H] [Preadditive H] [∀ n : ℤ, (shiftFunctor H n).Additive]
  [Pretriangulated H] in
/-- Let `M : I ⥤ H` be a diagram and `φ` a family of morphisms `P ⟶ M i`. If every morphism
`V ⟶ M i` factors through some `φ k` after a transition map, then the same holds for the shifts of
`M`, `P` and `φ`. -/
private lemma exists_factorization_shift {I : Type*} [Category I] (M : I ⥤ H)
    (P : H) (φ : ∀ i, P ⟶ M.obj i) (n : ℤ)
    (hsurj : ∀ (V : H) (i : I) (g : V ⟶ M.obj i),
      ∃ (k : I) (τ : i ⟶ k) (h : V ⟶ P), g ≫ M.map τ = h ≫ φ k)
    (V : H) (i : I) (g : V ⟶ (M.obj i)⟦n⟧) :
    ∃ (k : I) (τ : i ⟶ k) (h : V ⟶ P⟦n⟧),
      g ≫ (M.map τ)⟦n⟧' = h ≫ (φ k)⟦n⟧' := by
  set e := (shiftFunctorCompIsoId H (-n) n (neg_add_cancel n)).app V with he
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : V⟦-n⟧ ⟶ M.obj i, g₀⟦n⟧' = e.hom ≫ g :=
    ⟨(shiftFunctor H n).preimage (e.hom ≫ g), (shiftFunctor H n).map_preimage _⟩
  obtain ⟨k, τ, h₀, hk⟩ := hsurj _ i g₀
  refine ⟨k, τ, e.inv ≫ h₀⟦n⟧', ?_⟩
  have key : h₀⟦n⟧' ≫ (φ k)⟦n⟧' = e.hom ≫ g ≫ (M.map τ)⟦n⟧' := by
    rw [← Functor.map_comp, ← hk, Functor.map_comp, hg₀, Category.assoc]
  rw [Category.assoc, key, Iso.inv_hom_id_assoc]

section FiveLemma

variable {I : Type*} [Category I] {N : I ⥤ Triangle H} (hN : ∀ i, N.obj i ∈ distTriang H)
  {T₀ : Triangle H} (hT₀ : T₀ ∈ distTriang H) {φ : ∀ i, T₀ ⟶ N.obj i}
  (hφ : ∀ {i j : I} (τ : i ⟶ j), φ i ≫ N.map τ = φ j)
  (hsurj₁ : ∀ (V : H) (i : I) (g : V ⟶ (N.obj i).obj₁),
    ∃ (k : I) (τ : i ⟶ k) (h : V ⟶ T₀.obj₁), g ≫ (N.map τ).hom₁ = h ≫ (φ k).hom₁)
  (hsurj₂ : ∀ (V : H) (i : I) (g : V ⟶ (N.obj i).obj₂),
    ∃ (k : I) (τ : i ⟶ k) (h : V ⟶ T₀.obj₂), g ≫ (N.map τ).hom₂ = h ≫ (φ k).hom₂)
  (hsplit₁ : ∀ i, ∃ e : (N.obj i).obj₁ ⟶ T₀.obj₁, (φ i).hom₁ ≫ e = 𝟙 _)
  (hsplit₂ : ∀ i, ∃ e : (N.obj i).obj₂ ⟶ T₀.obj₂, (φ i).hom₂ ≫ e = 𝟙 _)

include hN hT₀ hsurj₁ hsplit₂ in
/-- After a transition map, a morphism to the third vertex agrees with one through `φ k` after
composition with the third morphism of the triangle. -/
private lemma exists_sub_comp_mor₃_eq_zero {V : H} {i : I} (g : V ⟶ (N.obj i).obj₃) :
    ∃ (k : I) (τ : i ⟶ k) (h : V ⟶ T₀.obj₃),
      (g ≫ (N.map τ).hom₃ - h ≫ (φ k).hom₃) ≫ (N.obj k).mor₃ = 0 := by
  obtain ⟨k, τ, h₁, hk⟩ := exists_factorization_shift (N ⋙ Triangle.π₁) T₀.obj₁
    (fun i ↦ (φ i).hom₁) 1 hsurj₁ V i (g ≫ (N.obj i).mor₃)
  have hk' : g ≫ (N.map τ).hom₃ ≫ (N.obj k).mor₃ = h₁ ≫ ((φ k).hom₁)⟦(1 : ℤ)⟧' := by
    rw [← (N.map τ).comm₃, ← Category.assoc]
    exact hk
  obtain ⟨e₂, he₂⟩ := hsplit₂ k
  have hzero : h₁ ≫ (T₀.mor₁)⟦(1 : ℤ)⟧' = 0 := by
    refine eq_of_comp_eq_of_split (shift_comp_eq_id he₂ 1) ?_
    rw [zero_comp, Category.assoc, ← Functor.map_comp, (φ k).comm₁, Functor.map_comp,
      ← Category.assoc, ← hk', Category.assoc, Category.assoc,
      comp_distTriang_mor_zero₃₁ _ (hN k), comp_zero, comp_zero]
  obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₁ _ hT₀ h₁ hzero
  refine ⟨k, τ, h, ?_⟩
  rw [Preadditive.sub_comp, Category.assoc, Category.assoc, ← (φ k).comm₃, hk', hh,
    Category.assoc, sub_self]

include hN hT₀ hφ hsurj₁ hsurj₂ hsplit₂ in
/-- Let `N` be a diagram of distinguished triangles, `T₀` a distinguished triangle and
`φ i : T₀ ⟶ N i` a compatible family. Suppose that every morphism to the first or second vertex of
`N i` factors through some `φ k` after a transition map, and that `(φ i).hom₂` is a split
monomorphism. Then every morphism to the third vertex factors in the same way. -/
private lemma exists_factorization_hom₃ (V : H) (i : I) (g : V ⟶ (N.obj i).obj₃) :
    ∃ (k : I) (τ : i ⟶ k) (h : V ⟶ T₀.obj₃), g ≫ (N.map τ).hom₃ = h ≫ (φ k).hom₃ := by
  obtain ⟨k, τ, h, hδ⟩ := exists_sub_comp_mor₃_eq_zero hN hT₀ hsurj₁ hsplit₂ g
  obtain ⟨ee, hee⟩ := Triangle.coyoneda_exact₃ _ (hN k) _ hδ
  obtain ⟨l, τ', h₂, hl⟩ := hsurj₂ V k ee
  refine ⟨l, τ ≫ τ', h + h₂ ≫ T₀.mor₂, ?_⟩
  have hφ₃ : (φ k).hom₃ ≫ (N.map τ').hom₃ = (φ l).hom₃ := congr(($(hφ τ')).hom₃)
  have hδ' : (g ≫ (N.map τ).hom₃ - h ≫ (φ k).hom₃) ≫ (N.map τ').hom₃ =
      (h₂ ≫ T₀.mor₂) ≫ (φ l).hom₃ := by
    rw [hee, Category.assoc, (N.map τ').comm₂, ← Category.assoc, hl, Category.assoc,
      Category.assoc, (φ l).comm₂]
  rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hφ₃, sub_eq_iff_eq_add] at hδ'
  rw [Preadditive.add_comp, add_comm, ← hδ']
  exact congr(g ≫ ($(N.map_comp τ τ')).hom₃)

include hN hT₀ hφ hsurj₁ hsplit₁ hsplit₂ in
/-- Let `N`, `T₀` and `φ` be as in `exists_factorization_hom₃`. Suppose that every morphism to the
first vertex of `N i` factors through some `φ k` after a transition map, and that `(φ i).hom₁` and
`(φ i).hom₂` are split monomorphisms. Then `(φ i).hom₃` is a monomorphism. -/
private lemma eq_of_comp_hom₃ {V : H} {i : I} (h h' : V ⟶ T₀.obj₃)
    (hh : h ≫ (φ i).hom₃ = h' ≫ (φ i).hom₃) : h = h' := by
  have hδ0 : (h - h') ≫ (φ i).hom₃ = 0 := by rw [Preadditive.sub_comp, hh, sub_self]
  have h1 : (h - h') ≫ T₀.mor₃ = 0 := by
    obtain ⟨e₁, he₁⟩ := hsplit₁ i
    refine eq_of_comp_eq_of_split (shift_comp_eq_id he₁ 1) ?_
    rw [Category.assoc, (φ i).comm₃, ← Category.assoc, hδ0, zero_comp, zero_comp]
  obtain ⟨e, he⟩ := Triangle.coyoneda_exact₃ _ hT₀ _ h1
  have h3 : (e ≫ (φ i).hom₂) ≫ (N.obj i).mor₂ = 0 := by
    rw [Category.assoc, ← (φ i).comm₂, ← Category.assoc, ← he, hδ0]
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (hN i) _ h3
  obtain ⟨k, τ, z, hz⟩ := hsurj₁ V i y
  obtain ⟨e₂, he₂⟩ := hsplit₂ k
  have hφ₂ : (φ i).hom₂ ≫ (N.map τ).hom₂ = (φ k).hom₂ := congr(($(hφ τ)).hom₂)
  have h5 : e = z ≫ T₀.mor₁ := by
    refine eq_of_comp_eq_of_split he₂ ?_
    rw [← hφ₂, ← Category.assoc, hy, Category.assoc, (N.map τ).comm₁, ← Category.assoc, hz,
      Category.assoc, Category.assoc, hφ₂, (φ k).comm₁]
  rw [← sub_eq_zero, he, h5, Category.assoc, comp_distTriang_mor_zero₁₂ _ hT₀, comp_zero]

open EssentiallyConstantInd in
/-- Let `N` be a diagram of distinguished triangles over a filtered category with an initial object
`i₀`, and let `φ₀ : T₀ ⟶ N i₀` be a morphism from a distinguished triangle. If the diagrams of the
first and second vertices are essentially constant with values `T₀.obj₁` and `T₀.obj₂` and
retractions `φ₀.hom₁` and `φ₀.hom₂`, then the diagram of the third vertices is essentially constant
with value `T₀.obj₃` and retraction `φ₀.hom₃`. -/
private lemma exists_isEssentiallyConstantWith_π₃ [IsFiltered I]
    (hN : ∀ i, N.obj i ∈ distTriang H) (hT₀ : T₀ ∈ distTriang H) {i₀ : I} (hi₀ : IsInitial i₀)
    (φ₀ : T₀ ⟶ N.obj i₀) {ι₁ : N ⋙ Triangle.π₁ ⟶ (Functor.const I).obj T₀.obj₁}
    (h₁ : IsEssentiallyConstantWith (N ⋙ Triangle.π₁) (Cocone.mk _ ι₁) i₀ φ₀.hom₁)
    {ι₂ : N ⋙ Triangle.π₂ ⟶ (Functor.const I).obj T₀.obj₂}
    (h₂ : IsEssentiallyConstantWith (N ⋙ Triangle.π₂) (Cocone.mk _ ι₂) i₀ φ₀.hom₂) :
    ∃ ι₃ : N ⋙ Triangle.π₃ ⟶ (Functor.const I).obj T₀.obj₃,
      IsEssentiallyConstantWith (N ⋙ Triangle.π₃) (Cocone.mk _ ι₃) i₀ φ₀.hom₃ := by
  let φ (i : I) : T₀ ⟶ N.obj i := φ₀ ≫ N.map (hi₀.to i)
  have hφ₀ {i : I} (σ : i₀ ⟶ i) : φ₀ ≫ N.map σ = φ i := by rw [hi₀.hom_ext σ (hi₀.to i)]
  have hφ {i j : I} (τ : i ⟶ j) : φ i ≫ N.map τ = φ j := by
    rw [Category.assoc, ← N.map_comp, hφ₀]
  have hsurj₁ (V : H) (i : I) (g : V ⟶ (N.obj i).obj₁) :=
    exists_factorization_of_pinned h₁ (fun k ↦ (φ k).hom₁) (fun σ ↦ congr(($(hφ₀ σ)).hom₁)) i g
  have hsurj₂ (V : H) (i : I) (g : V ⟶ (N.obj i).obj₂) :=
    exists_factorization_of_pinned h₂ (fun k ↦ (φ k).hom₂) (fun σ ↦ congr(($(hφ₀ σ)).hom₂)) i g
  have hsplit₁ (i : I) : ∃ e : (N.obj i).obj₁ ⟶ T₀.obj₁, (φ i).hom₁ ≫ e = 𝟙 _ :=
    ⟨ι₁.app i, comp_map_comp_ι_app h₁ (hi₀.to i)⟩
  have hsplit₂ (i : I) : ∃ e : (N.obj i).obj₂ ⟶ T₀.obj₂, (φ i).hom₂ ≫ e = 𝟙 _ :=
    ⟨ι₂.app i, comp_map_comp_ι_app h₂ (hi₀.to i)⟩
  refine exists_isEssentiallyConstantWith_of_hom_factorization (N ⋙ Triangle.π₃) (i₀ := i₀) φ₀.hom₃
    (fun V i g ↦ ?_) fun V h h' k σ σ' hh ↦
      eq_of_comp_hom₃ hN hT₀ hφ hsurj₁ hsplit₁ hsplit₂ (i := k) h h' ?_
  · obtain ⟨k, τ, h, hk⟩ := exists_factorization_hom₃ hN hT₀ hφ hsurj₁ hsurj₂ hsplit₂ V i g
    exact ⟨k, hi₀.to k, τ, h, hk⟩
  · rw [hi₀.hom_ext σ (hi₀.to k), hi₀.hom_ext σ' (hi₀.to k)] at hh
    exact hh

end FiveLemma

/-- The morphisms of triangles out of `T'` whose target is distinguished and whose three components
lie in `W`. -/
private def triangleIndex (W : MorphismProperty C) (T' : Triangle C) :
    ObjectProperty (Under T') :=
  fun A ↦ A.right ∈ distTriang C ∧ W A.hom.hom₁ ∧ W A.hom.hom₂ ∧ W A.hom.hom₃

/-- The functor `(s, s', s'') ↦ s` from the category of the morphisms `(s, s', s'')` in
`triangleIndex W T'` to `T'.obj₁/W`. -/
private noncomputable def triangleIndexπ₁ (W : MorphismProperty C) (T' : Triangle C) :
    (triangleIndex W T').FullSubcategory ⥤ W.Under ⊤ T'.obj₁ :=
  MorphismProperty.Comma.lift ((triangleIndex W T').ι ⋙ Under.post Triangle.π₁)
    (fun A ↦ A.2.2.1) (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- The functor `(s, s', s'') ↦ s'` from the category of the morphisms `(s, s', s'')` in
`triangleIndex W T'` to `T'.obj₂/W`. -/
private noncomputable def triangleIndexπ₂ (W : MorphismProperty C) (T' : Triangle C) :
    (triangleIndex W T').FullSubcategory ⥤ W.Under ⊤ T'.obj₂ :=
  MorphismProperty.Comma.lift ((triangleIndex W T').ι ⋙ Under.post Triangle.π₂)
    (fun A ↦ A.2.2.2.1) (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- The functor `(s, s', s'') ↦ s''` from the category of the morphisms `(s, s', s'')` in
`triangleIndex W T'` to `T'.obj₃/W`. -/
private noncomputable def triangleIndexπ₃ (W : MorphismProperty C) (T' : Triangle C) :
    (triangleIndex W T').FullSubcategory ⥤ W.Under ⊤ T'.obj₃ :=
  MorphismProperty.Comma.lift ((triangleIndex W T').ι ⋙ Under.post Triangle.π₃)
    (fun A ↦ A.2.2.2.2) (fun _ ↦ trivial) (fun _ ↦ trivial)

/-- The diagram of the images under `F` of the targets of the morphisms in `triangleIndex W T'`. -/
private noncomputable def triangleIndexDiagram (F : C ⥤ H) [F.CommShift ℤ]
    (W : MorphismProperty C) (T' : Triangle C) :
    (triangleIndex W T').FullSubcategory ⥤ Triangle H :=
  (triangleIndex W T').ι ⋙ Under.forget T' ⋙ F.mapTriangle

/-- The identity morphism of `T'`. -/
private def triangleIndexBase (W : MorphismProperty C) [W.ContainsIdentities] {T' : Triangle C}
    (hT' : T' ∈ distTriang C) : (triangleIndex W T').FullSubcategory :=
  ⟨Under.mk (𝟙 T'), hT', W.id_mem _, W.id_mem _, W.id_mem _⟩

/-- The identity morphism of `T'` is an initial object. -/
private def isInitialTriangleIndexBase (W : MorphismProperty C) [W.ContainsIdentities]
    {T' : Triangle C} (hT' : T' ∈ distTriang C) : IsInitial (triangleIndexBase W hT') :=
  IsInitial.ofUniqueHom (fun k ↦ ObjectProperty.homMk (Under.homMk k.1.hom (Category.id_comp _)))
    fun _ m ↦ ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
      ((Category.id_comp _).symm.trans (Under.w m.hom)))

/-- Let `T'` and `(A, B, Z₀, u, b, a)` be distinguished triangles of `C` and `H` and let
`φ₀ : (A, B, Z₀, u, b, a) ⟶ F(T')` be a morphism. If `A` and `B` are values of `RF` at `T'.obj₁` and
`T'.obj₂` with retractions `φ₀.hom₁` and `φ₀.hom₂` at the identities, then `Z₀` is a value of `RF`
at `T'.obj₃` with retraction `φ₀.hom₃` at the identity. -/
private theorem exists_isEssentiallyConstantWith_obj₃ (F : C ⥤ H) [F.CommShift ℤ]
    [F.IsTriangulated] (W : MorphismProperty C) (hW : W.IsSaturated) [W.ContainsIdentities]
    [W.IsCompatibleWithTriangulation] {T' : Triangle C} (hT' : T' ∈ distTriang C)
    {A B Z₀ : H} {u : A ⟶ B} {b : B ⟶ Z₀} {a : Z₀ ⟶ A⟦(1 : ℤ)⟧}
    (hZ : Triangle.mk u b a ∈ distTriang H)
    (φ₀ : Triangle.mk u b a ⟶ F.mapTriangle.obj T')
    {ιx : indDiagram F W T'.obj₁ ⟶ (Functor.const _).obj A}
    (hx : EssentiallyConstantInd.IsEssentiallyConstantWith (indDiagram F W T'.obj₁)
      (Cocone.mk A ιx) (idIndex W T'.obj₁) φ₀.hom₁)
    {ιy : indDiagram F W T'.obj₂ ⟶ (Functor.const _).obj B}
    (hy : EssentiallyConstantInd.IsEssentiallyConstantWith (indDiagram F W T'.obj₂)
      (Cocone.mk B ιy) (idIndex W T'.obj₂) φ₀.hom₂) :
    ∃ ι₃ : indDiagram F W T'.obj₃ ⟶ (Functor.const _).obj Z₀,
      EssentiallyConstantInd.IsEssentiallyConstantWith (indDiagram F W T'.obj₃)
        (Cocone.mk Z₀ ι₃) (idIndex W T'.obj₃) φ₀.hom₃ := by
  have := hW.isMultiplicative
  have := hW.hasLeftCalculusOfFractions
  obtain ⟨hfilt, hf₁, hf₂, hf₃⟩ := hW.isFiltered_and_final_component hT' (triangleIndex W T')
    (fun _ ↦ Iff.rfl)
  have hfin₁ : (triangleIndexπ₁ W T').Final := hf₁
  have hfin₂ : (triangleIndexπ₂ W T').Final := hf₂
  have hfin₃ : (triangleIndexπ₃ W T').Final := hf₃
  have := W.isFiltered_under_of_hasLeftCalculusOfFractions T'.obj₁
  have := W.isFiltered_under_of_hasLeftCalculusOfFractions T'.obj₂
  have hxI := isEssentiallyConstantWith_comp_final hx (triangleIndexπ₁ W T')
    (j₀ := triangleIndexBase W hT') (𝟙 _) (r' := φ₀.hom₁)
    ((congrArg (φ₀.hom₁ ≫ ·) ((indDiagram F W T'.obj₁).map_id _)).trans (Category.comp_id _))
  have hyI := isEssentiallyConstantWith_comp_final hy (triangleIndexπ₂ W T')
    (j₀ := triangleIndexBase W hT') (𝟙 _) (r' := φ₀.hom₂)
    ((congrArg (φ₀.hom₂ ≫ ·) ((indDiagram F W T'.obj₂).map_id _)).trans (Category.comp_id _))
  obtain ⟨ι, hι⟩ := exists_isEssentiallyConstantWith_π₃ (N := triangleIndexDiagram F W T')
    (fun i ↦ F.map_distinguished _ i.2.1) hZ (isInitialTriangleIndexBase W hT') φ₀ hxI hyI
  exact ⟨_, isEssentiallyConstantWith_of_comp_final (indDiagram F W T'.obj₃)
    (triangleIndexπ₃ W T') hι⟩

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject H] [Preadditive H]
  [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H] in
/-- Let `c` and `d` be values of `RF` at `X` and `Z`, let `h ≫ s⟦1⟧ = r ≫ h'` be a square for
`h : Z ⟶ X⟦1⟧`, and let `α` and `γ` be sections of the coprojections at `s` and `r`. A morphism
`a : d.pt ⟶ c.pt⟦1⟧` with `a ≫ α⟦1⟧ = γ ≫ F(h')`, up to the commutation of `F` with the shift, is
the morphism induced by `h`. -/
private lemma ι_app_comp_eq_of_section_shift (F : C ⥤ H) [F.CommShift ℤ] (W : MorphismProperty C)
    [W.HasLeftCalculusOfFractions] [W.RespectsIso] [W.IsCompatibleWithShift ℤ] {X Z : C}
    (h : Z ⟶ X⟦(1 : ℤ)⟧) {c : Cocone (indDiagram F W X)} (hc : F.IsRightDerivedValueAt W X c)
    {d : Cocone (indDiagram F W Z)} (hd : F.IsRightDerivedValueAt W Z d) {s : W.Under ⊤ X}
    {r : W.Under ⊤ Z} {h' : r.right ⟶ s.right⟦(1 : ℤ)⟧}
    (hsq : h ≫ s.hom⟦(1 : ℤ)⟧' = r.hom ≫ h') {α : c.pt ⟶ F.obj s.right}
    {γ : d.pt ⟶ F.obj r.right} (hα : α ≫ c.ι.app s = 𝟙 c.pt) (hγ : γ ≫ d.ι.app r = 𝟙 d.pt)
    {a : d.pt ⟶ c.pt⟦(1 : ℤ)⟧}
    (ha : a ≫ α⟦(1 : ℤ)⟧' = γ ≫ F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app s.right)
    (r' : W.Under ⊤ Z) (s' : W.Under ⊤ X) (k : r'.right ⟶ s'.right⟦(1 : ℤ)⟧)
    (hk : h ≫ s'.hom⟦(1 : ℤ)⟧' = r'.hom ≫ k) :
    d.ι.app r' ≫ a = F.map k ≫ (F.commShiftIso (1 : ℤ)).hom.app s'.right ≫
      (c.ι.app s')⟦(1 : ℤ)⟧' := by
  obtain ⟨c₁, hc₁⟩ := (exists_isRightDerivedValueAt_shift_iff F W X 1).mp ⟨c, hc⟩
  obtain ⟨e, he⟩ := exists_iso_shift_of_isRightDerivedValueAt F W X 1 hc hc₁
  obtain ⟨w, hw⟩ := exists_map_of_isRightDerivedValueAt F W h hd c₁
  have key (r : W.Under ⊤ Z) (s : W.Under ⊤ X) (k : r.right ⟶ s.right⟦(1 : ℤ)⟧)
      (hk : h ≫ s.hom⟦(1 : ℤ)⟧' = r.hom ≫ k) :
      d.ι.app r ≫ w ≫ e.inv = F.map k ≫ (F.commShiftIso (1 : ℤ)).hom.app s.right ≫
        (c.ι.app s)⟦(1 : ℤ)⟧' :=
    comp_comp_inv_eq (hw r ((underShift W X 1).obj s) k hk) (he s) e.hom_inv_id
  exact congr(d.ι.app r' ≫ $(eq_of_split_comp_eq hγ
    ((key r s h' hsq).trans (Category.assoc _ _ _).symm) ha (shift_comp_eq_id hα 1))).trans
      (key r' s' k hk)

/-- Let `T` be a distinguished triangle of `C`, let `c` and `d` be values of `RF` at its first two
vertices with induced morphism `u : c.pt ⟶ d.pt`, and let `(c.pt, d.pt, Z₀, u, b, a)` be a
distinguished triangle of `H`. Then `Z₀` is a value of `RF` at the third vertex, and `b` and `a` are
the induced morphisms. -/
private theorem isRightDerivedValueAt_obj₃_of_dist (F : C ⥤ H) [F.CommShift ℤ]
    [F.IsTriangulated] (W : MorphismProperty C) (hW : W.IsSaturated)
    [W.IsCompatibleWithTriangulation] (T : Triangle C) (hT : T ∈ distTriang C)
    {c : Cocone (indDiagram F W T.obj₁)} (hc : F.IsRightDerivedValueAt W T.obj₁ c)
    {d : Cocone (indDiagram F W T.obj₂)} (hd : F.IsRightDerivedValueAt W T.obj₂ d)
    (u : c.pt ⟶ d.pt)
    (hu : ∀ (s : W.Under ⊤ T.obj₁) (t : W.Under ⊤ T.obj₂) (f' : s.right ⟶ t.right),
      T.mor₁ ≫ t.hom = s.hom ≫ f' → c.ι.app s ≫ u = F.map f' ≫ d.ι.app t)
    {Z₀ : H} (b : d.pt ⟶ Z₀) (a : Z₀ ⟶ c.pt⟦(1 : ℤ)⟧)
    (hZ : Triangle.mk u b a ∈ distTriang H) :
    ∃ ι₃ : indDiagram F W T.obj₃ ⟶ (Functor.const (W.Under ⊤ T.obj₃)).obj Z₀,
      F.IsRightDerivedValueAt W T.obj₃ (Cocone.mk Z₀ ι₃) ∧
      (∀ (t : W.Under ⊤ T.obj₂) (r : W.Under ⊤ T.obj₃) (g' : t.right ⟶ r.right),
        T.mor₂ ≫ r.hom = t.hom ≫ g' → d.ι.app t ≫ b = F.map g' ≫ ι₃.app r) ∧
      ∀ (r : W.Under ⊤ T.obj₃) (s : W.Under ⊤ T.obj₁) (h' : r.right ⟶ s.right⟦(1 : ℤ)⟧),
        T.mor₃ ≫ s.hom⟦(1 : ℤ)⟧' = r.hom ≫ h' →
          ι₃.app r ≫ a = F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app s.right ≫
            (c.ι.app s)⟦(1 : ℤ)⟧' := by
  have := hW.hasLeftCalculusOfFractions
  have := hW.isMultiplicative
  have := hW.respectsIso
  obtain ⟨sx, sy, α, β, f', hα, hβ, hsq, hcomm⟩ :=
    exists_compatible_retraction_square F W T.mor₁ hc hd u hu
  obtain ⟨Z', g₃, h₃, hT'⟩ := distinguished_cocone_triangle f'
  obtain ⟨sz, hsz, hsz₂, hsz₃⟩ := MorphismProperty.compatible_with_triangulation (W := W)
    T (Triangle.mk f' g₃ h₃) hT hT' sx.hom sy.hom sx.prop sy.prop hsq
  obtain ⟨γ, hγ₂, hγ₃⟩ := complete_distinguished_triangle_morphism (Triangle.mk u b a)
    (F.mapTriangle.obj (Triangle.mk f' g₃ h₃)) hZ (F.map_distinguished _ hT') α β hcomm.symm
  obtain ⟨ιx, hx⟩ := exists_isEssentiallyConstantWith_at_index F W hc sx α hα
  obtain ⟨ιy, hy⟩ := exists_isEssentiallyConstantWith_at_index F W hd sy β hβ
  obtain ⟨ι', hι'⟩ := exists_isEssentiallyConstantWith_obj₃ F W hW hT' hZ
    ({ hom₁ := α, hom₂ := β, hom₃ := γ, comm₁ := hcomm.symm, comm₂ := hγ₂, comm₃ := hγ₃ } :
      Triangle.mk u b a ⟶ F.mapTriangle.obj (Triangle.mk f' g₃ h₃)) hx hy
  obtain ⟨ι₃, hι₃, hι₃sq⟩ := exists_isRightDerivedValueAt_of_mem F W hsz
    (isRightDerivedValueAt_of_isEssentiallyConstantWith F W hι')
  have hγι : γ ≫ ι₃.app (MorphismProperty.Under.mk ⊤ sz hsz) = 𝟙 Z₀ :=
    congr(γ ≫ $((hι₃sq (MorphismProperty.Under.mk ⊤ sz hsz) (idIndex W Z') (𝟙 Z') rfl).trans
      (congr($(F.map_id Z') ≫ ι'.app (idIndex W Z')).trans (Category.id_comp _)))).trans
        hι'.retraction
  exact ⟨ι₃, hι₃, ι_app_comp_eq_of_section F W T.mor₂ hd (d := Cocone.mk Z₀ ι₃)
      (t := MorphismProperty.Under.mk ⊤ sz hsz) (f' := g₃) hsz₂ hβ (β := γ) hγι hγ₂,
    ι_app_comp_eq_of_section_shift F W T.mor₃ hc (d := Cocone.mk Z₀ ι₃) hι₃
      (r := MorphismProperty.Under.mk ⊤ sz hsz) (h' := h₃) hsz₃ hα (γ := γ) hγι hγ₃⟩

/-- If `RF` is defined at the first two vertices of a distinguished triangle, then it is defined at
the third. -/
private theorem exists_isRightDerivedValueAt_obj₃ (F : C ⥤ H) [F.CommShift ℤ] [F.IsTriangulated]
    (W : MorphismProperty C) (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation]
    (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : ∃ c, F.IsRightDerivedValueAt W T.obj₁ c)
    (h₂ : ∃ c, F.IsRightDerivedValueAt W T.obj₂ c) :
    ∃ c, F.IsRightDerivedValueAt W T.obj₃ c := by
  have := hW.hasLeftCalculusOfFractions
  obtain ⟨c, hc⟩ := h₁
  obtain ⟨d, hd⟩ := h₂
  obtain ⟨u, hu⟩ := exists_map_of_isRightDerivedValueAt F W T.mor₁ hc d
  obtain ⟨Z₀, b, a, hZ⟩ := distinguished_cocone_triangle u
  obtain ⟨ι₃, hι₃, -, -⟩ := isRightDerivedValueAt_obj₃_of_dist F W hW T hT hc hd u hu b a hZ
  exact ⟨_, hι₃⟩

/-- If `RF` is defined at two vertices of a distinguished triangle `T`, then it is defined at the
third. Values at the three vertices form a distinguished triangle, whose morphisms are those induced
by the morphisms of `T`. -/
theorem exists_isRightDerivedValueAt_and_triangle_distinguished (F : C ⥤ H)
    [F.CommShift ℤ] [F.IsTriangulated]
    (W : MorphismProperty C) (hW : W.IsSaturated) [W.IsCompatibleWithTriangulation]
    (T : Triangle C) (hT : T ∈ distTriang C) :
    ((∃ c, F.IsRightDerivedValueAt W T.obj₁ c) → (∃ c, F.IsRightDerivedValueAt W T.obj₂ c) →
        ∃ c, F.IsRightDerivedValueAt W T.obj₃ c) ∧
      ((∃ c, F.IsRightDerivedValueAt W T.obj₂ c) → (∃ c, F.IsRightDerivedValueAt W T.obj₃ c) →
        ∃ c, F.IsRightDerivedValueAt W T.obj₁ c) ∧
      ((∃ c, F.IsRightDerivedValueAt W T.obj₃ c) → (∃ c, F.IsRightDerivedValueAt W T.obj₁ c) →
        ∃ c, F.IsRightDerivedValueAt W T.obj₂ c) ∧
      ∀ (cX : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₁ ⋙ Under.forget T.obj₁ ⋙ F))
        (_ : F.IsRightDerivedValueAt W T.obj₁ cX)
        (cY : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₂ ⋙ Under.forget T.obj₂ ⋙ F))
        (_ : F.IsRightDerivedValueAt W T.obj₂ cY)
        (cZ : Cocone (MorphismProperty.Under.forget W ⊤ T.obj₃ ⋙ Under.forget T.obj₃ ⋙ F))
        (_ : F.IsRightDerivedValueAt W T.obj₃ cZ),
        ∃ (u : cX.pt ⟶ cY.pt) (v : cY.pt ⟶ cZ.pt) (w : cZ.pt ⟶ cX.pt⟦(1 : ℤ)⟧),
          Triangle.mk u v w ∈ distTriang H ∧
          (∀ (s : W.Under ⊤ T.obj₁) (t : W.Under ⊤ T.obj₂) (f' : s.right ⟶ t.right),
            T.mor₁ ≫ t.hom = s.hom ≫ f' → cX.ι.app s ≫ u = F.map f' ≫ cY.ι.app t) ∧
          (∀ (t : W.Under ⊤ T.obj₂) (r : W.Under ⊤ T.obj₃) (g' : t.right ⟶ r.right),
            T.mor₂ ≫ r.hom = t.hom ≫ g' → cY.ι.app t ≫ v = F.map g' ≫ cZ.ι.app r) ∧
          ∀ (r : W.Under ⊤ T.obj₃) (s : W.Under ⊤ T.obj₁) (h' : r.right ⟶ s.right⟦(1 : ℤ)⟧),
            T.mor₃ ≫ s.hom⟦(1 : ℤ)⟧' = r.hom ≫ h' →
              cZ.ι.app r ≫ w =
                F.map h' ≫ (F.commShiftIso (1 : ℤ)).hom.app s.right ≫ (cX.ι.app s)⟦(1 : ℤ)⟧' := by
  have := hW.hasLeftCalculusOfFractions
  have := hW.isMultiplicative
  have := hW.respectsIso
  refine ⟨fun h₁ h₂ ↦ exists_isRightDerivedValueAt_obj₃ F W hW T hT h₁ h₂, fun h₂ h₃ ↦ ?_,
    fun h₃ h₁ ↦ ?_, ?_⟩
  · exact (exists_isRightDerivedValueAt_shift_iff F W T.obj₁ 1).mpr
      (exists_isRightDerivedValueAt_obj₃ F W hW T.rotate (rot_of_distTriang T hT) h₂ h₃)
  · exact (exists_isRightDerivedValueAt_shift_iff F W T.obj₂ 1).mpr
      (exists_isRightDerivedValueAt_obj₃ F W hW T.rotate.rotate
        (rot_of_distTriang _ (rot_of_distTriang T hT)) h₃
        ((exists_isRightDerivedValueAt_shift_iff F W T.obj₁ 1).mp h₁))
  · intro cX hcX cY hcY cZ hcZ
    obtain ⟨u, hu⟩ := exists_map_of_isRightDerivedValueAt F W T.mor₁ hcX cY
    obtain ⟨Z₀, b, a, hZ⟩ := distinguished_cocone_triangle u
    obtain ⟨ι₃, hι₃, hb, ha⟩ :=
      isRightDerivedValueAt_obj₃_of_dist F W hW T hT hcX hcY u hu b a hZ
    obtain ⟨e, he⟩ := exists_iso_of_isRightDerivedValueAt F W hι₃ hcZ
    have he' : ∀ r, ι₃.app r ≫ e.hom = cZ.ι.app r := he
    refine ⟨u, b ≫ e.hom, e.inv ≫ a, ?_, hu, ?_, ?_⟩
    · exact isomorphic_distinguished _ hZ _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp))
    · intro t r g' hsq
      rw [← he' r]
      rw [← Category.assoc]
      exact (congrArg (fun φ ↦ φ ≫ e.hom) (hb t r g' hsq)).trans (Category.assoc _ _ _)
    · intro r s h' hsq
      rw [← he r]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact ha r s h' hsq

end Triangulated

end DerivedFunctorValues

end
