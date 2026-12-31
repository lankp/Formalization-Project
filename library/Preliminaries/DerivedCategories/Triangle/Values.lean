/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Triangle/Values.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Opposite.Basic
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Preliminaries.Categories.EssentiallyConstant.Cofinal
import Preliminaries.Categories.EssentiallyConstant.IndObject
public import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.DerivedCategories.Morphisms
public import Preliminaries.Categories.Localization.Saturated.Defs
import Preliminaries.DerivedCategories.Localization.Pretriangulated
import Preliminaries.DerivedCategories.Localization.IndexCategory
import Preliminaries.DerivedCategories.Localization.Resolutions
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Values of a right derived functor

Let `F : C ⥤ H` be a functor and `W` a class of morphisms of `C`. The right derived functor `RF` is
defined at `X` if the ind-object `(s : X ⟶ X') ↦ F(X')` over the morphisms `s` of `W` is essentially
constant. This file constructs the morphism `RF(f)` between two values.

## Main results

* `DerivedFunctorValues.exists_map_of_isRightDerivedValueAt`: a morphism `f : X ⟶ Y` induces a
  morphism from a value of `RF` at `X` to a value at `Y`.
* `DerivedFunctorValues.exists_compatible_retraction_square`: sections of the coprojections that are
  compatible with the induced morphism.

## References

* [Stacks Project, Tag 05S9](https://stacks.math.columbia.edu/tag/05S9)
* [Stacks Project, Tag 05SA](https://stacks.math.columbia.edu/tag/05SA)
-/

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped CategoryTheory.Pretriangulated.Opposite

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace DerivedFunctorValues

section Values

variable {C : Type u₁} [Category.{v₁} C] {H : Type u₂} [Category.{v₂} H]
  (F : C ⥤ H) (W : MorphismProperty C)

/-- The ind-object `(s : X ⟶ X') ↦ F(X')` over the morphisms `s` of `W`. It is an abbreviation so
that it agrees with the diagram in `CategoryTheory.Functor.IsRightDerivedValueAt`. -/
public abbrev indDiagram (X : C) : W.Under ⊤ X ⥤ H :=
  MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F

/-- The index `𝟙 X` of the category `X/W`. It is an abbreviation so that its underlying morphism is
visible. -/
abbrev idIndex (W : MorphismProperty C) [W.ContainsIdentities] (X : C) : W.Under ⊤ X :=
  MorphismProperty.Under.mk ⊤ (𝟙 X) (W.id_mem X)

/-- A cocone at which the ind-object is essentially constant is a colimit cocone. -/
lemma nonempty_isColimit_of_isRightDerivedValueAt {X : C}
    {c : Cocone (indDiagram F W X)} (hc : F.IsRightDerivedValueAt W X c) :
    Nonempty (IsColimit c) := by
  obtain ⟨s₀, r, hr, hcof⟩ := hc
  refine ⟨EssentiallyConstantInd.IsEssentiallyConstantWith.isColimit
    (M := indDiagram F W X) (t := c) (i := s₀) (r := r) ⟨hr, fun j ↦ ?_⟩⟩
  obtain ⟨t, u, v, huv⟩ := hcof j
  exact ⟨t, v, u, huv⟩

/-- Two values of `RF` at the same object are isomorphic compatibly with the coprojections. -/
lemma exists_iso_of_isRightDerivedValueAt {X : C} {c d : Cocone (indDiagram F W X)}
    (hc : F.IsRightDerivedValueAt W X c) (hd : F.IsRightDerivedValueAt W X d) :
    ∃ e : c.pt ≅ d.pt, ∀ s, c.ι.app s ≫ e.hom = d.ι.app s := by
  obtain ⟨hc'⟩ := nonempty_isColimit_of_isRightDerivedValueAt F W hc
  obtain ⟨hd'⟩ := nonempty_isColimit_of_isRightDerivedValueAt F W hd
  exact ⟨hc'.coconePointUniqueUpToIso hd', fun s ↦ hc'.comp_coconePointUniqueUpToIso_hom hd' s⟩

variable [W.HasLeftCalculusOfFractions]

/-- For a morphism `f : X ⟶ Y` and an index `s` of `X/W` there are an index `t` of `Y/W` and a
morphism `f'` with `f ≫ t = s ≫ f'`. -/
lemma exists_leftSquare_under {X Y : C} (f : X ⟶ Y) (s : W.Under ⊤ X) :
    ∃ (t : W.Under ⊤ Y) (f' : s.right ⟶ t.right), f ≫ t.hom = s.hom ≫ f' := by
  obtain ⟨Y', t, ht, f', hf'⟩ := exists_leftSquare f s.hom s.prop
  exact ⟨MorphismProperty.Under.mk ⊤ t ht, f', hf'⟩

/-- For an index `s` of `X/W`, the composite `F(X') ⟶ F(Y') ⟶ d.pt` attached to a square
`f ≫ t = s ≫ f'` does not depend on the square. -/
public lemma map_comp_ι_app_eq {X Y : C} (f : X ⟶ Y) {d : Cocone (indDiagram F W Y)}
    (s : W.Under ⊤ X) (t₁ t₂ : W.Under ⊤ Y) (f₁ : s.right ⟶ t₁.right) (f₂ : s.right ⟶ t₂.right)
    (h₁ : f ≫ t₁.hom = s.hom ≫ f₁) (h₂ : f ≫ t₂.hom = s.hom ≫ f₂) :
    F.map f₁ ≫ d.ι.app t₁ = F.map f₂ ≫ d.ι.app t₂ := by
  obtain ⟨V, k, hk, m, hkm⟩ := exists_leftSquare t₂.hom t₁.hom t₁.prop
  obtain ⟨V', q, hq, hq'⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext
    (f₁ ≫ m) (f₂ ≫ k) s.hom s.prop
    (by rw [← Category.assoc, ← h₁, ← Category.assoc, ← h₂, Category.assoc, Category.assoc, hkm])
  have key : t₁.hom ≫ m ≫ q = t₂.hom ≫ k ≫ q := by
    rw [← Category.assoc, ← hkm, Category.assoc]
  have hmem : W (t₂.hom ≫ k ≫ q) := W.comp_mem _ _ t₂.prop (W.comp_mem _ _ hk hq)
  obtain ⟨t₃, a, b, hab⟩ : ∃ (t₃ : W.Under ⊤ Y) (a : t₁ ⟶ t₃) (b : t₂ ⟶ t₃),
      f₁ ≫ a.right = f₂ ≫ b.right := by
    refine ⟨MorphismProperty.Under.mk ⊤ (t₂.hom ≫ k ≫ q) hmem,
      MorphismProperty.Under.homMk (m ≫ q) key trivial,
      MorphismProperty.Under.homMk (k ≫ q) rfl trivial, ?_⟩
    change f₁ ≫ m ≫ q = f₂ ≫ k ≫ q
    rw [← Category.assoc, ← Category.assoc, hq']
  have hw₁ : F.map a.right ≫ d.ι.app t₃ = d.ι.app t₁ := d.w a
  have hw₂ : F.map b.right ≫ d.ι.app t₃ = d.ι.app t₂ := d.w b
  calc F.map f₁ ≫ d.ι.app t₁
      = F.map f₁ ≫ F.map a.right ≫ d.ι.app t₃ := by rw [hw₁]
    _ = (F.map f₁ ≫ F.map a.right) ≫ d.ι.app t₃ := (Category.assoc _ _ _).symm
    _ = F.map (f₁ ≫ a.right) ≫ d.ι.app t₃ := by rw [F.map_comp]
    _ = F.map (f₂ ≫ b.right) ≫ d.ι.app t₃ := by rw [hab]
    _ = (F.map f₂ ≫ F.map b.right) ≫ d.ι.app t₃ := by rw [F.map_comp]
    _ = F.map f₂ ≫ F.map b.right ≫ d.ι.app t₃ := Category.assoc _ _ _
    _ = F.map f₂ ≫ d.ι.app t₂ := by rw [hw₂]

/-- Substitution of `b = A ≫ r ≫ p` in `(b ≫ q) ≫ D`. -/
private lemma comp_reassoc {P Q R S T U : H} {A : P ⟶ Q} {r : Q ⟶ R} {p : R ⟶ S} {b : P ⟶ S}
    (h : b = A ≫ r ≫ p) (q : S ⟶ T) (D : T ⟶ U) :
    A ≫ r ≫ (p ≫ q) ≫ D = (b ≫ q) ≫ D := by
  rw [h]; simp only [Category.assoc]

/-- If `α ≫ p = 𝟙`, `φ ≫ ψ = 𝟙` and `p ≫ φ = q`, then `α ≫ q ≫ ψ = 𝟙`. -/
lemma comp_comp_eq_id {P Q R : H} {α : P ⟶ Q} {p : Q ⟶ P} {φ : P ⟶ R} {ψ : R ⟶ P}
    {q : Q ⟶ R} (hα : α ≫ p = 𝟙 P) (hφψ : φ ≫ ψ = 𝟙 P) (hq : p ≫ φ = q) :
    α ≫ q ≫ ψ = 𝟙 P := by
  rw [← hq, Category.assoc, hφψ, Category.comp_id, hα]

/-- Let `β ≫ p = 𝟙`, `p ≫ v = m ≫ k`, `b ≫ g = β ≫ m` and `g ≫ k = 𝟙`. Then `b = v`. -/
lemma eq_of_split_comp_eq {P Q R S : H} {β : P ⟶ Q} {p : Q ⟶ P} {v : P ⟶ R} {m : Q ⟶ S}
    {k : S ⟶ R} {b : P ⟶ R} {g : R ⟶ S} (hβ : β ≫ p = 𝟙 P) (h₁ : p ≫ v = m ≫ k)
    (h₂ : b ≫ g = β ≫ m) (h₃ : g ≫ k = 𝟙 R) : b = v :=
  calc b = b ≫ 𝟙 R := (Category.comp_id b).symm
    _ = (b ≫ g) ≫ k := by rw [← h₃, Category.assoc]
    _ = (β ≫ m) ≫ k := by rw [h₂]
    _ = (β ≫ p) ≫ v := by rw [Category.assoc, ← h₁, Category.assoc]
    _ = v := by rw [hβ, Category.id_comp]

/-- If `x ≫ w = y ≫ z`, `κ ≫ eh = z` and `eh ≫ ei = 𝟙`, then `x ≫ w ≫ ei = y ≫ κ`. -/
lemma comp_comp_inv_eq {P Q R S V : H} {x : P ⟶ Q} {w : Q ⟶ R} {y : P ⟶ S} {z : S ⟶ R}
    {κ : S ⟶ V} {eh : V ⟶ R} {ei : R ⟶ V} (h₁ : x ≫ w = y ≫ z) (h₂ : κ ≫ eh = z)
    (h₃ : eh ≫ ei = 𝟙 V) : x ≫ w ≫ ei = y ≫ κ := by
  rw [← Category.assoc, h₁, ← h₂, Category.assoc, Category.assoc, h₃, Category.comp_id]

/-- Let `c` be a value of `RF` at `X` and `d` a cocone on the ind-object at `Y`. A morphism
`f : X ⟶ Y` induces a morphism `c.pt ⟶ d.pt` that is compatible with the coprojections along every
square `f ≫ t = s ≫ f'`. See [Stacks, Tag 05SA, (1)]. -/
public lemma exists_map_of_isRightDerivedValueAt {X Y : C} (f : X ⟶ Y)
    {c : Cocone (indDiagram F W X)} (hc : F.IsRightDerivedValueAt W X c)
    (d : Cocone (indDiagram F W Y)) :
    ∃ u : c.pt ⟶ d.pt, ∀ (s : W.Under ⊤ X) (t : W.Under ⊤ Y) (f' : s.right ⟶ t.right),
      f ≫ t.hom = s.hom ≫ f' → c.ι.app s ≫ u = F.map f' ≫ d.ι.app t := by
  obtain ⟨s₀, r, hr, hcof⟩ := hc
  obtain ⟨Y₀, t₀, ht₀, f₀, hsq₀⟩ := exists_leftSquare f (X' := s₀.right) s₀.hom s₀.prop
  refine ⟨r ≫ F.map f₀ ≫ d.ι.app (MorphismProperty.Under.mk ⊤ t₀ ht₀), ?_⟩
  intro s t f' hsq
  obtain ⟨k, β, α, hk⟩ := hcof s
  obtain ⟨Yk, tk, htk, fk, hsqk⟩ := exists_leftSquare f (X' := k.right) k.hom k.prop
  have key : ∀ (s' : W.Under ⊤ X) (a : s' ⟶ k) (t : W.Under ⊤ Y) (f' : s'.right ⟶ t.right),
      f ≫ t.hom = s'.hom ≫ f' → F.map f' ≫ d.ι.app t
        = F.map (a.right ≫ fk) ≫ d.ι.app (MorphismProperty.Under.mk ⊤ tk htk) := by
    intro s' a t f' hsq'
    refine map_comp_ι_app_eq F W f s' t (MorphismProperty.Under.mk ⊤ tk htk) f'
      (a.right ≫ fk) hsq' ?_
    refine hsqk.trans ?_
    simp [← MorphismProperty.Under.w a]
  have e₁ := key s₀ α (MorphismProperty.Under.mk ⊤ t₀ ht₀) f₀ hsq₀
  have e₂ := key s β t f' hsq
  have h₁ := e₁.trans congr($(F.map_comp α.right fk) ≫ _)
  have h₂ := e₂.trans congr($(F.map_comp β.right fk) ≫ _)
  exact congr(c.ι.app s ≫ r ≫ $h₁).trans ((comp_reassoc hk _ _).trans h₂.symm)

/-- Let `c` and `d` be values of `RF` at `X` and `Y` and let `u : c.pt ⟶ d.pt` be the morphism
induced by `f : X ⟶ Y`. Then there are a square `f ≫ t = s ≫ f'` and sections `α` and `β` of the
coprojections at `s` and `t` with `α ≫ F(f') = u ≫ β`. -/
lemma exists_compatible_retraction_square {X Y : C} (f : X ⟶ Y)
    {c : Cocone (indDiagram F W X)} (hc : F.IsRightDerivedValueAt W X c)
    {d : Cocone (indDiagram F W Y)} (hd : F.IsRightDerivedValueAt W Y d)
    (u : c.pt ⟶ d.pt)
    (hu : ∀ (s : W.Under ⊤ X) (t : W.Under ⊤ Y) (f' : s.right ⟶ t.right),
      f ≫ t.hom = s.hom ≫ f' → c.ι.app s ≫ u = F.map f' ≫ d.ι.app t) :
    ∃ (s : W.Under ⊤ X) (t : W.Under ⊤ Y) (α : c.pt ⟶ F.obj s.right)
      (β : d.pt ⟶ F.obj t.right) (f' : s.right ⟶ t.right),
      α ≫ c.ι.app s = 𝟙 c.pt ∧ β ≫ d.ι.app t = 𝟙 d.pt ∧
        f ≫ t.hom = s.hom ≫ f' ∧ α ≫ F.map f' = u ≫ β := by
  obtain ⟨s₀, α, hα, -⟩ := hc
  obtain ⟨t₀, r, hr, hcof⟩ := hd
  obtain ⟨ty, f₁, hsq₁⟩ := exists_leftSquare_under W f s₀
  obtain ⟨t', w, v, hwv⟩ := hcof ty
  have hstep : α ≫ F.map f₁ ≫ d.ι.app ty = u :=
    calc α ≫ F.map f₁ ≫ d.ι.app ty = α ≫ c.ι.app s₀ ≫ u :=
        congrArg (fun z ↦ α ≫ z) (hu s₀ ty f₁ hsq₁).symm
      _ = (α ≫ c.ι.app s₀) ≫ u := (Category.assoc _ _ _).symm
      _ = 𝟙 c.pt ≫ u := by rw [hα]
      _ = u := Category.id_comp u
  refine ⟨s₀, t', α, r ≫ F.map v.right, f₁ ≫ w.right, hα, ?_, ?_, ?_⟩
  · have hv : F.map v.right ≫ d.ι.app t' = d.ι.app t₀ := d.w v
    calc (r ≫ F.map v.right) ≫ d.ι.app t' = r ≫ F.map v.right ≫ d.ι.app t' :=
          Category.assoc _ _ _
      _ = r ≫ d.ι.app t₀ := by rw [hv]
      _ = 𝟙 d.pt := hr
  · have hw : ty.hom ≫ w.right = t'.hom := MorphismProperty.Under.w w
    calc f ≫ t'.hom = f ≫ ty.hom ≫ w.right := by rw [hw]
      _ = (f ≫ ty.hom) ≫ w.right := (Category.assoc _ _ _).symm
      _ = (s₀.hom ≫ f₁) ≫ w.right := by rw [hsq₁]
      _ = s₀.hom ≫ f₁ ≫ w.right := Category.assoc _ _ _
  · have e₁ : F.map f₁ ≫ d.ι.app ty ≫ r ≫ F.map v.right
        = (F.map f₁ ≫ d.ι.app ty) ≫ r ≫ F.map v.right := (Category.assoc _ _ _).symm
    calc α ≫ F.map (f₁ ≫ w.right) = α ≫ F.map f₁ ≫ F.map w.right := by rw [F.map_comp]
      _ = α ≫ F.map f₁ ≫ d.ι.app ty ≫ r ≫ F.map v.right :=
          congrArg (fun z ↦ α ≫ F.map f₁ ≫ z) hwv
      _ = α ≫ (F.map f₁ ≫ d.ι.app ty) ≫ r ≫ F.map v.right := congrArg (fun z ↦ α ≫ z) e₁
      _ = (α ≫ F.map f₁ ≫ d.ι.app ty) ≫ r ≫ F.map v.right := (Category.assoc _ _ _).symm
      _ = u ≫ r ≫ F.map v.right := by rw [hstep]

/-- Let `c` and `d` be values of `RF` at `X` and `Y`, let `f ≫ t = s ≫ f'` be a square, and let `α`
and `β` be sections of the coprojections at `s` and `t`. A morphism `u : c.pt ⟶ d.pt` with
`u ≫ β = α ≫ F(f')` is the morphism induced by `f`. -/
lemma ι_app_comp_eq_of_section {X Y : C} (f : X ⟶ Y) {c : Cocone (indDiagram F W X)}
    (hc : F.IsRightDerivedValueAt W X c) {d : Cocone (indDiagram F W Y)} {s : W.Under ⊤ X}
    {t : W.Under ⊤ Y} {f' : s.right ⟶ t.right} (hsq : f ≫ t.hom = s.hom ≫ f')
    {α : c.pt ⟶ F.obj s.right} {β : d.pt ⟶ F.obj t.right} (hα : α ≫ c.ι.app s = 𝟙 c.pt)
    (hβ : β ≫ d.ι.app t = 𝟙 d.pt) {u : c.pt ⟶ d.pt} (hu : u ≫ β = α ≫ F.map f')
    (s' : W.Under ⊤ X) (t' : W.Under ⊤ Y) (g : s'.right ⟶ t'.right)
    (hg : f ≫ t'.hom = s'.hom ≫ g) : c.ι.app s' ≫ u = F.map g ≫ d.ι.app t' := by
  obtain ⟨v, hv⟩ := exists_map_of_isRightDerivedValueAt F W f hc d
  exact congr(c.ι.app s' ≫ $(eq_of_split_comp_eq hα (hv s t f' hsq) hu hβ)).trans (hv s' t' g hg)

end Values

end DerivedFunctorValues

end

end
