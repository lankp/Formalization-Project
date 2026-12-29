/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Triangle/Values.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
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

## Main definitions

* `DerivedFunctorValues.indDiagram`: the ind-object `(X ⟶ X') ↦ F(X')` that defines `RF(X)`.
* `DerivedFunctorValues.idIndex`: its index `𝟙 X`.

## Main results

* `DerivedFunctorValues.exists_iso_of_isRightDerivedValueAt`: two values of `RF` at an object are
  isomorphic.
* `DerivedFunctorValues.exists_map_of_isRightDerivedValueAt`: a morphism `X ⟶ Y` induces a morphism
  `RF(X) ⟶ RF(Y)`.

## References

* [Stacks Project, Tag 05S9](https://stacks.math.columbia.edu/tag/05S9)
* [Stacks Project, Tag 05SA](https://stacks.math.columbia.edu/tag/05SA)
* [Stacks Project, Tag 05SC](https://stacks.math.columbia.edu/tag/05SC)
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

/-- The ind-object `X/W ⟶ H`, `(s : X ⟶ X') ↦ F(X')` of Tag 05S9. -/
public abbrev indDiagram (X : C) : W.Under ⊤ X ⥤ H :=
  MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F

/-- The identity index `𝟙 X` of the category `X/W`. It is initial there, and it is the index at
which the retractions of the source's proof of Tag 05SC are taken. -/
abbrev idIndex (W : MorphismProperty C) [W.ContainsIdentities] (X : C) : W.Under ⊤ X :=
  MorphismProperty.Under.mk ⊤ (𝟙 X) (W.id_mem X)

/-- A cocone at which the ind-object is essentially constant is a colimit cocone. -/
lemma nonempty_isColimit_of_isRightDerivedValueAt {X : C}
    {c : Cocone (indDiagram F W X)} (hc : F.IsRightDerivedValueAt W X c) :
    Nonempty (IsColimit c) := by
  obtain ⟨s₀, r, hr, hcof⟩ := hc
  refine ⟨EssentiallyConstantInd.IsEssentiallyConstantWith.isColimit
    (M := indDiagram F W X) (t := c) (i := s₀) (r := r) ⟨hr, fun j => ?_⟩⟩
  obtain ⟨t, u, v, huv⟩ := hcof j
  exact ⟨t, v, u, huv⟩

/-- Two values of `RF` at the same object are isomorphic compatibly with the coprojections. -/
lemma exists_iso_of_isRightDerivedValueAt {X : C} {c d : Cocone (indDiagram F W X)}
    (hc : F.IsRightDerivedValueAt W X c) (hd : F.IsRightDerivedValueAt W X d) :
    ∃ e : c.pt ≅ d.pt, ∀ s, c.ι.app s ≫ e.hom = d.ι.app s := by
  obtain ⟨hc'⟩ := nonempty_isColimit_of_isRightDerivedValueAt F W hc
  obtain ⟨hd'⟩ := nonempty_isColimit_of_isRightDerivedValueAt F W hd
  exact ⟨hc'.coconePointUniqueUpToIso hd', fun s => hc'.comp_coconePointUniqueUpToIso_hom hd' s⟩

variable [W.HasLeftCalculusOfFractions]

/-- The Ore condition MS2, read on the index categories: a morphism `f : X ⟶ Y` and an index
`s` of `X/W` are completed by an index `t` of `Y/W` and a morphism `f' : X' ⟶ Y'` with
`f ≫ t = s ≫ f'`. -/
lemma exists_leftSquare_under {X Y : C} (f : X ⟶ Y) (s : W.Under ⊤ X) :
    ∃ (t : W.Under ⊤ Y) (f' : s.right ⟶ t.right), f ≫ t.hom = s.hom ≫ f' := by
  obtain ⟨Y', t, ht, f', hf'⟩ := exists_leftSquare f s.hom s.prop
  exact ⟨MorphismProperty.Under.mk ⊤ t ht, f', hf'⟩

/-- The composite `F(X') ⟶ F(Y') ⟶ d.pt` attached to a square `f ≫ t = s ≫ f'` over a fixed
index `s` of `X/W` does not depend on the square. This is the well-definedness step in the
construction of the induced morphism of Tag 05SA. -/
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

/-- Reassociation, used to finish the construction of the induced morphism below: substituting
`b = A ≫ r ≫ p` into `(b ≫ q) ≫ D` gives `A ≫ r ≫ (p ≫ q) ≫ D`. It is stated for abstract
morphisms of `H` because the composites in question involve the coprojections of a cocone on the
ind-object, whose source is `F(X')` only after unfolding the diagram, so that `Category.assoc`
cannot be used as a rewrite rule on them. -/
private lemma comp_reassoc {P Q R S T U : H} {A : P ⟶ Q} {r : Q ⟶ R} {p : R ⟶ S} {b : P ⟶ S}
    (h : b = A ≫ r ≫ p) (q : S ⟶ T) (D : T ⟶ U) :
    A ≫ r ≫ (p ≫ q) ≫ D = (b ≫ q) ≫ D := by
  rw [h]; simp only [Category.assoc]

/-- A retraction is carried along a splitting: if `α ≫ p = 𝟙`, `φ ≫ ψ = 𝟙` and `p ≫ φ = q`, then
`α ≫ q ≫ ψ = 𝟙`. Like `comp_reassoc` it is stated for abstract morphisms of `H`, because the
morphisms it is applied to are coprojections of a cocone on the ind-object, whose source and target
are `F(X')` and the value only after unfolding the diagram. -/
lemma comp_comp_eq_id {P Q R : H} {α : P ⟶ Q} {p : Q ⟶ P} {φ : P ⟶ R} {ψ : R ⟶ P}
    {q : Q ⟶ R} (hα : α ≫ p = 𝟙 P) (hφψ : φ ≫ ψ = 𝟙 P) (hq : p ≫ φ = q) :
    α ≫ q ≫ ψ = 𝟙 P := by
  rw [← hq, Category.assoc, hφψ, Category.comp_id, hα]

/-- **A morphism out of a value is determined by one splitting of one coprojection.** If `p` is
split by `β`, if `p ≫ v` factors as `m ≫ k`, if `b ≫ g = β ≫ m` and if `g ≫ k = 𝟙`, then `b = v`.
This is the computation by which the morphisms `b` and `a` of a distinguished triangle of values are
identified with the morphisms of Tag 05SA: `v` is the morphism of Tag 05SA and `g` is the section
provided by the chosen index. Like `comp_reassoc` it is stated for abstract morphisms of `H`. -/
lemma eq_of_split_comp_eq {P Q R S : H} {β : P ⟶ Q} {p : Q ⟶ P} {v : P ⟶ R} {m : Q ⟶ S}
    {k : S ⟶ R} {b : P ⟶ R} {g : R ⟶ S} (hβ : β ≫ p = 𝟙 P) (h₁ : p ≫ v = m ≫ k)
    (h₂ : b ≫ g = β ≫ m) (h₃ : g ≫ k = 𝟙 R) : b = v :=
  calc b = b ≫ 𝟙 R := (Category.comp_id b).symm
    _ = (b ≫ g) ≫ k := by rw [← h₃, Category.assoc]
    _ = (β ≫ m) ≫ k := by rw [h₂]
    _ = (β ≫ p) ≫ v := by rw [Category.assoc, ← h₁, Category.assoc]
    _ = v := by rw [hβ, Category.id_comp]

/-- Transporting a morphism to a value along an isomorphism of values: from `x ≫ w = y ≫ z`,
`κ ≫ eh = z` and `eh ≫ ei = 𝟙` it follows that `x ≫ w ≫ ei = y ≫ κ`. Like `comp_reassoc` it is
stated for abstract morphisms of `H`. -/
lemma comp_comp_inv_eq {P Q R S V : H} {x : P ⟶ Q} {w : Q ⟶ R} {y : P ⟶ S} {z : S ⟶ R}
    {κ : S ⟶ V} {eh : V ⟶ R} {ei : R ⟶ V} (h₁ : x ≫ w = y ≫ z) (h₂ : κ ≫ eh = z)
    (h₃ : eh ≫ ei = 𝟙 V) : x ≫ w ≫ ei = y ≫ κ := by
  rw [← Category.assoc, h₁, ← h₂, Category.assoc, Category.assoc, h₃, Category.comp_id]

/-- **Tag 05SA(1)**, existence. If `RF` is defined at `X` with value `c`, then a morphism
`f : X ⟶ Y` induces a morphism `c.pt ⟶ d.pt` to the vertex of any cocone `d` on the ind-object
at `Y`, compatible with the coprojections along every square `f ≫ t = s ≫ f'` with `s` an index
of `X/W` and `t` an index of `Y/W`. -/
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
  erw [e₁, e₂, F.map_comp, F.map_comp]
  exact comp_reassoc hk _ _

/-- **The choice of compatible retractions** in the source's proof of Tag 05SC. Let `RF` be
defined at `X` with value `c` and at `Y` with value `d`, and let `u : c.pt ⟶ d.pt` be the induced
morphism of Tag 05SA attached to `f : X ⟶ Y`. Then there are indices `s : X ⟶ X'`, `t : Y ⟶ Y'`,
a morphism `f' : X' ⟶ Y'` filling the square `f ≫ t = s ≫ f'`, and sections
`α : c.pt ⟶ F(X')`, `β : d.pt ⟶ F(Y')` of the coprojections at `s` and `t`, such that the square
`α ≫ F(f') = u ≫ β` commutes.

*Argument (the source's).* Take for `s` the index and for `α` the section given by essential
constancy at `X`, and complete `f` and `s` to a square `f ≫ t₁ = s ≫ f₁` by the Ore condition
MS2. The square `α ≫ F(f₁) = u ≫ β₁` need not commute for any candidate `β₁`; what does hold, by
the defining property of `u` at the square `(s, t₁, f₁)` and `α ≫ c_s = 𝟙`, is
`α ≫ F(f₁) ≫ d_{t₁} = u`. Essential constancy at `Y` provides a transition `w : t₁ ⟶ t'` and an
index morphism `v` from the base index with `F(w) = d_{t₁} ≫ r ≫ F(v)`; taking
`β := r ≫ F(v)` and `f' := f₁ ≫ w` turns that identity into the commuting square, while `β` is a
section because `F(v) ≫ d_{t'} = d_{base}`. -/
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
        congrArg (fun z => α ≫ z) (hu s₀ ty f₁ hsq₁).symm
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
          congrArg (fun z => α ≫ F.map f₁ ≫ z) hwv
      _ = α ≫ (F.map f₁ ≫ d.ι.app ty) ≫ r ≫ F.map v.right := congrArg (fun z => α ≫ z) e₁
      _ = (α ≫ F.map f₁ ≫ d.ι.app ty) ≫ r ≫ F.map v.right := (Category.assoc _ _ _).symm
      _ = u ≫ r ≫ F.map v.right := by rw [hstep]

end Values

end DerivedFunctorValues

end

end
