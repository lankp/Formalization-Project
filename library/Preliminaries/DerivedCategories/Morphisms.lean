/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Morphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Preliminaries.Categories.EssentiallyConstant.ProObject
public import Preliminaries.Categories.Localization.Saturated.Defs
public import Preliminaries.DerivedCategories.DefinedAt

/-!
# Derived functors and the morphisms that are inverted

## Main definitions

* `CategoryTheory.coprj`: a coprojection of a cocone on the ind-object that defines `RF(X)`.

## Main results

* `CategoryTheory.Functor.exists_isRightDerivedValueAt_iff_and_isIso_of_mem`: for `s : X ⟶ Y` in a
  class `W` with left calculus of fractions, `RF` is defined at `X` if and only if it is at `Y`, and
  `RF(s)` is then an isomorphism.

## References

* [Stacks Project, Tag 05S9](https://stacks.math.columbia.edu/tag/05S9)
* [Stacks Project, Tag 05SA](https://stacks.math.columbia.edu/tag/05SA)
* [Stacks Project, Tag 05SB](https://stacks.math.columbia.edu/tag/05SB)
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

variable {C : Type u₁} {H : Type u₂} [Category.{v₁} C] [Category.{v₂} H]

/-- The composite of a morphism `Y ⟶ Y'` in `W` with a morphism `s : X ⟶ Y` in `W`. -/
private abbrev precompUnder {W : MorphismProperty C} [W.IsStableUnderComposition] {X Y : C}
    {s : X ⟶ Y} (hs : W s) (b : W.Under ⊤ Y) : W.Under ⊤ X :=
  MorphismProperty.Under.mk ⊤ (s ≫ b.hom) (W.comp_mem _ _ hs b.prop)

/-- A coprojection of a cocone on the ind-object that defines `RF(X)`. -/
abbrev coprj {W : MorphismProperty C} {X : C} {F : C ⥤ H}
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    (a : W.Under ⊤ X) : F.obj a.right ⟶ c.pt := c.ι.app a

/-- The coprojections of a cocone are compatible with the morphisms below `X`. -/
lemma map_comp_coprj {W : MorphismProperty C} {X : C} (F : C ⥤ H)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    {a a' : W.Under ⊤ X} (g : a.right ⟶ a'.right) (hg : a.hom ≫ g = a'.hom) :
    F.map g ≫ coprj c a' = coprj c a :=
  c.w (MorphismProperty.Under.homMk g hg)

/-- A morphism below `Y` is one below `X`. -/
private lemma precompUnder_w {W : MorphismProperty C} [W.IsStableUnderComposition] {X Y : C}
    {s : X ⟶ Y} (hs : W s) {b b' : W.Under ⊤ Y} (g : b.right ⟶ b'.right)
    (hg : b.hom ≫ g = b'.hom) : (precompUnder hs b).hom ≫ g = (precompUnder hs b').hom := by
  change (s ≫ b.hom) ≫ g = s ≫ b'.hom
  rw [Category.assoc, hg]

/-- The coprojection at the composite of `s : X ⟶ Y` with a morphism `Y ⟶ Y'`. -/
private abbrev coprjPrecomp {W : MorphismProperty C} [W.IsStableUnderComposition] {X Y : C}
    {s : X ⟶ Y} (hs : W s) {F : C ⥤ H}
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    (b : W.Under ⊤ Y) : F.obj b.right ⟶ c.pt := coprj c (precompUnder hs b)

section
variable {W : MorphismProperty C} [W.IsStableUnderComposition] {X Y : C} {s : X ⟶ Y}

/-- The coprojections `coprjPrecomp` are compatible with the morphisms below `Y`. -/
private lemma map_comp_coprjPrecomp (hs : W s) (F : C ⥤ H)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    {b b' : W.Under ⊤ Y} (g : b.right ⟶ b'.right) (hg : b.hom ≫ g = b'.hom) :
    F.map g ≫ coprjPrecomp hs c b' = coprjPrecomp hs c b :=
  map_comp_coprj (a := precompUnder hs b) (a' := precompUnder hs b') F c g (precompUnder_w hs g hg)

/-- The coprojections `coprj` and `coprjPrecomp` are compatible with commutative squares. -/
private lemma map_comp_coprjPrecomp_sq (hs : W s) (F : C ⥤ H)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    (a : W.Under ⊤ X) (b : W.Under ⊤ Y) (f : a.right ⟶ b.right)
    (hf : a.hom ≫ f = s ≫ b.hom) : F.map f ≫ coprjPrecomp hs c b = coprj c a :=
  map_comp_coprj (a := a) (a' := precompUnder hs b) F c f hf

end

/-- A morphism `s : X ⟶ Y` and a morphism `X ⟶ X'` in `W` can be completed to a commutative square
with a morphism `Y ⟶ Y'` in `W`. -/
private lemma exists_under_sq {W : MorphismProperty C} [W.HasLeftCalculusOfFractions]
    {X Y : C} (s : X ⟶ Y) (a : W.Under ⊤ X) :
    ∃ (b : W.Under ⊤ Y) (f : a.right ⟶ b.right), a.hom ≫ f = s ≫ b.hom := by
  obtain ⟨ψ, hψ⟩ := (MorphismProperty.RightFraction.mk a.hom a.prop s).exists_leftFraction
  exact ⟨MorphismProperty.Under.mk ⊤ ψ.s ψ.hs, ψ.f, hψ.symm⟩

/-- Two morphisms in `W` with source `Y` map to a third one. -/
private lemma exists_under_common {W : MorphismProperty C} [W.HasLeftCalculusOfFractions]
    {Y : C} (b₁ b₂ : W.Under ⊤ Y) :
    ∃ (b : W.Under ⊤ Y) (g₁ : b₁.right ⟶ b.right) (g₂ : b₂.right ⟶ b.right),
      b₁.hom ≫ g₁ = b.hom ∧ b₂.hom ≫ g₂ = b.hom := by
  obtain ⟨ψ, hψ⟩ := (MorphismProperty.RightFraction.mk b₁.hom b₁.prop b₂.hom).exists_leftFraction
  exact ⟨MorphismProperty.Under.mk ⊤ (b₂.hom ≫ ψ.s) (W.comp_mem _ _ b₂.prop ψ.hs), ψ.f, ψ.s,
    hψ.symm, rfl⟩

/-- Two morphisms with equal composites with a morphism in `W` become equal after composition with a
morphism below `Y`. -/
private lemma exists_under_postcomp_eq {W : MorphismProperty C} [W.HasLeftCalculusOfFractions]
    {Y : C} (b : W.Under ⊤ Y) {Z Z' : C} (σ : Z' ⟶ Z) (hσ : W σ) (h₁ h₂ : Z ⟶ b.right)
    (h : σ ≫ h₁ = σ ≫ h₂) :
    ∃ (b' : W.Under ⊤ Y) (q : b.right ⟶ b'.right),
      b.hom ≫ q = b'.hom ∧ h₁ ≫ q = h₂ ≫ q := by
  obtain ⟨V, t, ht, hteq⟩ :=
    MorphismProperty.HasLeftCalculusOfFractions.ext h₁ h₂ σ hσ h
  exact ⟨MorphismProperty.Under.mk ⊤ (b.hom ≫ t) (W.comp_mem _ _ b.prop ht), t, rfl, hteq⟩

section Uniqueness

/-- The retraction of a value of `RF(X)` gives the morphism to the vertex of every other cocone. -/
private lemma coprj_comp_retraction {W : MorphismProperty C} {X : C} (F : C ⥤ H)
    {c c' : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
    {a₀ : W.Under ⊤ X} {r : c.pt ⟶ F.obj a₀.right}
    (h : ∀ a : W.Under ⊤ X, ∃ (t : W.Under ⊤ X) (u : a ⟶ t) (v : a₀ ⟶ t),
      F.map u.right = coprj c a ≫ r ≫ F.map v.right)
    (a : W.Under ⊤ X) : coprj c a ≫ r ≫ coprj c' a₀ = coprj c' a := by
  obtain ⟨t, u, v, huv⟩ := h a
  rw [← map_comp_coprj F c' v.right (MorphismProperty.Under.w v),
    ← map_comp_coprj F c' u.right (MorphismProperty.Under.w u), huv]
  simp

/-- Two values of `RF(X)` are isomorphic, compatibly with the coprojections. -/
private lemma exists_isIso_comp_coprj {W : MorphismProperty C} {X : C} (F : C ⥤ H)
    {c c' : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
    (h : F.IsRightDerivedValueAt W X c) (h' : F.IsRightDerivedValueAt W X c') :
    ∃ α : c.pt ⟶ c'.pt, (∀ a, coprj c a ≫ α = coprj c' a) ∧ IsIso α := by
  obtain ⟨a₀, r, hr, hb⟩ := h
  obtain ⟨a₀', r', hr', hb'⟩ := h'
  have hr₁ : r ≫ coprj c a₀ = 𝟙 c.pt := hr
  have hr₂ : r' ≫ coprj c' a₀' = 𝟙 c'.pt := hr'
  have hb₁ : ∀ a : W.Under ⊤ X, ∃ (t : W.Under ⊤ X) (u : a ⟶ t) (v : a₀ ⟶ t),
    F.map u.right = coprj c a ≫ r ≫ F.map v.right := hb
  have hb₂ : ∀ a : W.Under ⊤ X, ∃ (t : W.Under ⊤ X) (u : a ⟶ t) (v : a₀' ⟶ t),
    F.map u.right = coprj c' a ≫ r' ≫ F.map v.right := hb'
  refine ⟨r ≫ coprj c' a₀, fun a ↦ coprj_comp_retraction F hb₁ a,
    ⟨⟨r' ≫ coprj c a₀', ?_, ?_⟩⟩⟩
  · rwa [Category.assoc, coprj_comp_retraction (c := c') (c' := c) F hb₂ a₀]
  · rwa [Category.assoc, coprj_comp_retraction (c := c) (c' := c') F hb₁ a₀']

end Uniqueness

section Transport

variable {W : MorphismProperty C} [W.HasLeftCalculusOfFractions] {X Y : C}

/-- The coprojection given by a commutative square does not depend on the square. -/
private lemma map_comp_coprj_eq {s : X ⟶ Y} (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F))
    {a : W.Under ⊤ X} {b₁ b₂ : W.Under ⊤ Y}
    (f₁ : a.right ⟶ b₁.right) (f₂ : a.right ⟶ b₂.right)
    (h₁ : a.hom ≫ f₁ = s ≫ b₁.hom) (h₂ : a.hom ≫ f₂ = s ≫ b₂.hom) :
    F.map f₁ ≫ coprj d b₁ = F.map f₂ ≫ coprj d b₂ := by
  obtain ⟨b, g₁, g₂, hg₁, hg₂⟩ := exists_under_common b₁ b₂
  have key : a.hom ≫ f₁ ≫ g₁ = a.hom ≫ f₂ ≫ g₂ := by
    rw [reassoc_of% h₁, reassoc_of% h₂, hg₁, hg₂]
  obtain ⟨b', q, hq, heq⟩ :=
    exists_under_postcomp_eq b a.hom a.prop (f₁ ≫ g₁) (f₂ ≫ g₂) key
  have heq' : f₁ ≫ g₁ ≫ q = f₂ ≫ g₂ ≫ q := by simpa using heq
  rw [← map_comp_coprj F d g₁ hg₁, ← map_comp_coprj F d g₂ hg₂, ← map_comp_coprj F d q hq]
  calc F.map f₁ ≫ F.map g₁ ≫ F.map q ≫ coprj d b'
      = F.map (f₁ ≫ g₁ ≫ q) ≫ coprj d b' := by simp
    _ = F.map (f₂ ≫ g₂ ≫ q) ≫ coprj d b' := by rw [heq']
    _ = F.map f₂ ≫ F.map g₂ ≫ F.map q ≫ coprj d b' := by simp

/-- The coprojection at `X` given by a cocone at `Y` and a morphism `s : X ⟶ Y`. -/
private noncomputable def transportι (s : X ⟶ Y) (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F))
    (a : W.Under ⊤ X) : F.obj a.right ⟶ d.pt :=
  F.map (exists_under_sq s a).choose_spec.choose ≫ coprj d (exists_under_sq s a).choose

/-- The coprojection `transportι` is given by every commutative square. -/
private lemma transportι_eq (s : X ⟶ Y) (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F))
    (a : W.Under ⊤ X) (b : W.Under ⊤ Y) (f : a.right ⟶ b.right)
    (hf : a.hom ≫ f = s ≫ b.hom) : transportι s F d a = F.map f ≫ coprj d b :=
  map_comp_coprj_eq F d _ f (exists_under_sq s a).choose_spec.choose_spec hf

/-- The coprojection `transportι` at a composite with `s` is the given coprojection. -/
private lemma transportι_precompUnder {s : X ⟶ Y} (hs : W s) (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F))
    (b : W.Under ⊤ Y) : transportι s F d (precompUnder hs b) = coprj d b := by
  have h : transportι s F d (precompUnder hs b) = F.map (𝟙 b.right) ≫ coprj d b :=
    transportι_eq s F d (precompUnder hs b) b (𝟙 b.right) (Category.comp_id _)
  rw [h, F.map_id, Category.id_comp]

/-- The cocone at `X` given by a cocone at `Y` and a morphism `X ⟶ Y`. -/
private noncomputable def transportCocone (s : X ⟶ Y) (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F)) :
    Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F) where
  pt := d.pt
  ι :=
    { app := transportι s F d
      naturality := fun a a' u ↦ by
        obtain ⟨b, f, hf⟩ := exists_under_sq s a'
        have h1 : transportι s F d a' = F.map f ≫ coprj d b := transportι_eq s F d a' b f hf
        have h2 : transportι s F d a = F.map (u.right ≫ f) ≫ coprj d b :=
          transportι_eq s F d a b (u.right ≫ f) (by
            rw [← Category.assoc, MorphismProperty.Under.w, hf])
        change F.map u.right ≫ transportι s F d a' = transportι s F d a ≫ 𝟙 d.pt
        rw [h1, h2]
        simp }

/-- For `s : X ⟶ Y` in `W` a value of `RF(Y)` gives one of `RF(X)`. -/
private lemma isRightDerivedValueAt_transportCocone {s : X ⟶ Y} (hs : W s) (F : C ⥤ H)
    {d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F)}
    (hd : F.IsRightDerivedValueAt W Y d) :
    F.IsRightDerivedValueAt W X (transportCocone s F d) := by
  obtain ⟨b₀, ρ, hρ, hbd⟩ := hd
  have hρ' : ρ ≫ coprj d b₀ = 𝟙 d.pt := hρ
  refine ⟨precompUnder hs b₀, ρ, ?_, ?_⟩
  · change ρ ≫ transportι s F d (precompUnder hs b₀) = 𝟙 d.pt
    rw [transportι_precompUnder hs F d b₀]
    exact hρ'
  · intro a
    obtain ⟨b, f, hf⟩ := exists_under_sq s a
    obtain ⟨b', μ, ν, hμν⟩ := hbd b
    have hμν' : F.map μ.right = coprj d b ≫ ρ ≫ F.map ν.right := hμν
    refine ⟨precompUnder hs b',
      MorphismProperty.Under.homMk (f ≫ μ.right)
        (by
          calc a.hom ≫ f ≫ μ.right = (a.hom ≫ f) ≫ μ.right := by simp
            _ = (s ≫ b.hom) ≫ μ.right := by rw [hf]
            _ = s ≫ b'.hom := by rw [Category.assoc, MorphismProperty.Under.w]),
      MorphismProperty.Under.homMk ν.right (precompUnder_w hs ν.right
        (MorphismProperty.Under.w ν)), ?_⟩
    change F.map (f ≫ μ.right) = transportι s F d a ≫ ρ ≫ F.map ν.right
    rw [transportι_eq s F d a b f hf, F.map_comp, hμν']
    simp

end Transport

section Restriction

variable {W : MorphismProperty C} [W.HasLeftCalculusOfFractions] {X Y : C} {s : X ⟶ Y}

/-- The cocone at `Y` given by a cocone at `X` and a morphism `X ⟶ Y` in `W`. -/
private def restrictCocone (hs : W s) (F : C ⥤ H)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)) :
    Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F) where
  pt := c.pt
  ι :=
    { app := fun b ↦ coprjPrecomp hs c b
      naturality := fun b b' p ↦ by
        have h : F.map p.right ≫ coprjPrecomp hs c b' = coprjPrecomp hs c b :=
          map_comp_coprjPrecomp hs F c p.right (MorphismProperty.Under.w p)
        change F.map p.right ≫ coprjPrecomp hs c b' = coprjPrecomp hs c b ≫ 𝟙 c.pt
        simpa using h }

/-- Let `s : X ⟶ Y` be in `W`, let `a₀ ⟶ t` be a morphism below `X`, and let `f₀ : a₀ ⟶ b₀` and
`g : b ⟶ t` be compatible with `s`. Then `b₀` and `t` map to a third object `b'` below `Y`, such
that the composites `a₀ ⟶ b'` agree. -/
private lemma exists_under_refinement (hs : W s) {a₀ t : W.Under ⊤ X} {b₀ b : W.Under ⊤ Y}
    (f₀ : a₀.right ⟶ b₀.right) (hf₀ : a₀.hom ≫ f₀ = s ≫ b₀.hom) (v : a₀.right ⟶ t.right)
    (hv : a₀.hom ≫ v = t.hom) (g : b.right ⟶ t.right) (hg : s ≫ b.hom ≫ g = t.hom) :
    ∃ (b' : W.Under ⊤ Y) (p : b₀.right ⟶ b'.right) (m : t.right ⟶ b'.right),
      b₀.hom ≫ p = b'.hom ∧ b.hom ≫ g ≫ m = b'.hom ∧ f₀ ≫ p = v ≫ m := by
  obtain ⟨b₁, w, hw⟩ := exists_under_sq s t
  obtain ⟨b₂, p₀, p₁, hp₀, hp₁⟩ := exists_under_common b₀ b₁
  have ht : t.hom ≫ w ≫ p₁ = s ≫ b₂.hom := by rw [reassoc_of% hw, hp₁]
  obtain ⟨b₃, q₁, hq₁, e₁⟩ := exists_under_postcomp_eq b₂ s hs (b.hom ≫ g ≫ w ≫ p₁) b₂.hom
    (by rw [reassoc_of% hg, ht])
  obtain ⟨b₄, q₂, hq₂, e₂⟩ := exists_under_postcomp_eq b₃ a₀.hom a₀.prop (f₀ ≫ p₀ ≫ q₁)
    (v ≫ w ≫ p₁ ≫ q₁)
    (by rw [reassoc_of% hf₀, reassoc_of% hp₀, reassoc_of% hv, reassoc_of% ht])
  refine ⟨b₄, p₀ ≫ q₁ ≫ q₂, w ≫ p₁ ≫ q₁ ≫ q₂, ?_, ?_, ?_⟩
  · rw [reassoc_of% hp₀, reassoc_of% hq₁, hq₂]
  · simpa only [Category.assoc, reassoc_of% hq₁, hq₂] using congrArg (· ≫ q₂) e₁
  · simpa only [Category.assoc] using e₂

/-- For `s : X ⟶ Y` in `W` a value of `RF(X)` gives one of `RF(Y)`. -/
private lemma isRightDerivedValueAt_restrictCocone (hs : W s) (F : C ⥤ H)
    {c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
    (hc : F.IsRightDerivedValueAt W X c) :
    F.IsRightDerivedValueAt W Y (restrictCocone hs F c) := by
  obtain ⟨a₀, r, hr, hb⟩ := hc
  have hr' : r ≫ coprj c a₀ = 𝟙 c.pt := hr
  obtain ⟨b₀, f₀, hf₀⟩ := exists_under_sq s a₀
  refine ⟨b₀, r ≫ F.map f₀, ?_, ?_⟩
  · have h : F.map f₀ ≫ coprjPrecomp hs c b₀ = coprj c a₀ :=
      map_comp_coprjPrecomp_sq hs F c a₀ b₀ f₀ hf₀
    change (r ≫ F.map f₀) ≫ coprjPrecomp hs c b₀ = 𝟙 c.pt
    rwa [Category.assoc, h]
  · intro b
    obtain ⟨t, u, v, huv⟩ := hb (precompUnder hs b)
    obtain ⟨g, hg, hFg⟩ : ∃ g : b.right ⟶ t.right, s ≫ b.hom ≫ g = t.hom ∧
        F.map g = coprjPrecomp hs c b ≫ r ≫ F.map v.right :=
      ⟨u.right, (Category.assoc _ _ _).symm.trans (MorphismProperty.Under.w u), huv⟩
    obtain ⟨b', p, m, hp, hm, hpm⟩ :=
      exists_under_refinement hs f₀ hf₀ v.right (MorphismProperty.Under.w v) g hg
    refine ⟨b', MorphismProperty.Under.homMk (g ≫ m) hm,
      MorphismProperty.Under.homMk p hp, ?_⟩
    change F.map (g ≫ m) = coprjPrecomp hs c b ≫ (r ≫ F.map f₀) ≫ F.map p
    rw [F.map_comp, hFg, Category.assoc, Category.assoc, Category.assoc, ← F.map_comp,
      ← F.map_comp, hpm]

end Restriction

/-- Let `W` have a left calculus of fractions and let `s : X ⟶ Y` be a morphism in `W`. Then `RF` is
defined at `X` if and only if it is defined at `Y`. In this case there is an isomorphism
`RF(X) ⟶ RF(Y)` that is compatible with the coprojections. -/
@[stacks 05SB "(1)"]
theorem Functor.exists_isRightDerivedValueAt_iff_and_isIso_of_mem
    (F : C ⥤ H) (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
    {X Y : C} {s : X ⟶ Y} (hs : W s) :
    ((∃ c, F.IsRightDerivedValueAt W X c) ↔ (∃ d, F.IsRightDerivedValueAt W Y d)) ∧
      ∀ {c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
        {d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F)},
        F.IsRightDerivedValueAt W X c → F.IsRightDerivedValueAt W Y d →
          ∃ φ : c.pt ⟶ d.pt,
            (∀ (a : W.Under ⊤ X) (b : W.Under ⊤ Y) (f : a.right ⟶ b.right),
              a.hom ≫ f = s ≫ b.hom → c.ι.app a ≫ φ = F.map f ≫ d.ι.app b) ∧ IsIso φ := by
  refine ⟨⟨fun ⟨_, hc⟩ ↦ ⟨_, isRightDerivedValueAt_restrictCocone hs F hc⟩,
    fun ⟨_, hd⟩ ↦ ⟨_, isRightDerivedValueAt_transportCocone hs F hd⟩⟩, ?_⟩
  intro c d hc hd
  obtain ⟨α, hα, hiso⟩ :=
    exists_isIso_comp_coprj F hc (isRightDerivedValueAt_transportCocone hs F hd)
  refine ⟨α, fun a b f hf ↦ ?_, hiso⟩
  change coprj c a ≫ α = F.map f ≫ coprj d b
  rw [hα a]
  exact transportι_eq s F d a b f hf

end CategoryTheory
