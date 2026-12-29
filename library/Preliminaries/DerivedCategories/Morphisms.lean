/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Morphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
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

section

@[expose] public section

end

end

section

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

variable {C : Type u₁} {H : Type u₂} [Category.{v₁} C] [Category.{v₂} H]

/-- Precomposition with a morphism `s : X ⟶ Y` of `W`, as a map from the objects of `Y/W` to
the objects of `X/W`. -/
private abbrev precompUnder {W : MorphismProperty C} [W.IsStableUnderComposition] {X Y : C}
    {s : X ⟶ Y} (hs : W s) (b : W.Under ⊤ Y) : W.Under ⊤ X :=
  MorphismProperty.Under.mk ⊤ (s ≫ b.hom) (W.comp_mem _ _ hs b.prop)

/-- The coprojection of a cocone on the ind-object at `X`, with its source written as
`F(a.right)`. -/
public abbrev coprj {W : MorphismProperty C} {X : C} {F : C ⥤ H}
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    (a : W.Under ⊤ X) : F.obj a.right ⟶ c.pt := c.ι.app a

/-- Cocone compatibility on the ind-object at `X`, in terms of morphisms of `C`. -/
public lemma map_comp_coprj {W : MorphismProperty C} {X : C} (F : C ⥤ H)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    {a a' : W.Under ⊤ X} (g : a.right ⟶ a'.right) (hg : a.hom ≫ g = a'.hom) :
    F.map g ≫ coprj c a' = coprj c a :=
  c.w (MorphismProperty.Under.homMk g hg)

/-- A morphism of `Y/W` is a morphism of `X/W` between the objects obtained from its source and
its target by precomposition with `s`. -/
private lemma precompUnder_w {W : MorphismProperty C} [W.IsStableUnderComposition] {X Y : C}
    {s : X ⟶ Y} (hs : W s) {b b' : W.Under ⊤ Y} (g : b.right ⟶ b'.right)
    (hg : b.hom ≫ g = b'.hom) : (precompUnder hs b).hom ≫ g = (precompUnder hs b').hom := by
  change (s ≫ b.hom) ≫ g = s ≫ b'.hom
  rw [Category.assoc, hg]

/-- The coprojection of a cocone on the ind-object at `X` at the object `s ≫ b.hom` of `X/W`
attached to `b : Y/W`, with its source written as `F(b.right)`. -/
private abbrev coprjPrecomp {W : MorphismProperty C} [W.IsStableUnderComposition] {X Y : C}
    {s : X ⟶ Y} (hs : W s) {F : C ⥤ H}
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    (b : W.Under ⊤ Y) : F.obj b.right ⟶ c.pt := coprj c (precompUnder hs b)

section
variable {W : MorphismProperty C} [W.IsStableUnderComposition] {X Y : C} {s : X ⟶ Y}

/-- Cocone compatibility on the ind-object at `X` along a morphism of `Y/W`. -/
private lemma map_comp_coprjPrecomp (hs : W s) (F : C ⥤ H)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    {b b' : W.Under ⊤ Y} (g : b.right ⟶ b'.right) (hg : b.hom ≫ g = b'.hom) :
    F.map g ≫ coprjPrecomp hs c b' = coprjPrecomp hs c b :=
  map_comp_coprj (a := precompUnder hs b) (a' := precompUnder hs b') F c g (precompUnder_w hs g hg)

/-- Cocone compatibility on the ind-object at `X` along a square `a.hom ≫ f = s ≫ b.hom`. -/
private lemma map_comp_coprjPrecomp_sq (hs : W s) (F : C ⥤ H)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F))
    (a : W.Under ⊤ X) (b : W.Under ⊤ Y) (f : a.right ⟶ b.right)
    (hf : a.hom ≫ f = s ≫ b.hom) : F.map f ≫ coprjPrecomp hs c b = coprj c a :=
  map_comp_coprj (a := a) (a' := precompUnder hs b) F c f hf

end

/-- **MS2**, first use: any `s : X ⟶ Y` and any `a : X/W` fit into a square
`a.hom ≫ f = s ≫ b.hom` with `b : Y/W`. -/
private lemma exists_under_sq {W : MorphismProperty C} [W.HasLeftCalculusOfFractions]
    {X Y : C} (s : X ⟶ Y) (a : W.Under ⊤ X) :
    ∃ (b : W.Under ⊤ Y) (f : a.right ⟶ b.right), a.hom ≫ f = s ≫ b.hom := by
  obtain ⟨ψ, hψ⟩ := (MorphismProperty.RightFraction.mk a.hom a.prop s).exists_leftFraction
  exact ⟨MorphismProperty.Under.mk ⊤ ψ.s ψ.hs, ψ.f, hψ.symm⟩

/-- **MS2**, second use: any two objects of `Y/W` admit a common target. -/
private lemma exists_under_common {W : MorphismProperty C} [W.HasLeftCalculusOfFractions]
    {Y : C} (b₁ b₂ : W.Under ⊤ Y) :
    ∃ (b : W.Under ⊤ Y) (g₁ : b₁.right ⟶ b.right) (g₂ : b₂.right ⟶ b.right),
      b₁.hom ≫ g₁ = b.hom ∧ b₂.hom ≫ g₂ = b.hom := by
  obtain ⟨ψ, hψ⟩ := (MorphismProperty.RightFraction.mk b₁.hom b₁.prop b₂.hom).exists_leftFraction
  exact ⟨MorphismProperty.Under.mk ⊤ (b₂.hom ≫ ψ.s) (W.comp_mem _ _ b₂.prop ψ.hs), ψ.f, ψ.s,
    hψ.symm, rfl⟩

/-- **MS3**: two morphisms into an object of `Y/W` that agree after precomposition with a
morphism of `W` agree after enlarging the object of `Y/W`. -/
private lemma exists_under_postcomp_eq {W : MorphismProperty C} [W.HasLeftCalculusOfFractions]
    {Y : C} (b : W.Under ⊤ Y) {Z Z' : C} (σ : Z' ⟶ Z) (hσ : W σ) (h₁ h₂ : Z ⟶ b.right)
    (h : σ ≫ h₁ = σ ≫ h₂) :
    ∃ (b' : W.Under ⊤ Y) (q : b.right ⟶ b'.right),
      b.hom ≫ q = b'.hom ∧ h₁ ≫ q = h₂ ≫ q := by
  obtain ⟨V, t, ht, hteq⟩ :=
    MorphismProperty.HasLeftCalculusOfFractions.ext h₁ h₂ σ hσ h
  exact ⟨MorphismProperty.Under.mk ⊤ (b.hom ≫ t) (W.comp_mem _ _ b.prop ht), t, rfl, hteq⟩

section Uniqueness

/-- The retraction data of a value of `RF` at `X` computes the canonical map to the vertex of an
arbitrary cocone on the ind-object at `X`. -/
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

/-- Two values of `RF` at `X` are isomorphic by a unique isomorphism compatible with the
coprojections; this is where the isomorphism asserted by Tag 05SB comes from. -/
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
  refine ⟨r ≫ coprj c' a₀, fun a => coprj_comp_retraction F hb₁ a,
    ⟨⟨r' ≫ coprj c a₀', ?_, ?_⟩⟩⟩
  · rwa [Category.assoc, coprj_comp_retraction (c := c') (c' := c) F hb₂ a₀]
  · rwa [Category.assoc, coprj_comp_retraction (c := c) (c' := c') F hb₁ a₀']

end Uniqueness

section Transport

variable {W : MorphismProperty C} [W.HasLeftCalculusOfFractions] {X Y : C}

/-- The transported coprojection does not depend on the chosen square. -/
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

/-- The coprojection at `a : X/W` of the cocone transported from a cocone on the ind-object
at `Y` along a morphism `s : X ⟶ Y`. -/
private noncomputable def transportι (s : X ⟶ Y) (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F))
    (a : W.Under ⊤ X) : F.obj a.right ⟶ d.pt :=
  F.map (exists_under_sq s a).choose_spec.choose ≫ coprj d (exists_under_sq s a).choose

private lemma transportι_eq (s : X ⟶ Y) (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F))
    (a : W.Under ⊤ X) (b : W.Under ⊤ Y) (f : a.right ⟶ b.right)
    (hf : a.hom ≫ f = s ≫ b.hom) : transportι s F d a = F.map f ≫ coprj d b :=
  map_comp_coprj_eq F d _ f (exists_under_sq s a).choose_spec.choose_spec hf

/-- At an object of `X/W` of the form `s ≫ b.hom`, for `b : Y/W`, the transported coprojection
is the coprojection at `b`. -/
private lemma transportι_precompUnder {s : X ⟶ Y} (hs : W s) (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F))
    (b : W.Under ⊤ Y) : transportι s F d (precompUnder hs b) = coprj d b := by
  have h : transportι s F d (precompUnder hs b) = F.map (𝟙 b.right) ≫ coprj d b :=
    transportι_eq s F d (precompUnder hs b) b (𝟙 b.right) (Category.comp_id _)
  rw [h, F.map_id, Category.id_comp]

/-- The cocone on the ind-object at `X` transported from a cocone on the ind-object at `Y`. -/
private noncomputable def transportCocone (s : X ⟶ Y) (F : C ⥤ H)
    (d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F)) :
    Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F) where
  pt := d.pt
  ι :=
    { app := transportι s F d
      naturality := fun a a' u => by
        obtain ⟨b, f, hf⟩ := exists_under_sq s a'
        have h1 : transportι s F d a' = F.map f ≫ coprj d b := transportι_eq s F d a' b f hf
        have h2 : transportι s F d a = F.map (u.right ≫ f) ≫ coprj d b :=
          transportι_eq s F d a b (u.right ≫ f) (by
            rw [← Category.assoc, MorphismProperty.Under.w, hf])
        change F.map u.right ≫ transportι s F d a' = transportι s F d a ≫ 𝟙 d.pt
        rw [h1, h2]
        simp }

/-- A value of `RF` at `Y` transports to a value of `RF` at `X` along a morphism of `W`. -/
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

/-- The cocone on the ind-object at `Y` obtained by restricting a cocone on the ind-object
at `X` along precomposition with `s`. -/
private def restrictCocone (hs : W s) (F : C ⥤ H)
    (c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)) :
    Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F) where
  pt := c.pt
  ι :=
    { app := fun b => coprjPrecomp hs c b
      naturality := fun b b' p => by
        have h : F.map p.right ≫ coprjPrecomp hs c b' = coprjPrecomp hs c b :=
          map_comp_coprjPrecomp hs F c p.right (MorphismProperty.Under.w p)
        change F.map p.right ≫ coprjPrecomp hs c b' = coprjPrecomp hs c b ≫ 𝟙 c.pt
        simpa using h }

/-- A value of `RF` at `X` restricts to a value of `RF` at `Y`. -/
private lemma isRightDerivedValueAt_restrictCocone (hs : W s) (F : C ⥤ H)
    {c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
    (hc : F.IsRightDerivedValueAt W X c) :
    F.IsRightDerivedValueAt W Y (restrictCocone hs F c) := by
  obtain ⟨a₀, r, hr, hb⟩ := hc
  have hr' : r ≫ coprj c a₀ = 𝟙 c.pt := hr
  have hb' : ∀ a : W.Under ⊤ X, ∃ (t : W.Under ⊤ X) (u : a ⟶ t) (v : a₀ ⟶ t),
    F.map u.right = coprj c a ≫ r ≫ F.map v.right := hb
  obtain ⟨b₀, f₀, hf₀⟩ := exists_under_sq s a₀
  refine ⟨b₀, r ≫ F.map f₀, ?_, ?_⟩
  · have h : F.map f₀ ≫ coprjPrecomp hs c b₀ = coprj c a₀ :=
      map_comp_coprjPrecomp_sq hs F c a₀ b₀ f₀ hf₀
    change (r ≫ F.map f₀) ≫ coprjPrecomp hs c b₀ = 𝟙 c.pt
    rwa [Category.assoc, h]
  · intro b
    obtain ⟨t, u, v, huv⟩ := hb' (precompUnder hs b)
    obtain ⟨g, hut, hg⟩ : ∃ g : b.right ⟶ t.right, (s ≫ b.hom) ≫ g = t.hom ∧
        F.map g = coprjPrecomp hs c b ≫ r ≫ F.map v.right :=
      ⟨u.right, MorphismProperty.Under.w u, huv⟩
    obtain ⟨b₁, w, hw⟩ := exists_under_sq s t
    obtain ⟨b₂, p₀, p₁, hp₀, hp₁⟩ := exists_under_common b₀ b₁
    have hvt : a₀.hom ≫ v.right = t.hom := MorphismProperty.Under.w v
    simp only [Category.assoc] at hut
    have hA : s ≫ b.hom ≫ g ≫ w ≫ p₁ = s ≫ b₂.hom := by
      rw [reassoc_of% hut, reassoc_of% hw, hp₁]
    have hB : a₀.hom ≫ v.right ≫ w ≫ p₁ = s ≫ b₂.hom := by
      rw [reassoc_of% hvt, reassoc_of% hw, hp₁]
    have hC : a₀.hom ≫ f₀ ≫ p₀ = s ≫ b₂.hom := by
      rw [← Category.assoc, hf₀, Category.assoc, hp₀]
    obtain ⟨b₃, q₁, hq₁, e₁⟩ :=
      exists_under_postcomp_eq b₂ s hs (b.hom ≫ g ≫ w ≫ p₁) b₂.hom hA
    obtain ⟨b₄, q₂, hq₂, e₂⟩ :=
      exists_under_postcomp_eq b₃ a₀.hom a₀.prop ((f₀ ≫ p₀) ≫ q₁) ((v.right ≫ w ≫ p₁) ≫ q₁)
        (by simp only [Category.assoc, reassoc_of% hC, reassoc_of% hB])
    have hfin : ∀ {x : W.Under ⊤ Y} (m : x.right ⟶ b₂.right),
        (x.hom ≫ m) ≫ q₁ = b₂.hom ≫ q₁ → x.hom ≫ m ≫ q₁ ≫ q₂ = b₄.hom := fun m h => by
      rw [← Category.assoc, ← Category.assoc, h, hq₁, hq₂]
    have hU : b.hom ≫ (g ≫ w ≫ p₁) ≫ q₁ ≫ q₂ = b₄.hom := hfin _ e₁
    have hV : b₀.hom ≫ p₀ ≫ q₁ ≫ q₂ = b₄.hom := hfin _ (by rw [hp₀])
    refine ⟨b₄, MorphismProperty.Under.homMk ((g ≫ w ≫ p₁) ≫ q₁ ≫ q₂) hU,
      MorphismProperty.Under.homMk (p₀ ≫ q₁ ≫ q₂) hV, ?_⟩
    have step : F.map (f₀ ≫ p₀ ≫ q₁ ≫ q₂) = F.map (v.right ≫ w ≫ p₁ ≫ q₁ ≫ q₂) := by
      congr 1
      calc f₀ ≫ p₀ ≫ q₁ ≫ q₂ = ((f₀ ≫ p₀) ≫ q₁) ≫ q₂ := by simp
        _ = ((v.right ≫ w ≫ p₁) ≫ q₁) ≫ q₂ := e₂
        _ = v.right ≫ w ≫ p₁ ≫ q₁ ≫ q₂ := by simp
    change F.map ((g ≫ w ≫ p₁) ≫ q₁ ≫ q₂)
        = coprjPrecomp hs c b ≫ (r ≫ F.map f₀) ≫ F.map (p₀ ≫ q₁ ≫ q₂)
    calc F.map ((g ≫ w ≫ p₁) ≫ q₁ ≫ q₂)
        = F.map g ≫ F.map ((w ≫ p₁) ≫ q₁ ≫ q₂) := by
          rw [← F.map_comp]; congr 1; simp
      _ = (coprjPrecomp hs c b ≫ r ≫ F.map v.right)
            ≫ F.map ((w ≫ p₁) ≫ q₁ ≫ q₂) := by rw [hg]
      _ = coprjPrecomp hs c b ≫ r ≫ F.map (v.right ≫ w ≫ p₁ ≫ q₁ ≫ q₂) := by simp
      _ = coprjPrecomp hs c b ≫ r ≫ F.map (f₀ ≫ p₀ ≫ q₁ ≫ q₂) := by rw [step]
      _ = coprjPrecomp hs c b ≫ (r ≫ F.map f₀) ≫ F.map (p₀ ≫ q₁ ≫ q₂) := by simp

end Restriction

/-- **Stacks 05SB**(1). Let `F : C ⥤ H` be a functor, `W` a class of morphisms of
`C` with left calculus of fractions and `s : X ⟶ Y` a morphism in `W`. Then:

* the right derived functor of `F` is defined at `X` if and only if it is defined
  at `Y`, definedness being essential constancy of the ind-object on `X/W` as in
  Stacks 05S9;
* if `c` is a value of `RF` at `X` and `d` is a value of `RF` at `Y`, there is a
  morphism `φ : RF(X) ⟶ RF(Y)` compatible with the coprojections of `c` and `d`
  along every square `a.hom ≫ f = s ≫ b.hom` — that is, the map `RF(s)` of Stacks
  05SA — and `φ` is an isomorphism.

Item (2) of the source, for the left derived functor, is
`Functor.exists_isLeftDerivedValueAt_iff_and_isIso_of_mem`. -/
@[stacks 05SB "(1)"]
public theorem Functor.exists_isRightDerivedValueAt_iff_and_isIso_of_mem
    (F : C ⥤ H) (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
    {X Y : C} {s : X ⟶ Y} (hs : W s) :
    ((∃ c, F.IsRightDerivedValueAt W X c) ↔ (∃ d, F.IsRightDerivedValueAt W Y d)) ∧
      ∀ {c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ F)}
        {d : Cocone (MorphismProperty.Under.forget W ⊤ Y ⋙ Under.forget Y ⋙ F)},
        F.IsRightDerivedValueAt W X c → F.IsRightDerivedValueAt W Y d →
          ∃ φ : c.pt ⟶ d.pt,
            (∀ (a : W.Under ⊤ X) (b : W.Under ⊤ Y) (f : a.right ⟶ b.right),
              a.hom ≫ f = s ≫ b.hom → c.ι.app a ≫ φ = F.map f ≫ d.ι.app b) ∧ IsIso φ := by
  refine ⟨⟨fun ⟨_, hc⟩ => ⟨_, isRightDerivedValueAt_restrictCocone hs F hc⟩,
    fun ⟨_, hd⟩ => ⟨_, isRightDerivedValueAt_transportCocone hs F hd⟩⟩, ?_⟩
  intro c d hc hd
  obtain ⟨α, hα, hiso⟩ :=
    exists_isIso_comp_coprj F hc (isRightDerivedValueAt_transportCocone hs F hd)
  refine ⟨α, fun a b f hf => ?_, hiso⟩
  change coprj c a ≫ α = F.map f ≫ coprj d b
  rw [hα a]
  exact transportι_eq s F d a b f hf

end CategoryTheory

end

end

section

@[expose] public section

end

end
