/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/Derived/Triangle/EssentiallyConstant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Triangulated.Opposite.Basic
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Preliminaries.Categories.EssentiallyConstant.Cofinal
import Preliminaries.Categories.EssentiallyConstant.IndObject
import Preliminaries.Categories.EssentiallyConstant.Transport
public import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.DerivedCategories.Morphisms
public import Preliminaries.Categories.Localization.Saturated.Defs
import Preliminaries.DerivedCategories.Localization.Pretriangulated
import Preliminaries.DerivedCategories.Localization.IndexCategory
import Preliminaries.DerivedCategories.Localization.Resolutions
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.Triangle.Values

/-!
# Essentially constant ind-objects and the values of a right derived functor

Let `F : C ⥤ H` be a functor and `W` a multiplicative system of `C`. The derived functor `RF` is
defined at `X` if the ind-object `s ↦ F(X')` over the morphisms `s : X ⟶ X'` of `W` is essentially
constant. This file changes the index, the index category and the object `X` in this condition.

## Main results

* `DerivedFunctorValues.isEssentiallyConstantWith_comp_final`,
  `DerivedFunctorValues.isEssentiallyConstantWith_of_comp_final`: restriction along a cofinal
  functor, in both directions.
* `DerivedFunctorValues.exists_isEssentiallyConstantWith_of_hom_factorization`: a diagram `M` is
  essentially constant with value `X` if `Hom(V, X) ⟶ colim Hom(V, M j)` is bijective for every `V`.
* `DerivedFunctorValues.exists_isRightDerivedValueAt_shift_iff`: `RF` is defined at `X` if and only
  if it is defined at `X⟦n⟧`.
* `DerivedFunctorValues.exists_iso_shift_of_isRightDerivedValueAt`: then `RF(X)⟦n⟧ ≅ RF(X⟦n⟧)`.
* `DerivedFunctorValues.exists_isEssentiallyConstantWith_at_index`,
  `DerivedFunctorValues.exists_isRightDerivedValueAt_of_mem`: a value of `RF` at one end of a
  morphism of `W` is a value at the other.

## References

* [Stacks Project, Tag 05SC](https://stacks.math.columbia.edu/tag/05SC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace DerivedFunctorValues

section Transport

open EssentiallyConstantInd

variable {A : Type*} [Category A] {B : Type*} [Category B] {I : Type*} [Category I]
  {J : Type*} [Category J]

/-- The value of an essentially constant ind-object can be replaced by an isomorphic object. -/
private lemma isEssentiallyConstantWith_extend {M : I ⥤ A} {t : Cocone M} {i : I}
    {r : t.pt ⟶ M.obj i} (h : IsEssentiallyConstantWith M t i r) {V : A} (e : t.pt ≅ V) :
    IsEssentiallyConstantWith M (t.extend e.hom) i (e.inv ≫ r) where
  retraction := by simp [reassoc_of% h.retraction]
  cofinal j := by
    obtain ⟨k, σ, τ, hk⟩ := h.cofinal j
    exact ⟨k, σ, τ, by simp [hk]⟩

/-- The retraction of an essentially constant ind-object, followed by a transition map out of its
index, is a section of the coprojection. -/
lemma comp_map_comp_ι_app {M : I ⥤ A} {t : Cocone M} {i : I} {r : t.pt ⟶ M.obj i}
    (h : IsEssentiallyConstantWith M t i r) {k : I} (σ : i ⟶ k) :
    (r ≫ M.map σ) ≫ t.ι.app k = 𝟙 t.pt := by
  rw [Category.assoc, t.w σ, h.retraction]

/-- For a filtered index category any index `i'`, with any section `r'` of its coprojection, can be
the index and the retraction of an essentially constant ind-object. -/
private lemma isEssentiallyConstantWith_changeIndex [IsFiltered I] {M : I ⥤ A} {t : Cocone M}
    {i : I} {r : t.pt ⟶ M.obj i} (h : IsEssentiallyConstantWith M t i r) {i' : I}
    {r' : t.pt ⟶ M.obj i'} (hr' : r' ≫ t.ι.app i' = 𝟙 t.pt) :
    IsEssentiallyConstantWith M t i' r' := by
  refine ⟨hr', fun j ↦ ?_⟩
  obtain ⟨k₁, σ₁, τ₁, h₁⟩ := h.cofinal j
  obtain ⟨k₂, σ₂, τ₂, h₂⟩ := h.cofinal i'
  have key : r' ≫ M.map τ₂ = r ≫ M.map σ₂ := by rw [h₂, reassoc_of% hr']
  obtain ⟨l, m₁, m₂, hl⟩ := IsFiltered.span σ₁ σ₂
  refine ⟨l, τ₂ ≫ m₂, τ₁ ≫ m₁, ?_⟩
  simp only [M.map_comp, h₁, Category.assoc, reassoc_of% key]
  simp only [← M.map_comp, hl]

/-- The restriction of an essentially constant ind-object along a cofinal functor `G` of filtered
categories is essentially constant, at any index `j₀` with a morphism `i₀ ⟶ G.obj j₀`. This is
[Stacks, Tag 0A1S] with the cocone and the retraction named. -/
lemma isEssentiallyConstantWith_comp_final [IsFiltered I] [IsFiltered J] {M : I ⥤ A}
    {t : Cocone M} {i₀ : I} {r : t.pt ⟶ M.obj i₀} (h : IsEssentiallyConstantWith M t i₀ r)
    (G : J ⥤ I) [G.Final] {j₀ : J} (τ₀ : i₀ ⟶ G.obj j₀) {r' : t.pt ⟶ (G ⋙ M).obj j₀}
    (hr' : r ≫ M.map τ₀ = r' := by rfl) :
    IsEssentiallyConstantWith (G ⋙ M) (t.whisker G) j₀ r' := by
  subst hr'
  constructor
  · exact comp_map_comp_ι_app h τ₀
  · intro j
    obtain ⟨kJ, vJ, uJ, hJ⟩ := h.cofinal (G.obj j)
    obtain ⟨c, u, v, z, hu, hv⟩ :=
      Functor.Final.exists_lift_cospan G τ₀ uJ vJ
    refine ⟨c, v, u, ?_⟩
    change M.map (G.map u) = t.ι.app (G.obj j) ≫ (r ≫ M.map τ₀) ≫ M.map (G.map v)
    rw [hu, M.map_comp, hJ, Category.assoc, Category.assoc, ← M.map_comp, ← hv, M.map_comp]
    simp only [Category.assoc]

/-- If the restriction of `M` along a cofinal functor `G` is essentially constant, so is `M`, with
the extended cocone and the same retraction. This is [Stacks, Tag 0A1S] with the cocone and the
retraction named. -/
lemma isEssentiallyConstantWith_of_comp_final (M : I ⥤ A) (G : J ⥤ I) [G.Final]
    {s : Cocone (G ⋙ M)} {j₀ : J} {r : s.pt ⟶ M.obj (G.obj j₀)}
    (h : IsEssentiallyConstantWith (G ⋙ M) s j₀ r) :
    IsEssentiallyConstantWith M (Functor.Final.extendCocone.obj s) (G.obj j₀) r := by
  constructor
  · change r ≫ M.map (Functor.Final.homToLift G (G.obj j₀)) ≫
        s.ι.app (Functor.Final.lift G (G.obj j₀)) = 𝟙 s.pt
    rw [Functor.Final.colimit_cocone_comp_aux s j₀]
    exact h.retraction
  · intro d
    obtain ⟨k, σ, τ, hστ⟩ := h.cofinal (Functor.Final.lift G d)
    refine ⟨G.obj k, G.map σ, Functor.Final.homToLift G d ≫ G.map τ, ?_⟩
    have h' : M.map (G.map τ) = s.ι.app (Functor.Final.lift G d) ≫ r ≫ M.map (G.map σ) := hστ
    rw [M.map_comp, h', Functor.Final.extendCocone_obj_ι_app' s (Functor.Final.homToLift G d)]
    exact (Category.assoc _ _ _).symm

/-- Let `M` be a diagram over a filtered category and `ρ : X ⟶ M.obj i₀`. If for every `V` the map
`Hom(V, X) ⟶ colim_j Hom(V, M j)` that `ρ` induces is surjective (`hsurj`) and injective (`hinj`),
then `M` is essentially constant with value `X` and retraction `ρ`. This is [Stacks, Tag 05PY, (4)]
for an index category of any size. -/
lemma exists_isEssentiallyConstantWith_of_hom_factorization [IsFiltered I] (M : I ⥤ A)
    {X : A} {i₀ : I} (ρ : X ⟶ M.obj i₀)
    (hsurj : ∀ (V : A) (j : I) (g : V ⟶ M.obj j),
      ∃ (k : I) (σ : i₀ ⟶ k) (τ : j ⟶ k) (h : V ⟶ X), g ≫ M.map τ = h ≫ ρ ≫ M.map σ)
    (hinj : ∀ (V : A) (h h' : V ⟶ X) (k : I) (σ σ' : i₀ ⟶ k),
      h ≫ ρ ≫ M.map σ = h' ≫ ρ ≫ M.map σ' → h = h') :
    ∃ ι : M ⟶ (Functor.const I).obj X, IsEssentiallyConstantWith M (Cocone.mk X ι) i₀ ρ := by
  choose K σ τ c hc using fun j : I ↦ hsurj (M.obj j) j (𝟙 _)
  simp only [Category.id_comp] at hc
  have key : ∀ (j : I) {l : I} (w : K j ⟶ l),
      c j ≫ ρ ≫ M.map (σ j ≫ w) = M.map (τ j ≫ w) := by
    intro j l w
    rw [Functor.map_comp, Functor.map_comp, hc j]
    simp only [Category.assoc]
  refine ⟨⟨c, ?_⟩, ?_, fun j ↦ ⟨K j, σ j, τ j, hc j⟩⟩
  · intro j j' φ
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
    set m := IsFiltered.leftToMax (K j) (K j') with hm
    set m' := IsFiltered.rightToMax (K j) (K j') with hm'
    set n := IsFiltered.coeqHom (τ j ≫ m) (φ ≫ τ j' ≫ m') with hn
    have hcoeq : τ j ≫ m ≫ n = φ ≫ τ j' ≫ m' ≫ n := by
      simpa only [Category.assoc] using
        IsFiltered.coeq_condition (τ j ≫ m) (φ ≫ τ j' ≫ m')
    refine hinj (M.obj j) _ _ _ (σ j' ≫ m' ≫ n) (σ j ≫ m ≫ n) ?_
    rw [Category.assoc, key j' (m' ≫ n), key j (m ≫ n), ← Functor.map_comp, ← hcoeq]
  · change ρ ≫ c i₀ = 𝟙 X
    refine hinj X _ _ (K i₀) (σ i₀) (τ i₀) ?_
    rw [Category.assoc, ← hc i₀, Category.id_comp]

/-- Let `M` be essentially constant with cocone `t` and retraction `r` at `i₀`, and let
`ψ k : t.pt ⟶ M.obj k` be `r` followed by the transition maps. Then every `g : V ⟶ M.obj j` factors
through some `ψ k` after a transition map. -/
lemma exists_factorization_of_pinned {M : I ⥤ A} {t : Cocone M} {i₀ : I}
    {r : t.pt ⟶ M.obj i₀} (h : IsEssentiallyConstantWith M t i₀ r) (ψ : ∀ k, t.pt ⟶ M.obj k)
    (hψ : ∀ {k : I} (σ : i₀ ⟶ k), r ≫ M.map σ = ψ k) {V : A} (j : I) (g : V ⟶ M.obj j) :
    ∃ (k : I) (τ : j ⟶ k) (h' : V ⟶ t.pt), g ≫ M.map τ = h' ≫ ψ k := by
  obtain ⟨k, σ, τ, hk⟩ := h.cofinal j
  exact ⟨k, τ, g ≫ t.ι.app j, by rw [hk, hψ σ, Category.assoc]⟩

end Transport

section IndexTransport

variable {C : Type u₁} [Category.{v₁} C] {H : Type u₂} [Category.{v₂} H]
  (F : C ⥤ H) (W : MorphismProperty C)

open EssentiallyConstantInd

/-- A value of `RF` at `X` is an essentially constant cocone on the ind-object at `X`. -/
private lemma exists_isEssentiallyConstantWith_of_isRightDerivedValueAt {X : C}
    {c : Cocone (indDiagram F W X)} (hc : F.IsRightDerivedValueAt W X c) :
    ∃ (s₀ : W.Under ⊤ X) (r : c.pt ⟶ (indDiagram F W X).obj s₀),
      IsEssentiallyConstantWith (indDiagram F W X) c s₀ r := by
  obtain ⟨s₀, r, hr, hcof⟩ := hc
  refine ⟨s₀, r, hr, fun j ↦ ?_⟩
  obtain ⟨t, u, v, huv⟩ := hcof j
  exact ⟨t, v, u, huv⟩

/-- An essentially constant cocone on the ind-object at `X` is a value of `RF` at `X`. -/
lemma isRightDerivedValueAt_of_isEssentiallyConstantWith {X : C}
    {c : Cocone (indDiagram F W X)} {s₀ : W.Under ⊤ X} {r : c.pt ⟶ (indDiagram F W X).obj s₀}
    (h : IsEssentiallyConstantWith (indDiagram F W X) c s₀ r) :
    F.IsRightDerivedValueAt W X c := by
  refine ⟨s₀, r, h.retraction, fun s ↦ ?_⟩
  obtain ⟨k, σ, τ, hk⟩ := h.cofinal s
  exact ⟨k, τ, σ, hk⟩

variable [W.RespectsIso]

/-- The functor `Y/W ⥤ X/W` that composes with an isomorphism `e : X ≅ Y`. -/
private def underPrecomp {X Y : C} (e : X ≅ Y) : W.Under ⊤ Y ⥤ W.Under ⊤ X where
  obj s := MorphismProperty.Under.mk ⊤ (e.hom ≫ s.hom)
    ((W.cancel_left_of_respectsIso e.hom s.hom).2 s.prop)
  map {s t} α := MorphismProperty.Under.homMk α.right
    ((Category.assoc e.hom s.hom α.right).trans
      (congrArg (fun z ↦ e.hom ≫ z) (MorphismProperty.Under.w α))) trivial
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The functor `underPrecomp W e` is full. -/
private lemma underPrecomp_full {X Y : C} (e : X ≅ Y) : (underPrecomp W e).Full where
  map_surjective {s t} β :=
    ⟨MorphismProperty.Under.homMk β.right (by
      exact (Iso.cancel_iso_hom_left e _ _).1
        ((Category.assoc e.hom s.hom β.right).symm.trans
          (MorphismProperty.Under.w β))) trivial, rfl⟩

/-- The functor `underPrecomp W e` is essentially surjective. -/
private lemma underPrecomp_essSurj {X Y : C} (e : X ≅ Y) : (underPrecomp W e).EssSurj where
  mem_essImage s := by
    have hs : W (e.inv ≫ s.hom) := (W.cancel_left_of_respectsIso e.inv s.hom).2 s.prop
    refine ⟨MorphismProperty.Under.mk ⊤ (e.inv ≫ s.hom) hs, ⟨?_⟩⟩
    refine MorphismProperty.Under.isoMk (Iso.refl _) ?_
    change (e.hom ≫ e.inv ≫ s.hom) ≫ 𝟙 _ = s.hom
    rw [Category.comp_id, ← Category.assoc, e.hom_inv_id, Category.id_comp]

/-- If `RF` is defined at `X` and `X ≅ Y`, then it is defined at `Y`. -/
private lemma exists_isRightDerivedValueAt_of_iso {X Y : C} (e : X ≅ Y)
    (h : ∃ c, F.IsRightDerivedValueAt W X c) : ∃ c, F.IsRightDerivedValueAt W Y c := by
  have := underPrecomp_full W e
  have := underPrecomp_essSurj W e
  obtain ⟨c, hc⟩ := h
  obtain ⟨s₀, r, h⟩ := exists_isEssentiallyConstantWith_of_isRightDerivedValueAt F W hc
  refine ⟨_, isRightDerivedValueAt_of_isEssentiallyConstantWith F W
    ((h.whisker_of_essSurj (underPrecomp W e)).precompose
      (NatIso.ofComponents (fun _ ↦ Iso.refl _)
        (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)))⟩

variable [HasShift C ℤ] [HasShift H ℤ] [W.IsCompatibleWithShift ℤ]

/-- The functor `X/W ⥤ (X⟦n⟧)/W` that shifts a morphism `s` to `s⟦n⟧`. -/
@[implicit_reducible]
def underShift (X : C) (n : ℤ) : W.Under ⊤ X ⥤ W.Under ⊤ (X⟦n⟧) where
  obj s := MorphismProperty.Under.mk ⊤ (s.hom⟦n⟧')
    ((MorphismProperty.IsCompatibleWithShift.iff W s.hom n).2 s.prop)
  map {s _t} α := MorphismProperty.Under.homMk (α.right⟦n⟧')
    (((shiftFunctor C n).map_comp s.hom α.right).symm.trans
      (congrArg (shiftFunctor C n).map (MorphismProperty.Under.w α))) trivial
  map_id _ := MorphismProperty.Under.Hom.ext ((shiftFunctor C n).map_id _)
  map_comp _ _ := MorphismProperty.Under.Hom.ext ((shiftFunctor C n).map_comp _ _)

omit [W.RespectsIso] in
/-- The functor `underShift W X n` is full. -/
lemma underShift_full (X : C) (n : ℤ) : (underShift W X n).Full where
  map_surjective {s _t} β := by
    have hw := MorphismProperty.Under.w β
    simp only [underShift, MorphismProperty.Under.mk_hom] at hw
    have hp := (shiftFunctor C n).map_preimage β.right
    refine ⟨MorphismProperty.Under.homMk ((shiftFunctor C n).preimage β.right) ?_ trivial, ?_⟩
    · apply (shiftFunctor C n).map_injective
      rwa [Functor.map_comp, hp]
    · exact MorphismProperty.Under.Hom.ext hp

/-- The functor `underShift W X n` is essentially surjective. -/
lemma underShift_essSurj (X : C) (n : ℤ) : (underShift W X n).EssSurj where
  mem_essImage t := by
    refine ⟨MorphismProperty.Under.mk ⊤
      ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).inv.app X ≫ t.hom⟦-n⟧')
      ((W.cancel_left_of_respectsIso _ _).2
        ((MorphismProperty.IsCompatibleWithShift.iff W t.hom (-n)).2 t.prop)), ⟨?_⟩⟩
    refine MorphismProperty.Under.isoMk
      ((shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)).app t.right) ?_
    change (((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).inv.app X ≫
        t.hom⟦-n⟧')⟦n⟧') ≫ _ = t.hom
    rw [Functor.map_comp, shift_shiftFunctorCompIsoId_add_neg_cancel_inv_app,
      Category.assoc]
    exact shiftFunctorCompIsoId_naturality_1 t.hom (-n) n (neg_add_cancel n)

variable [F.CommShift ℤ]

/-- The ind-object at `X⟦n⟧`, restricted along `s ↦ s⟦n⟧`, is the shift by `n` of the ind-object at
`X`. -/
def indDiagramShiftIso (X : C) (n : ℤ) :
    underShift W X n ⋙ indDiagram F W (X⟦n⟧) ≅ indDiagram F W X ⋙ shiftFunctor H n :=
  NatIso.ofComponents (fun s ↦ (F.commShiftIso n).app s.right)
    (fun {_s _t} α ↦ (F.commShiftIso n).hom.naturality α.right)

/-- If `RF` is defined at `X⟦n⟧`, then it is defined at `X`. -/
private lemma exists_isRightDerivedValueAt_of_shift (X : C) (n : ℤ)
    (h : ∃ c, F.IsRightDerivedValueAt W (X⟦n⟧) c) : ∃ c, F.IsRightDerivedValueAt W X c := by
  have := underShift_full W X n
  have := underShift_essSurj W X n
  obtain ⟨c, hc⟩ := h
  obtain ⟨s₀, r, h⟩ := exists_isEssentiallyConstantWith_of_isRightDerivedValueAt F W hc
  have γ : (indDiagram F W X ⋙ shiftFunctor H n) ⋙ shiftFunctor H (-n) ≅
      indDiagram F W X :=
    Functor.isoWhiskerLeft (indDiagram F W X)
      (shiftFunctorCompIsoId H n (-n) (add_neg_cancel n))
  exact ⟨_, isRightDerivedValueAt_of_isEssentiallyConstantWith F W
    ((((h.whisker_of_essSurj (underShift W X n)).precompose (indDiagramShiftIso F W X n).symm).map
      (shiftFunctor H (-n))).precompose γ.symm)⟩

/-- `RF` is defined at `X` if and only if it is defined at `X⟦n⟧`. This is [Stacks, Tag 05SU,
(1)]. -/
theorem exists_isRightDerivedValueAt_shift_iff (X : C) (n : ℤ) :
    (∃ c, F.IsRightDerivedValueAt W X c) ↔ ∃ c, F.IsRightDerivedValueAt W (X⟦n⟧) c := by
  refine ⟨fun h ↦ exists_isRightDerivedValueAt_of_shift F W (X⟦n⟧) (-n)
    (exists_isRightDerivedValueAt_of_iso F W
      ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).symm.app X) h),
    exists_isRightDerivedValueAt_of_shift F W X n⟩

/-- For values `c` of `RF` at `X` and `c₁` at `X⟦n⟧` there is an isomorphism `c.pt⟦n⟧ ≅ c₁.pt` that
is compatible with the coprojections at `s` and `s⟦n⟧`, for every `s` in `X/W`. This is the
isomorphism `RF(X)⟦n⟧ ≅ RF(X⟦n⟧)` of [Stacks, Tag 05SU, (1)]. -/
lemma exists_iso_shift_of_isRightDerivedValueAt (X : C) (n : ℤ)
    {c : Cocone (indDiagram F W X)} (hc : F.IsRightDerivedValueAt W X c)
    {c₁ : Cocone (indDiagram F W (X⟦n⟧))} (hc₁ : F.IsRightDerivedValueAt W (X⟦n⟧) c₁) :
    ∃ e : c.pt⟦n⟧ ≅ c₁.pt, ∀ s : W.Under ⊤ X,
      ((F.commShiftIso n).hom.app s.right ≫ (c.ι.app s)⟦n⟧') ≫ e.hom =
        c₁.ι.app ((underShift W X n).obj s) := by
  have := underShift_full W X n
  have := underShift_essSurj W X n
  obtain ⟨s₀, r, h₀⟩ := exists_isEssentiallyConstantWith_of_isRightDerivedValueAt F W hc
  obtain ⟨t₀, r₁, h₁⟩ := exists_isEssentiallyConstantWith_of_isRightDerivedValueAt F W hc₁
  have hQ₂ := (h₀.map (shiftFunctor H n)).precompose (indDiagramShiftIso F W X n)
  have hQ₁ := h₁.whisker_of_essSurj (underShift W X n)
  exact ⟨hQ₂.isColimit.coconePointUniqueUpToIso hQ₁.isColimit,
    fun s ↦ hQ₂.isColimit.comp_coconePointUniqueUpToIso_hom hQ₁.isColimit s⟩

end IndexTransport

section MoveValues

variable {C : Type u₁} [Category.{v₁} C] {H : Type u₂} [Category.{v₂} H]
  (F : C ⥤ H) (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]

open EssentiallyConstantInd

/-- Let `c` be a value of `RF` at `X`, let `s : X ⟶ X'` be in `W`, and let `α : c.pt ⟶ F.obj X'` be
a section of the coprojection at `s`. Then `c.pt` is a value of `RF` at `X'` with retraction `α` at
the identity of `X'`. See [Stacks, Tag 05SB]. -/
lemma exists_isEssentiallyConstantWith_at_index {X : C}
    {c : Cocone (indDiagram F W X)} (hc : F.IsRightDerivedValueAt W X c) (s : W.Under ⊤ X)
    (α : c.pt ⟶ F.obj s.right) (hα : α ≫ c.ι.app s = 𝟙 c.pt) :
    ∃ ι : indDiagram F W s.right ⟶ (Functor.const (W.Under ⊤ s.right)).obj c.pt,
      IsEssentiallyConstantWith (indDiagram F W s.right) (Cocone.mk c.pt ι)
        (idIndex W s.right) α := by
  have : IsFiltered (W.Under ⊤ s.right) :=
    W.isFiltered_under_of_hasLeftCalculusOfFractions s.right
  obtain ⟨hiff, hcomp⟩ := F.exists_isRightDerivedValueAt_iff_and_isIso_of_mem W
    (X := X) (Y := s.right) (s := (s.hom : X ⟶ s.right)) s.prop
  obtain ⟨d, hd⟩ := hiff.mp ⟨c, hc⟩
  obtain ⟨φ, hφ, hφiso⟩ := hcomp hc hd
  obtain ⟨t₀, r, h₀⟩ := exists_isEssentiallyConstantWith_of_isRightDerivedValueAt F W hd
  have hd0 : c.ι.app s ≫ φ = d.ι.app (idIndex W s.right) :=
    (hφ s (idIndex W s.right) (𝟙 s.right) rfl).trans
      ((congrArg (fun z ↦ z ≫ d.ι.app (idIndex W s.right)) (F.map_id s.right)).trans
        (Category.id_comp _))
  exact ⟨(d.extend (inv φ)).ι, isEssentiallyConstantWith_changeIndex
    (isEssentiallyConstantWith_extend h₀ (asIso φ).symm)
    (comp_comp_eq_id hα (IsIso.hom_inv_id φ) hd0)⟩

/-- Let `d` be a value of `RF` at `X'` and let `s : X ⟶ X'` be in `W`. Then `d.pt` is a value of
`RF` at `X`, with coprojection `F.map f ≫ d.ι.app b` at `a` for every square `a ≫ f = s ≫ b`. See
[Stacks, Tag 05SB]. -/
lemma exists_isRightDerivedValueAt_of_mem {X X' : C} {s : X ⟶ X'} (hs : W s)
    {d : Cocone (indDiagram F W X')} (hd : F.IsRightDerivedValueAt W X' d) :
    ∃ ι : indDiagram F W X ⟶ (Functor.const (W.Under ⊤ X)).obj d.pt,
      F.IsRightDerivedValueAt W X (Cocone.mk d.pt ι) ∧
      ∀ (a : W.Under ⊤ X) (b : W.Under ⊤ X') (f : a.right ⟶ b.right),
        a.hom ≫ f = s ≫ b.hom → ι.app a = F.map f ≫ d.ι.app b := by
  obtain ⟨hiff, hcomp⟩ := F.exists_isRightDerivedValueAt_iff_and_isIso_of_mem W hs
  obtain ⟨c, hc⟩ := hiff.mpr ⟨d, hd⟩
  obtain ⟨φ, hφ, hφiso⟩ := hcomp hc hd
  obtain ⟨s₀, r, h₀⟩ := exists_isEssentiallyConstantWith_of_isRightDerivedValueAt F W hc
  exact ⟨(c.extend φ).ι, isRightDerivedValueAt_of_isEssentiallyConstantWith F W
    (isEssentiallyConstantWith_extend h₀ (asIso φ)), fun a b f hf ↦ hφ a b f hf⟩

end MoveValues

end DerivedFunctorValues
