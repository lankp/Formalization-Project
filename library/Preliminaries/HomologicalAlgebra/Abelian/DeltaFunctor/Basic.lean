/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Abelian/DeltaFunctor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomological `δ`-functors

## Main definitions

* `CategoryTheory.DeltaFunctor`: the category of cohomological `δ`-functors from `A` to `B`.
* `CategoryTheory.DeltaFunctor.IsUniversal`: universal `δ`-functors.

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 010R](https://stacks.math.columbia.edu/tag/010R)
* [Stacks Project, Tag 010S](https://stacks.math.columbia.edu/tag/010S)
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory

open Limits

variable (A : Type u) [Category.{v} A] (B : Type u') [Category.{v'} B]

/-- A cohomological `δ`-functor from `A` to `B`: additive functors `Fⁿ : A ⥤ B` for `n ≥ 0` and,
for every short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of `A`, natural connecting morphisms
`δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` such that `0 ⟶ F⁰(X₁) ⟶ F⁰(X₂) ⟶ F⁰(X₃) ⟶ F¹(X₁) ⟶ ⋯` is exact. -/
@[stacks 010Q "cohomological δ-functor: additive `Fⁿ`, long exact sequence, natural `δ`",
  sga "7 VII 3.7.5"]
structure DeltaFunctor [Preadditive A] [Preadditive B] where
  /-- The functors `Fⁿ`, `n ≥ 0`. -/
  functor : ℕ → A ⥤ B
  /-- Each `Fⁿ` is additive. -/
  [additive : ∀ n, (functor n).Additive]
  /-- The connecting morphism `δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` of a short exact sequence
  `0 → X₁ → X₂ → X₃ → 0`. -/
  δ : ∀ {S : ShortComplex A}, S.ShortExact → ∀ n : ℕ,
    (functor n).obj S.X₃ ⟶ (functor (n + 1)).obj S.X₁
  /-- `Fⁿ(X₂) → Fⁿ(X₃) → Fⁿ⁺¹(X₁)` composes to zero. -/
  map_g_δ : ∀ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ), (functor n).map S.g ≫ δ hS n = 0
  /-- `Fⁿ(X₃) → Fⁿ⁺¹(X₁) → Fⁿ⁺¹(X₂)` composes to zero. -/
  δ_map_f : ∀ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ),
    δ hS n ≫ (functor (n + 1)).map S.f = 0
  /-- `0 → F⁰(X₁) → F⁰(X₂)` is exact: `F⁰` preserves the monomorphism of a short exact
  sequence. -/
  mono_map_f : ∀ {S : ShortComplex A}, S.ShortExact → Mono ((functor 0).map S.f)
  /-- `Fⁿ(X₁) → Fⁿ(X₂) → Fⁿ(X₃)` is exact. -/
  exact_map : ∀ {S : ShortComplex A}, S.ShortExact → ∀ n : ℕ, (S.map (functor n)).Exact
  /-- `Fⁿ(X₂) → Fⁿ(X₃) → Fⁿ⁺¹(X₁)` is exact. -/
  exact_δ₁ : ∀ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ),
    (ShortComplex.mk ((functor n).map S.g) (δ hS n) (map_g_δ hS n)).Exact
  /-- `Fⁿ(X₃) → Fⁿ⁺¹(X₁) → Fⁿ⁺¹(X₂)` is exact. -/
  exact_δ₂ : ∀ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ),
    (ShortComplex.mk (δ hS n) ((functor (n + 1)).map S.f) (δ_map_f hS n)).Exact
  /-- `δ` is natural in the short exact sequence: for a morphism `φ` of short exact sequences,
  `Fⁿ(φ₃) ≫ δ = δ ≫ Fⁿ⁺¹(φ₁)`. -/
  δ_naturality : ∀ {S T : ShortComplex A} (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T)
    (n : ℕ), (functor n).map φ.τ₃ ≫ δ hT n = δ hS n ≫ (functor (n + 1)).map φ.τ₁

namespace DeltaFunctor

variable {A B}

attribute [instance] additive

attribute [reassoc] map_g_δ δ_map_f

attribute [reassoc] δ_naturality

variable [Preadditive A] [Preadditive B] (F : DeltaFunctor A B)

/-- The composition `Fⁿ(X₁) ⟶ Fⁿ(X₂) ⟶ Fⁿ(X₃)` is zero. -/
@[reassoc (attr := simp)]
lemma map_f_comp_map_g {S : ShortComplex A} (n : ℕ) :
    (F.functor n).map S.f ≫ (F.functor n).map S.g = 0 := by
  rw [← Functor.map_comp, S.zero, Functor.map_zero]

/-- The short complex `Fⁿ(X₂) ⟶ Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)`. Reducible, so that its maps are seen by `rw`. -/
abbrev scδ₁ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) : ShortComplex B :=
  ShortComplex.mk ((F.functor n).map S.g) (F.δ hS n) (F.map_g_δ hS n)

/-- The short complex `Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁) ⟶ Fⁿ⁺¹(X₂)`. Reducible, so that its maps are seen by
`rw`. -/
abbrev scδ₂ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) : ShortComplex B :=
  ShortComplex.mk (F.δ hS n) ((F.functor (n + 1)).map S.f) (F.δ_map_f hS n)

/-- The short complex `Fⁿ(X₂) ⟶ Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` is exact. -/
lemma scδ₁_exact {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) : (F.scδ₁ hS n).Exact :=
  F.exact_δ₁ hS n

/-- The short complex `Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁) ⟶ Fⁿ⁺¹(X₂)` is exact. -/
lemma scδ₂_exact {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) : (F.scδ₂ hS n).Exact :=
  F.exact_δ₂ hS n

/-- If `Fⁿ⁺¹(X₁) ⟶ Fⁿ⁺¹(X₂)` is zero, then `δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` is an epimorphism. -/
lemma epi_δ_of_map_f_eq_zero {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ)
    (h : (F.functor (n + 1)).map S.f = 0) : Epi (F.δ hS n) :=
  (F.exact_δ₂ hS n).epi_f h

/-- If `Fⁿ(X₂) ⟶ Fⁿ(X₃)` is zero, then `δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` is a monomorphism. -/
lemma mono_δ_of_map_g_eq_zero {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ)
    (h : (F.functor n).map S.g = 0) : Mono (F.δ hS n) :=
  (F.exact_δ₁ hS n).mono_g h

/-- If `Fⁿ⁺¹(X₁) ⟶ Fⁿ⁺¹(X₂)` is zero, then `δ : Fⁿ(X₃) ⟶ Fⁿ⁺¹(X₁)` is a cokernel of
`Fⁿ(X₂) ⟶ Fⁿ(X₃)`. -/
noncomputable def δIsCokernel [Balanced B] {S : ShortComplex A}
    (hS : S.ShortExact) (n : ℕ) (h : (F.functor (n + 1)).map S.f = 0) :
    IsColimit (CokernelCofork.ofπ (F.δ hS n) (F.map_g_δ hS n)) :=
  haveI := F.epi_δ_of_map_f_eq_zero hS n h
  (F.exact_δ₁ hS n).gIsCokernel

section Hom

variable {F} {G : DeltaFunctor A B}

/-- A morphism of `δ`-functors `F ⟶ G`: natural transformations `tⁿ : Fⁿ ⟶ Gⁿ` that commute with
the connecting morphisms. -/
@[stacks 010R "morphism of δ-functors: `tⁿ : Fⁿ ⟶ Gⁿ` commuting with the `δ`", ext]
structure Hom (F G : DeltaFunctor A B) where
  /-- The components `tⁿ : Fⁿ ⟶ Gⁿ`. -/
  app : ∀ n : ℕ, F.functor n ⟶ G.functor n
  /-- Compatibility with the connecting morphisms: `tⁿ(X₃) ≫ δ_G = δ_F ≫ tⁿ⁺¹(X₁)`. -/
  comm : ∀ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ),
    (app n).app S.X₃ ≫ G.δ hS n = F.δ hS n ≫ (app (n + 1)).app S.X₁ := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- The category of `δ`-functors from `A` to `B`. -/
@[simps id_app comp_app]
instance : Category (DeltaFunctor A B) where
  Hom := Hom
  id F := { app := fun _ ↦ 𝟙 _ }
  comp η γ := { app := fun n ↦ η.app n ≫ γ.app n }

/-- Two morphisms of `δ`-functors are equal if all their components are. -/
@[ext]
lemma hom_ext {η γ : F ⟶ G} (h : ∀ n, η.app n = γ.app n) : η = γ :=
  Hom.ext (funext h)

end Hom

/-- A `δ`-functor `F` is universal if every natural transformation `F⁰ ⟶ G⁰` extends uniquely to a
morphism of `δ`-functors `F ⟶ G`. -/
@[stacks 010S "universal δ-functor: every `t : F⁰ ⟶ G⁰` extends uniquely to `F ⟶ G`"]
class IsUniversal (F : DeltaFunctor A B) : Prop where
  /-- Existence and uniqueness of the extension of `t : F⁰ ⟶ G⁰`. -/
  existsUnique (G : DeltaFunctor A B) (t : F.functor 0 ⟶ G.functor 0) : ∃! η : F ⟶ G, η.app 0 = t

namespace IsUniversal

variable [F.IsUniversal] {G : DeltaFunctor A B}

/-- The morphism of `δ`-functors from a universal `F` that extends `t : F⁰ ⟶ G⁰`. -/
noncomputable def lift (t : F.functor 0 ⟶ G.functor 0) : F ⟶ G :=
  (IsUniversal.existsUnique G t).choose

/-- The component of `lift F t` in degree `0` is `t`. -/
@[simp]
lemma lift_app_zero (t : F.functor 0 ⟶ G.functor 0) : (lift F t).app 0 = t :=
  (IsUniversal.existsUnique G t).choose_spec.1

/-- Two morphisms from a universal `δ`-functor are equal if their components in degree `0` are. -/
lemma hom_ext_zero {η γ : F ⟶ G} (h : η.app 0 = γ.app 0) : η = γ := by
  obtain ⟨_, _, hu⟩ := IsUniversal.existsUnique G (η.app 0)
  exact (hu η rfl).trans (hu γ h.symm).symm

end IsUniversal

end DeltaFunctor

end CategoryTheory
