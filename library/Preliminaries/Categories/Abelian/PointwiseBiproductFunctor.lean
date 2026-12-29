/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/PointwiseBiproductFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts

/-!
# The pointwise biproduct of two functors, and short complexes of biproduct shape

For two endofunctors `A` and `B` of an abelian category `C` we form the functor
`F ↦ A F ⊞ B F` and show that it is additive and exact as soon as `A` and `B` are.

We also record two cases of a Mayer--Vietoris shaped short complex `L ⟶ A ⊞ B ⟶ N`, with maps
`(a, -b)` and `(c, d)` for a commuting square `a ≫ c = b ≫ d`, which are short exact for formal
reasons: it suffices that one of the two maps out of the biproduct and the opposite map into it
be invertible.

## Main definitions

* `CategoryTheory.Functor.pointwiseBiprod`: the functor `F ↦ A F ⊞ B F`.

## Main results

* `CategoryTheory.Functor.pointwiseBiprod_preservesFiniteLimits` and
  `CategoryTheory.Functor.pointwiseBiprod_preservesFiniteColimits`: the pointwise biproduct of
  two exact functors is exact.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A biproduct of two short exact sequences is short exact. -/
theorem shortExact_biprod_map {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    {f₁ : X₁ ⟶ X₂} {g₁ : X₂ ⟶ X₃} {w₁ : f₁ ≫ g₁ = 0}
    {f₂ : Y₁ ⟶ Y₂} {g₂ : Y₂ ⟶ Y₃} {w₂ : f₂ ≫ g₂ = 0}
    (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact) :
    (ShortComplex.mk (biprod.map f₁ f₂) (biprod.map g₁ g₂)
      (by refine biprod.hom_ext _ _ ?_ ?_ <;> simp [w₁, w₂])).ShortExact := by
  have _ := h₁.mono_f
  have _ := h₂.mono_f
  have _ := h₁.epi_g
  have _ := h₂.epi_g
  refine { exact := ?_, mono_f := biprod.map_mono _ _, epi_g := biprod.map_epi _ _ }
  refine ((ShortComplex.exact_and_mono_f_iff_f_is_kernel _).2 ⟨?_⟩).1
  refine KernelFork.IsLimit.ofι _ _
    (fun {T} s hs ↦ biprod.lift
      (h₁.exact.lift (s ≫ biprod.fst) (by simpa using hs =≫ (biprod.fst : X₃ ⊞ Y₃ ⟶ X₃)))
      (h₂.exact.lift (s ≫ biprod.snd) (by simpa using hs =≫ (biprod.snd : X₃ ⊞ Y₃ ⟶ Y₃))))
    (fun {T} s hs ↦ ?_) (fun {T} s hs m hm ↦ ?_)
  · refine biprod.hom_ext _ _ ?_ ?_
    · simpa using h₁.exact.lift_f (s ≫ biprod.fst) _
    · simpa using h₂.exact.lift_f (s ≫ biprod.snd) _
  · refine biprod.hom_ext _ _ ?_ ?_
    · rw [biprod.lift_fst]
      refine (cancel_mono f₁).1 ?_
      rw [h₁.exact.lift_f]
      simpa using hm =≫ (biprod.fst : X₂ ⊞ Y₂ ⟶ X₂)
    · rw [biprod.lift_snd]
      refine (cancel_mono f₂).1 ?_
      rw [h₂.exact.lift_f]
      simpa using hm =≫ (biprod.snd : X₂ ⊞ Y₂ ⟶ Y₂)

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] (A B : C ⥤ C)

/-- The pointwise biproduct `F ↦ A F ⊞ B F` of two endofunctors of a category with binary
biproducts. -/
@[simps]
def pointwiseBiprod : C ⥤ C where
  obj F := A.obj F ⊞ B.obj F
  map φ := biprod.map (A.map φ) (B.map φ)
  map_id F := by ext <;> simp
  map_comp φ ψ := by ext <;> simp

/-- The transformation into a pointwise biproduct determined by its two components. -/
@[simps]
def pointwiseBiprod.lift {E : C ⥤ C} (τ : E ⟶ A) (σ : E ⟶ B) : E ⟶ pointwiseBiprod A B where
  app F := biprod.lift (τ.app F) (σ.app F)
  naturality F G φ := by
    change E.map φ ≫ biprod.lift (τ.app G) (σ.app G) =
      biprod.lift (τ.app F) (σ.app F) ≫ biprod.map (A.map φ) (B.map φ)
    refine biprod.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
      exact τ.naturality φ
    · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc]
      exact σ.naturality φ

/-- The transformation out of a pointwise biproduct determined by its two components. -/
@[simps]
def pointwiseBiprod.desc {E : C ⥤ C} (τ : A ⟶ E) (σ : B ⟶ E) : pointwiseBiprod A B ⟶ E where
  app F := biprod.desc (τ.app F) (σ.app F)
  naturality F G φ := by
    change biprod.map (A.map φ) (B.map φ) ≫ biprod.desc (τ.app G) (σ.app G) =
      biprod.desc (τ.app F) (σ.app F) ≫ E.map φ
    refine biprod.hom_ext' _ _ ?_ ?_
    · simp only [biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.inl_desc]
      exact τ.naturality φ
    · simp only [biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.inr_desc]
      exact σ.naturality φ

variable [A.Additive] [B.Additive]

/-- The pointwise biproduct of two additive functors is additive. -/
instance pointwiseBiprod_additive : (pointwiseBiprod A B).Additive where
  map_add {X Y} φ ψ := by
    change biprod.map (A.map (φ + ψ)) (B.map (φ + ψ)) =
      biprod.map (A.map φ) (B.map φ) + biprod.map (A.map ψ) (B.map ψ)
    rw [A.map_add, B.map_add]
    refine biprod.hom_ext _ _ ?_ ?_ <;>
      simp [Preadditive.add_comp, Preadditive.comp_add]

variable [PreservesFiniteLimits A] [PreservesFiniteColimits A]
  [PreservesFiniteLimits B] [PreservesFiniteColimits B]

/-- The pointwise biproduct of two exact functors takes a short exact sequence to a short exact
sequence. -/
theorem shortExact_map_pointwiseBiprod (S : ShortComplex C) (hS : S.ShortExact) :
    (S.map (pointwiseBiprod A B)).ShortExact := by
  have hA := hS.map_of_exact A
  have hB := hS.map_of_exact B
  exact ShortComplex.shortExact_biprod_map
    (f₁ := A.map S.f) (g₁ := A.map S.g) (w₁ := (S.map A).zero)
    (f₂ := B.map S.f) (g₂ := B.map S.g) (w₂ := (S.map B).zero) hA hB

/-- The pointwise biproduct of two exact functors preserves finite limits. -/
instance pointwiseBiprod_preservesFiniteLimits :
    PreservesFiniteLimits (pointwiseBiprod A B) :=
  (preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS ↦
    have h := shortExact_map_pointwiseBiprod A B S hS
    ⟨h.exact, h.mono_f⟩

/-- The pointwise biproduct of two exact functors preserves finite colimits. -/
instance pointwiseBiprod_preservesFiniteColimits :
    PreservesFiniteColimits (pointwiseBiprod A B) := by
  refine ((preservesFiniteColimits_tfae (pointwiseBiprod A B)).out 4 1).2 fun S hS ↦ ?_
  have h := shortExact_map_pointwiseBiprod A B S hS
  exact ⟨h.exact, h.epi_g⟩

end CategoryTheory.Functor

end
