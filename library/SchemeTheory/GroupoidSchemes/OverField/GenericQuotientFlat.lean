/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/GenericQuotientFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
/-
Copyright (c) 2026 AxiomMath. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SchemeTheory.Varieties.Varieties.FunctionFieldEquivalence.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed
public import SchemeTheory.Varieties.Geometrically.ReducedProduct
public import SchemeTheory.Varieties.Pullback.StalkTensor
public import SchemeTheory.GroupoidSchemes.OverField.IdentityComponent
public import Preliminaries.CommutativeAlgebra.LocalRing.CounitalComulReduced
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Open.OverField
public import SchemeTheory.GroupoidSchemes.OverField.Multiplication
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flatness of a rational quotient map of a group scheme, by translation

Let `G` be a group scheme over a field `k`, let `π : V ⟶ X` be a morphism from an open `V` of
`G` to a `k`-scheme `X`, and suppose that left translation descends along `π` to a rational map
`F : G × X ⇢ X`, that is `F (a, π b) = π (a b)` on an open `D''` of `G × G`.  Then `π` is flat at
`v = w₁ w₂` as soon as `id × π` is flat at `w = (w₁, w₂) ∈ D''` and injective on local rings at
`(w₁, w₁ w₂)`, provided `(w₁⁻¹, w₁ w₂) ∈ D''` as well (`flatAt_of_translation`).

When `G` and `X` are integral, `k` is algebraically closed and `π` is dominant, `π` is flat at
every point of `μ (D'' ∩ (w ↦ (w₁⁻¹, w₁ w₂))⁻¹ D'')` (`flatAt_of_rationalAction`), which is a
nonempty open of `V` when `D''` is nonempty.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.GenericQuotientFlat

/-! ### The shearing maps of a group scheme -/

section Shear

open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]

/-- The multiplication of `G` is the product of the two projections `G × G ⟶ G`. -/
lemma mu_eq_fst_mul_snd : μ[G] = fst G G * snd G G := by
  rw [Hom.mul_def, lift_fst_snd, Category.id_comp]

/-- `(a, b) ↦ (a, a b)`. -/
noncomputable abbrev shearO : G ⊗ G ⟶ G ⊗ G := lift (fst G G) μ[G]

/-- `(a, c) ↦ (a, a⁻¹ c)`. -/
noncomputable abbrev unshearO : G ⊗ G ⟶ G ⊗ G := lift (fst G G) ((fst G G)⁻¹ * snd G G)

/-- `(a, c) ↦ (a, a⁻¹ c)` is a left inverse of `(a, b) ↦ (a, a b)`. -/
lemma shearO_unshearO : shearO G ≫ unshearO G = 𝟙 _ := by
  apply hom_ext
  · simp
  · rw [Category.assoc, lift_snd, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd,
      mu_eq_fst_mul_snd, inv_mul_cancel_left, Category.id_comp]

/-- `a (a⁻¹ c) = c`. -/
lemma unshearO_mu : unshearO G ≫ μ[G] = snd G G := by
  rw [mu_eq_fst_mul_snd, MonObj.comp_mul, lift_fst, lift_snd, mul_inv_cancel_left]

/-- The second coordinate of `(a, b) ↦ (a, a b)` is `a b`. -/
lemma shearO_snd : shearO G ≫ snd G G = μ[G] := lift_snd _ _

/-- The first coordinate of `(a, c) ↦ (a, a⁻¹ c)` is `a`. -/
lemma unshearO_fst : unshearO G ≫ fst G G = fst G G := lift_fst _ _

end Shear

/-! ### The translation argument for a group scheme acting rationally -/

section Translation

open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G] (X : Over (Spec (.of k)))

/-- `(a, b) ↦ (a, a b)` on `G × G`. -/
noncomputable abbrev shearL : (G ⊗ G).left ⟶ (G ⊗ G).left := (shearO G).left

/-- `(a, c) ↦ (a, a⁻¹ c)` on `G × G`. -/
noncomputable abbrev unshearL : (G ⊗ G).left ⟶ (G ⊗ G).left := (unshearO G).left

/-- The second coordinate of `(a, b) ↦ (a, a b)` on `G × G` is `a b`. -/
@[reassoc]
lemma shearL_snd : shearL G ≫ (snd G G).left = μ[G].left := by
  rw [← Over.comp_left, shearO_snd]

/-- `(a, c) ↦ (a, a⁻¹ c)` is a left inverse of `(a, b) ↦ (a, a b)` on `G × G`. -/
@[reassoc]
lemma shearL_unshearL : shearL G ≫ unshearL G = 𝟙 _ := by
  rw [← Over.comp_left, shearO_unshearO, Over.id_left]

/-- The multiplication of a group scheme over a field is flat. -/
instance flat_mu : Flat μ[G].left := by
  have e : IsIso (shearL G) := ⟨⟨unshearL G, shearL_unshearL G, by
    rw [← Over.comp_left, ← Over.id_left]
    congr 1
    apply hom_ext
    · rw [Category.assoc, lift_fst, unshearO_fst, Category.id_comp]
    · rw [Category.assoc, lift_snd, unshearO_mu, Category.id_comp]⟩⟩
  rw [← shearL_snd]
  change Flat (shearL G ≫ pullback.snd G.hom G.hom)
  infer_instance

/-- The second projection `G × X ⟶ X` is flat. -/
instance flat_snd_left : Flat (snd G X).left := by
  change Flat (pullback.snd G.hom X.hom)
  infer_instance

end Translation

end AlgebraicGeometry.GenericQuotientFlat
