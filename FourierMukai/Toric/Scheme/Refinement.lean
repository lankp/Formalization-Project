/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Toric.CutFan
public import FourierMukai.Toric.Scheme.Basic

/-!
# The morphism of toric schemes given by a refinement

A refinement `Δ'` of a fan `Δ` gives a morphism $X_{Δ'} → X_Δ$ of toric schemes, which on $U_τ$ is
the morphism $U_τ → U_σ$ for every cone `σ` of `Δ` that contains the cone `τ` of `Δ'`.

## Main definitions

* `FourierMukai.Toric.toricScheme.map`: the morphism $X_{Δ'} → X_Δ$ of a refinement.

## Main results

* `FourierMukai.Toric.IsRefinement.existsUnique_hom`: the morphism exists and is unique.
* `FourierMukai.Toric.toricScheme.map_preimage_opensRange_ι`: the preimage of $U_σ$ is the union of
  the $U_τ$ with $τ ⊆ σ$.
* `FourierMukai.Toric.toricScheme.map_comp_map`: composition of refinements.

## References

* [Lan26m] P. Lank, Lemma B.5.

## Tags

toric scheme, fan, refinement
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace FourierMukai.Toric

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Δ Δ' Δ'' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] [IsFan Δ'] [IsFan Δ'']

/-- The morphism $U_τ → U_σ → X_Δ$ does not depend on the cone `σ` of `Δ` that contains `τ`. -/
theorem affineToricMap_comp_ι_eq {τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} {σ σ' : Δ}
    (h : τ ≤ σ.1) (h' : τ ≤ σ'.1) :
    affineToricMap R h ≫ toricScheme.ι R Δ σ = affineToricMap R h' ≫ toricScheme.ι R Δ σ' := by
  let ρ : Δ := ⟨σ.1 ⊓ σ'.1, IsFan.inf_mem σ.2 σ'.2⟩
  have hρ : τ ≤ ρ.1 := le_inf h h'
  have h1 : ρ.1 ≤ σ.1 := inf_le_left
  have h2 : ρ.1 ≤ σ'.1 := inf_le_right
  rw [← affineToricMap_comp R hρ h1, ← affineToricMap_comp R hρ h2, Category.assoc, Category.assoc,
    toricScheme.affineToricMap_ι, toricScheme.affineToricMap_ι]

/-- **Lemma B.5 (1)** (`lem:cd2-toric-morphism`), existence and uniqueness: a refinement `Δ'` of a
fan `Δ` gives a unique morphism $X_{Δ'} → X_Δ$ whose restriction to $U_τ$, for `τ` in `Δ'` and every
`σ` in `Δ` with $τ ⊆ σ$, is the composite $U_τ → U_σ → X_Δ$.

Source statement: "There exists a unique morphism $f\colon X_{\Delta^\prime} \to X_\Delta$ with the
following property. For all $\tau \in \Delta^\prime$ and $\sigma \in \Delta$ with $\tau \subseteq
\sigma$, the restriction of $f$ to $U_\tau$ is the composite of the morphism $U_\tau \to U_\sigma$
induced by $S_\sigma \subseteq S_\tau$ with the inclusion of $U_\sigma$ into $X_\Delta$." -/
@[paper Lan26m "lem:cd2-toric-morphism" "(1)"]
theorem IsRefinement.existsUnique_hom (h : IsRefinement Δ' Δ) :
    ∃! f : toricScheme R Δ' ⟶ toricScheme R Δ, ∀ (τ : Δ') (σ : Δ) (hτ : τ.1 ≤ σ.1),
      toricScheme.ι R Δ' τ ≫ f = affineToricMap R hτ ≫ toricScheme.ι R Δ σ := by
  have h1 (τ : Δ') : ∃ σ : Δ, τ.1 ≤ σ.1 := by
    obtain ⟨σ, hσ, hτ⟩ := h.exists_le τ.1 τ.2
    exact ⟨⟨σ, hσ⟩, hτ⟩
  choose σ hσ using h1
  have hf (τ τ' : Δ') (h : τ'.1 ≤ τ.1) : affineToricMap R h ≫ affineToricMap R (hσ τ) ≫
      toricScheme.ι R Δ (σ τ) = affineToricMap R (hσ τ') ≫ toricScheme.ι R Δ (σ τ') := by
    rw [affineToricMap_comp_assoc]
    exact affineToricMap_comp_ι_eq R (σ := σ τ) (σ' := σ τ') _ _
  refine ⟨toricScheme.desc (fun τ ↦ affineToricMap R (hσ τ) ≫ toricScheme.ι R Δ (σ τ)) hf,
    fun τ σ' hσ' ↦ ?_, fun g hg ↦ toricScheme.hom_ext fun τ ↦ ?_⟩
  · rw [toricScheme.ι_desc]
    exact affineToricMap_comp_ι_eq R (σ := σ τ) (σ' := σ') _ _
  · rw [toricScheme.ι_desc]
    exact hg τ (σ τ) (hσ τ)

namespace toricScheme

/-- The morphism $X_{Δ'} → X_Δ$ of toric schemes given by a refinement `Δ'` of the fan `Δ`.  It is
characterized by `toricScheme.ι_map`. -/
noncomputable def map (h : IsRefinement Δ' Δ) : toricScheme R Δ' ⟶ toricScheme R Δ :=
  (h.existsUnique_hom R).choose

@[reassoc]
theorem ι_map (h : IsRefinement Δ' Δ) {τ : Δ'} {σ : Δ} (hτ : τ.1 ≤ σ.1) :
    ι R Δ' τ ≫ map R h = affineToricMap R hτ ≫ ι R Δ σ :=
  (h.existsUnique_hom R).choose_spec.1 τ σ hτ

variable {R} in
/-- A morphism that restricts on every $U_τ$ to a composite $U_τ → U_σ → X_Δ$ is the morphism of the
refinement. -/
theorem eq_map (h : IsRefinement Δ' Δ) {f : toricScheme R Δ' ⟶ toricScheme R Δ}
    (hf : ∀ τ : Δ', ∃ (σ : Δ) (hτ : τ.1 ≤ σ.1),
      ι R Δ' τ ≫ f = affineToricMap R hτ ≫ ι R Δ σ) : f = map R h :=
  hom_ext fun τ ↦ by
    obtain ⟨σ, hτ, e⟩ := hf τ
    rw [e, ι_map R h hτ]

/-- The morphism of a refinement is a morphism over $\mathrm{Spec}\,R$. -/
@[reassoc (attr := simp)]
theorem map_toSpec (h : IsRefinement Δ' Δ) : map R h ≫ toSpec R Δ = toSpec R Δ' :=
  hom_ext fun τ ↦ by
    obtain ⟨σ, hσ, hτ⟩ := h.exists_le τ.1 τ.2
    rw [ι_map_assoc R h (σ := ⟨σ, hσ⟩) hτ, ι_toSpec, ι_toSpec, affineToricMap, ← Spec.map_comp]
    congr 1
    ext r
    simp

/-- **Lemma B.5 (2)** (`lem:cd2-toric-morphism`), the preimage: the preimage of $U_σ$ under the
morphism of a refinement is the union of the open subschemes $U_τ$ with $τ ⊆ σ$.

Source statement: "For every $\sigma \in \Delta$, the open subscheme $X_{\Delta^\prime}
\times_{X_\Delta} U_\sigma$ of $X_{\Delta^\prime}$ is the union of the open subschemes $U_\tau$ with
$\tau \in \Delta^\prime$ and $\tau \subseteq \sigma$." -/
@[paper Lan26m "lem:cd2-toric-morphism" "(2)"]
theorem map_preimage_opensRange_ι (h : IsRefinement Δ' Δ) (σ : Δ) :
    map R h ⁻¹ᵁ (ι R Δ σ).opensRange =
      ⨆ τ : {τ : Δ' // τ.1 ≤ σ.1}, (ι R Δ' τ.1).opensRange := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun ⟨τ, hτ⟩ ↦ ?_)
  · obtain ⟨τ, y, rfl⟩ := exists_ι_eq R Δ' x
    obtain ⟨σ', hσ', hτ⟩ := h.exists_le τ.1 τ.2
    -- the image of `y` in $U_{σ'}$ lies in $U_{σ ∩ σ'}$, where the monomial of `m` is invertible
    obtain ⟨m, hm, e, e', hmem⟩ := IsFan.exists_inf_signedHalfSpace_eq τ.2 σ.2 hσ' hτ
    let σ₁ : Δ := ⟨σ', hσ'⟩
    let ρ : Δ := ⟨σ' ⊓ σ.1, IsFan.inf_mem hσ' σ.2⟩
    let ν : Δ' := ⟨τ.1 ⊓ σ.1, hmem⟩
    have hρ : ρ.1 ≤ σ₁.1 := inf_le_left
    have hν : ν.1 ≤ τ.1 := inf_le_left
    have hσ₁ := IsFan.isRationalCone σ' hσ'
    have hτ' := IsFan.isRationalCone τ.1 τ.2
    obtain ⟨_, r⟩ := hσ₁.opensRange_affineToricMap R hm e hρ
    obtain ⟨_, r'⟩ := hτ'.opensRange_affineToricMap R (dualMonoid_anti hτ hm) e' hν
    have hy : affineToricMap R hτ y ∈ (affineToricMap R hρ).opensRange := by
      have h1 : ι R Δ σ₁ (affineToricMap R hτ y) ∈ (ι R Δ ρ).opensRange := by
        rw [← opensRange_ι_inf R (σ := σ₁) (τ := σ) rfl]
        refine ⟨⟨_, rfl⟩, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← ι_map R h (σ := σ₁) hτ]
        exact hx
      obtain ⟨z, hz⟩ := h1
      exact ⟨z, (ι R Δ σ₁).isOpenEmbedding.injective ((ι_affineToricMap_apply hρ z).trans hz)⟩
    have hy' : y ∈ (affineToricMap R hν).opensRange := by
      rw [r] at hy
      rw [r']
      exact (affineToricMap_mem_basicOpen_iff R hτ hm 1 y).1 hy
    obtain ⟨z, rfl⟩ := hy'
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨ν, inf_le_right⟩, z, (ι_affineToricMap_apply hν z).symm⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨affineToricMap R hτ y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ι_map R h hτ]

/-- **Lemma B.5 (3)** (`lem:cd2-toric-morphism`), composition: for refinements `Δ''` of `Δ'` and
`Δ'` of `Δ`, the composite of the morphisms $X_{Δ''} → X_{Δ'} → X_Δ$ is the morphism of the
refinement `Δ''` of `Δ`.

Source statement: "Let $\Delta^{\prime\prime}$ be a refinement of $\Delta^\prime$ and
$f^\prime\colon X_{\Delta^{\prime\prime}} \to X_{\Delta^\prime}$ be the morphism of (1). Then
$\Delta^{\prime\prime}$ is a refinement of $\Delta$, and $f \circ f^\prime$ is the morphism of (1)
for $\Delta^{\prime\prime}$ and $\Delta$."

The first claim is `IsRefinement.trans`. -/
@[paper Lan26m "lem:cd2-toric-morphism" "(3)"]
theorem map_comp_map (h' : IsRefinement Δ'' Δ') (h : IsRefinement Δ' Δ) :
    map R h' ≫ map R h = map R (h'.trans h) :=
  eq_map _ fun ρ ↦ by
    obtain ⟨τ, hτ, h1⟩ := h'.exists_le ρ.1 ρ.2
    obtain ⟨σ, hσ, h2⟩ := h.exists_le τ hτ
    refine ⟨⟨σ, hσ⟩, h1.trans h2, ?_⟩
    rw [ι_map_assoc R h' (σ := ⟨τ, hτ⟩) h1, ι_map R h (τ := ⟨τ, hτ⟩) (σ := ⟨σ, hσ⟩) h2,
      affineToricMap_comp_assoc]

/-! ### Change of the ring -/

variable (R' : Type u) [CommRing R'] [Algebra R R']

@[reassoc]
theorem map_baseChange (h : IsRefinement Δ' Δ) :
    map R' h ≫ baseChange R Δ R' = baseChange R Δ' R' ≫ map R h :=
  hom_ext fun τ ↦ by
    obtain ⟨σ, hσ, hτ⟩ := h.exists_le τ.1 τ.2
    rw [ι_map_assoc R' h (σ := ⟨σ, hσ⟩) hτ, ι_baseChange, ι_baseChange_assoc,
      ι_map R h (σ := ⟨σ, hσ⟩) hτ, affineToricMap_affineBaseChange_assoc]

/-- The morphism of a refinement over an `R`-algebra `R'` is the base change of the morphism of the
refinement over `R`. -/
theorem isPullback_baseChange_map (h : IsRefinement Δ' Δ) :
    IsPullback (baseChange R Δ' R') (map R' h) (map R h) (baseChange R Δ R') :=
  .of_bot (by simpa only [map_toSpec] using isPullback_baseChange R Δ' R')
    (map_baseChange R R' h).symm (isPullback_baseChange R Δ R')

end toricScheme

end FourierMukai.Toric
