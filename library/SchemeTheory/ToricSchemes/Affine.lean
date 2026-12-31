/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import SchemeTheory.ToricSchemes.Fans.Cone

/-!
# The affine schemes of cones and their faces

For a rational cone `σ`, a face `τ` of `σ` gives an open subscheme $U_τ$ of $U_σ$, the one where the
monomial of an element of $S_σ$ is invertible.  Two faces satisfy $U_τ ∩ U_{τ'} = U_{τ ∩ τ'}$.

## Main results

* `DCAG.Toric.IsRationalCone.isOpenImmersion_affineToricMap`,
  `DCAG.Toric.IsRationalCone.opensRange_affineToricMap`: for $u ∈ S_σ$, the morphism
  $U_{σ ∩ H_u^0} → U_σ$ is an open immersion onto the set where the monomial $χ^u$ is invertible,
  [Lan26m, Lemma B.2 (1)].
* `DCAG.Toric.IsRationalCone.exists_affineToricMap_eq`: $U_τ ∩ U_{τ'} = U_{τ ∩ τ'}$ for
  faces `τ` and `τ'` of a cone.

## References

* [Lan26m] P. Lank, Lemma B.2.

## Tags

toric scheme, monoid algebra, open immersion
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u v

namespace DCAG.Toric

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M]
  {ρ σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

@[simp]
theorem affineToricMap_refl (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) :
    affineToricMap R (le_refl σ) = 𝟙 _ := by
  rw [affineToricMap, ← Spec.map_id]
  congr 1
  refine CommRingCat.hom_ext (AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) fun x ↦ ?_)
  · simp
  · exact AddMonoidAlgebra.mapDomain_single

@[reassoc (attr := simp)]
theorem affineToricMap_comp (h : ρ ≤ τ) (h' : τ ≤ σ) :
    affineToricMap R h ≫ affineToricMap R h' = affineToricMap R (h.trans h') := by
  simp only [affineToricMap, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (AddMonoidAlgebra.ringHom_ext (fun r ↦ ?_) fun x ↦ ?_)
  · simp
  · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    rfl

/-- The preimage under $U_τ → U_σ$ of the open subset where a monomial is invertible is the open
subset where the same monomial is invertible. -/
theorem affineToricMap_mem_basicOpen_iff (h : τ ≤ σ) {u : M} (hu : u ∈ dualMonoid σ) (r : R)
    (x : affineToricScheme R τ) :
    affineToricMap R h x ∈ PrimeSpectrum.basicOpen (.single (⟨u, hu⟩ : dualMonoid σ) r) ↔
      x ∈ PrimeSpectrum.basicOpen
        (.single (⟨u, dualMonoid_anti h hu⟩ : dualMonoid τ) r) := by
  change AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion (dualMonoid_anti h))
    (.single (⟨u, hu⟩ : dualMonoid σ) r) ∉ x.asIdeal ↔ _
  exact iff_of_eq (congrArg (· ∉ x.asIdeal)
    ((AddMonoidAlgebra.mapDomainRingHom_apply ..).trans (AddMonoidAlgebra.mapDomain_single ..)))

/-- **Lemma B.2 (1)** (`lem:cd2-toric-cones-face`), the open subscheme: for $u ∈ S_σ$, the morphism
$U_{σ ∩ H_u^0} → U_σ$ is an open immersion, and its image is the set where the monomial $χ^u$ is
invertible.

Source statement: "In this case, $U_{\sigma \cap H_u^0}$ is the open subscheme of $U_\sigma$ on
which $\chi^u$ is invertible." -/
@[paper Lan26m "lem:cd2-toric-cones-face" "(open subscheme)"]
theorem IsRationalCone.opensRange_affineToricMap (hσ : IsRationalCone σ) {u : M}
    (hu : u ∈ dualMonoid σ) (h : σ ⊓ signedHalfSpace u 0 = τ) (hle : τ ≤ σ) :
    ∃ _ : IsOpenImmersion (affineToricMap R hle), (affineToricMap R hle).opensRange =
      PrimeSpectrum.basicOpen (AddMonoidAlgebra.single (⟨u, hu⟩ : dualMonoid σ) (1 : R)) := by
  subst h
  let := (AddMonoidAlgebra.mapDomainRingHom R
    (AddSubmonoid.inclusion (dualMonoid_anti hle))).toAlgebra
  have := hσ.isLocalization_away_dualMonoid hu R
  exact ⟨IsOpenImmersion.of_isLocalization
      (AddMonoidAlgebra.single (⟨u, hu⟩ : dualMonoid σ) (1 : R)),
    TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range _ _)⟩

/-- **Reminder B.1** (`remind:cd2-toric`), open immersions: for a face `τ` of a rational cone `σ`,
the morphism $U_τ → U_σ$ is an open immersion.

Source statement: "For a face $\tau$ of $\sigma$, the inclusion $S_\sigma \subseteq S_\tau$ induces
an open immersion $U_\tau \to U_\sigma$." -/
@[paper Lan26m "remind:cd2-toric" "(open immersion)"]
theorem IsRationalCone.isOpenImmersion_affineToricMap [Module.Free ℤ M] [Module.Finite ℤ M]
    (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ) : IsOpenImmersion (affineToricMap R h.le) := by
  obtain ⟨u, hu, e⟩ := hσ.isFaceOf_iff.1 h
  exact (hσ.opensRange_affineToricMap R hu e h.le).fst

variable {R} [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- Let `τ` and `τ'` be two faces of a rational cone `σ`.  Two points of $U_τ$ and $U_{τ'}$ with the
same image in $U_σ$ are the images of a point of $U_{τ ∩ τ'}$. -/
theorem IsRationalCone.exists_affineToricMap_eq (hσ : IsRationalCone σ)
    {τ' : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (hτ : τ.IsFaceOf σ) (hτ' : τ'.IsFaceOf σ)
    {x : affineToricScheme R τ} {x' : affineToricScheme R τ'}
    (h : affineToricMap R hτ.le x = affineToricMap R hτ'.le x') :
    ∃ y : affineToricScheme R (τ ⊓ τ'), affineToricMap R inf_le_left y = x ∧
      affineToricMap R inf_le_right y = x' := by
  obtain ⟨m, hm, e⟩ := hσ.isFaceOf_iff.1 hτ
  obtain ⟨n, hn, e'⟩ := hσ.isFaceOf_iff.1 hτ'
  have hmn : σ ⊓ signedHalfSpace (m + n) 0 = τ ⊓ τ' := by
    rw [← e, ← e']
    ext v
    simp only [Submodule.mem_inf, mem_signedHalfSpace_zero, map_add, LinearMap.add_apply]
    constructor
    · rintro ⟨hv, h0⟩
      have h1 := (add_eq_zero_iff_of_nonneg (hm v hv) (hn v hv)).1 h0
      exact ⟨⟨hv, h1.1⟩, hv, h1.2⟩
    · rintro ⟨⟨hv, h1⟩, -, h2⟩
      exact ⟨hv, by simp [h1, h2]⟩
  have hle : τ ⊓ τ' ≤ σ := inf_le_left.trans hτ.le
  obtain ⟨_, r⟩ := hσ.opensRange_affineToricMap R hm e hτ.le
  obtain ⟨_, r'⟩ := hσ.opensRange_affineToricMap R hn e' hτ'.le
  obtain ⟨_, r''⟩ := hσ.opensRange_affineToricMap R (add_mem hm hn) hmn hle
  have h1 : (affineToricMap R hτ.le).opensRange ⊓ (affineToricMap R hτ'.le).opensRange =
      (affineToricMap R hle).opensRange := by
    rw [r, r', r'']
    refine (PrimeSpectrum.basicOpen_mul _ _).symm.trans (congrArg _ ?_)
    exact (AddMonoidAlgebra.single_mul_single ..).trans (congrArg _ (one_mul _))
  obtain ⟨y, hy⟩ : affineToricMap R hτ.le x ∈ (affineToricMap R hle).opensRange :=
    h1.le ⟨⟨x, rfl⟩, ⟨x', h.symm⟩⟩
  refine ⟨y, (affineToricMap R hτ.le).isOpenEmbedding.injective ?_,
    (affineToricMap R hτ'.le).isOpenEmbedding.injective ?_⟩
  · rw [← Scheme.Hom.comp_apply, affineToricMap_comp, hy]
  · rw [← Scheme.Hom.comp_apply, affineToricMap_comp, hy, h]

end DCAG.Toric
