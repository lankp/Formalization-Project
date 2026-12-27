/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Toric.Scheme.Defs
import FourierMukai.Toric.Scheme.Refinement

/-!
# The solution of the comparator for the first tier of [Lan26m]

Each statement of `Preprints/Lan26m.lean`, proved from the library's tagged theorems: the solution
module of `comparator/Lan26m.json`.
-/

namespace Lan26m

section

open AlgebraicGeometry CategoryTheory FourierMukai.Toric
open scoped TensorProduct

universe u v

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}
  {Δ Δ' Δ'' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] [IsFan Δ'] [IsFan Δ'']

/-- **Reminder B.1**, by
`FourierMukai.Toric.isRationalCone_iff`. -/
theorem remind_cd2_toric_second_description : IsRationalCone σ ↔
    (σ : ConvexCone K (K ⊗[ℤ] Module.Dual ℤ M)).Salient ∧
      ∃ s : Finset M, ∀ v, v ∈ σ ↔ ∀ m ∈ s, 0 ≤ characterPairing K m v :=
  isRationalCone_iff

omit [Module.Free ℤ M] in
/-- **Reminder B.1**, by
`FourierMukai.Toric.IsRationalCone.fg_dualMonoid`. -/
theorem remind_cd2_toric_monoid (hσ : IsRationalCone σ) : (dualMonoid σ).FG :=
  hσ.fg_dualMonoid

/-- **Reminder B.1**, by
`FourierMukai.Toric.IsRationalCone.isFaceOf_iff`. -/
theorem remind_cd2_toric_face (hσ : IsRationalCone σ) :
    τ.IsFaceOf σ ↔ ∃ m ∈ dualMonoid σ, σ ⊓ signedHalfSpace m 0 = τ :=
  hσ.isFaceOf_iff

/-- **Reminder B.1**, by
`FourierMukai.Toric.IsRationalCone.of_isFaceOf`. -/
theorem remind_cd2_toric_faces_are_cones (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ) :
    IsRationalCone τ :=
  hσ.of_isFaceOf h

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Reminder B.1**, by
`FourierMukai.Toric.isPullback_affineToricScheme`. -/
theorem remind_cd2_toric_base_change (Λ : Type u) [CommRing Λ] [Algebra R Λ]
    (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) : IsPullback
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (dualMonoid σ) (algebraMap R Λ))))
      (Spec.map (CommRingCat.ofHom (algebraMap Λ (AddMonoidAlgebra Λ (dualMonoid σ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (dualMonoid σ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R Λ))) :=
  isPullback_affineToricScheme R Λ σ

/-- **Reminder B.1**, by
`FourierMukai.Toric.IsRationalCone.isOpenImmersion_affineToricMap`. -/
theorem remind_cd2_toric_open_immersion (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ) :
    IsOpenImmersion (affineToricMap R h.le) :=
  hσ.isOpenImmersion_affineToricMap R h

/-- **Reminder B.1**, by
`FourierMukai.Toric.toricScheme.isSeparated_toSpec`. -/
theorem remind_cd2_toric_separated : IsSeparated (toricScheme.toSpec R Δ) :=
  inferInstance

/-- **Reminder B.1**, by
`FourierMukai.Toric.toricScheme.locallyOfFiniteType_toSpec` and
`FourierMukai.Toric.toricScheme.quasiCompact_toSpec`. -/
theorem remind_cd2_toric_finite_type : LocallyOfFiniteType (toricScheme.toSpec R Δ) ∧
    QuasiCompact (toricScheme.toSpec R Δ) :=
  ⟨inferInstance, inferInstance⟩

/-- **Reminder B.1**, by
`FourierMukai.Toric.toricScheme.isOpenImmersion_ι`. -/
theorem remind_cd2_toric_open_subscheme (σ : Δ) : IsOpenImmersion (toricScheme.ι R Δ σ) :=
  inferInstance

/-- **Reminder B.1**, by
`FourierMukai.Toric.toricScheme.opensRange_ι_inf`. -/
theorem remind_cd2_toric_intersections {σ τ ρ : Δ} (h : ρ.1 = σ.1 ⊓ τ.1) :
    (toricScheme.ι R Δ σ).opensRange ⊓ (toricScheme.ι R Δ τ).opensRange =
      (toricScheme.ι R Δ ρ).opensRange :=
  toricScheme.opensRange_ι_inf R h

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.2 (1)**, by
`FourierMukai.Toric.IsRationalCone.mem_dualMonoid_inf_iff`. -/
theorem lem_cd2_toric_cones_face_monoid
    (hσ : IsRationalCone σ) {u : M} (hu : u ∈ dualMonoid σ) {n : M} :
    n ∈ dualMonoid (σ ⊓ signedHalfSpace u 0) ↔ ∃ m ∈ dualMonoid σ, ∃ p : ℕ, m - p • u = n :=
  hσ.mem_dualMonoid_inf_iff hu

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.2 (1)**, by
`FourierMukai.Toric.IsRationalCone.opensRange_affineToricMap`. -/
theorem lem_cd2_toric_cones_face_open_subscheme (hσ : IsRationalCone σ) {u : M}
    (hu : u ∈ dualMonoid σ) :
    ∃ _ : IsOpenImmersion (affineToricMap R (inf_le_left : σ ⊓ signedHalfSpace u 0 ≤ σ)),
      (affineToricMap R (inf_le_left : σ ⊓ signedHalfSpace u 0 ≤ σ)).opensRange =
        PrimeSpectrum.basicOpen (AddMonoidAlgebra.single (⟨u, hu⟩ : dualMonoid σ) (1 : R)) :=
  hσ.opensRange_affineToricMap R hu rfl inf_le_left

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.2 (2)**, by
`FourierMukai.Toric.IsRationalCone.exists_nsmul_sub_nsmul_mem_dualMonoid`. -/
theorem lem_cd2_toric_cones_integral (hσ : IsRationalCone σ) {u m : M}
    (hm : m ∈ dualMonoid (σ ⊓ signedHalfSpace u 1)) :
    ∃ q p : ℕ, 1 ≤ q ∧ q • m - p • u ∈ dualMonoid σ :=
  hσ.exists_nsmul_sub_nsmul_mem_dualMonoid hm

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.2 (3)**, by
`FourierMukai.Toric.coe_dualMonoid_inf_signedHalfSpace_zero` and
`FourierMukai.Toric.dualMonoid_eq_inf`. -/
theorem lem_cd2_toric_cones_cover (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) (u : M) :
    (dualMonoid (σ ⊓ signedHalfSpace u 0) : Set M) =
        (dualMonoid (σ ⊓ signedHalfSpace u 1) : Set M) ∪
          dualMonoid (σ ⊓ signedHalfSpace u (-1)) ∧
      dualMonoid σ =
        dualMonoid (σ ⊓ signedHalfSpace u 1) ⊓ dualMonoid (σ ⊓ signedHalfSpace u (-1)) :=
  ⟨coe_dualMonoid_inf_signedHalfSpace_zero σ u, dualMonoid_eq_inf σ u⟩

/-- **Lemma B.3**, by
`FourierMukai.Toric.isFan_cutFan` and `FourierMukai.Toric.isRefinement_cutFan`. -/
theorem lem_cd2_toric_cut (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) [IsFan Δ] (u : M) :
    IsFan (cutFan Δ u) ∧ IsRefinement (cutFan Δ u) Δ :=
  ⟨inferInstance, isRefinement_cutFan Δ u⟩

/-- **Lemma B.4**, by
`FourierMukai.Toric.IsRefinement.exists_foldl_cutFan_eq`. -/
theorem lem_cd2_toric_refinement (h : IsRefinement Δ' Δ) :
    ∃ l : List M, l ≠ [] ∧ l.foldl cutFan Δ = l.foldl cutFan Δ' :=
  h.exists_foldl_cutFan_eq

/-- **Lemma B.5 (1)**, by
`FourierMukai.Toric.IsRefinement.existsUnique_hom`. -/
theorem lem_cd2_toric_morphism_glue (h : IsRefinement Δ' Δ) :
    ∃! f : toricScheme R Δ' ⟶ toricScheme R Δ, ∀ (τ : Δ') (σ : Δ) (hτ : τ.1 ≤ σ.1),
      toricScheme.ι R Δ' τ ≫ f = affineToricMap R hτ ≫ toricScheme.ι R Δ σ :=
  h.existsUnique_hom R

/-- **Lemma B.5 (2)**, by
`FourierMukai.Toric.toricScheme.map_preimage_opensRange_ι`. -/
theorem lem_cd2_toric_morphism_preimage
    (h : IsRefinement Δ' Δ) {f : toricScheme R Δ' ⟶ toricScheme R Δ}
    (hf : ∀ (τ : Δ') (σ : Δ) (hτ : τ.1 ≤ σ.1),
      toricScheme.ι R Δ' τ ≫ f = affineToricMap R hτ ≫ toricScheme.ι R Δ σ)
    (σ : Δ) : f ⁻¹ᵁ (toricScheme.ι R Δ σ).opensRange =
      ⨆ τ : {τ : Δ' // τ.1 ≤ σ.1}, (toricScheme.ι R Δ' τ.1).opensRange := by
  obtain rfl := (h.existsUnique_hom R).unique hf fun _ _ ↦ toricScheme.ι_map R h
  exact toricScheme.map_preimage_opensRange_ι R h σ

/-- **Lemma B.5 (3)**, by
`FourierMukai.Toric.toricScheme.map_comp_map`. -/
theorem lem_cd2_toric_morphism_composite (h' : IsRefinement Δ'' Δ') (h : IsRefinement Δ' Δ)
    {f' : toricScheme R Δ'' ⟶ toricScheme R Δ'} {f : toricScheme R Δ' ⟶ toricScheme R Δ}
    (hf' : ∀ (ρ : Δ'') (τ : Δ') (hρ : ρ.1 ≤ τ.1),
      toricScheme.ι R Δ'' ρ ≫ f' = affineToricMap R hρ ≫ toricScheme.ι R Δ' τ)
    (hf : ∀ (τ : Δ') (σ : Δ) (hτ : τ.1 ≤ σ.1),
      toricScheme.ι R Δ' τ ≫ f = affineToricMap R hτ ≫ toricScheme.ι R Δ σ) :
    IsRefinement Δ'' Δ ∧ ∀ (ρ : Δ'') (σ : Δ) (hρ : ρ.1 ≤ σ.1),
      toricScheme.ι R Δ'' ρ ≫ f' ≫ f = affineToricMap R hρ ≫ toricScheme.ι R Δ σ := by
  obtain rfl := (h'.existsUnique_hom R).unique hf' fun _ _ ↦ toricScheme.ι_map R h'
  obtain rfl := (h.existsUnique_hom R).unique hf fun _ _ ↦ toricScheme.ι_map R h
  exact ⟨h'.trans h, fun _ _ hρ ↦ by
    rw [toricScheme.map_comp_map, toricScheme.ι_map R (h'.trans h) hρ]⟩

end

end Lan26m
