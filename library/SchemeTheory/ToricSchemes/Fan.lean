/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.Covering
public import SchemeTheory.ToricSchemes.OrbitCharts
import Preliminaries.ConvexGeometry.ExposedFace
import SchemeTheory.Schemes.Schemes.ZariskiAndSeparation.Separated

/-!
# The fan of a toric variety

A normal toric variety over an algebraically closed field is covered by finitely many affine open
subschemes $U_σ ≅ \mathrm{Spec}\,k[σ^∨ ∩ M]$, where `σ` runs through the cones of a fan.

## Main definitions

* `DCAG.Toric.fanOf`: the fan of a toric variety.

## Main results

* `DCAG.Toric.isFan_fanOf`: it is a fan.
* `DCAG.Toric.exists_isFan`: the affine open subschemes of the cones of the fan.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Theorem 6 (i).
* [David A. Cox, John B. Little and Henry K. Schenck, *Toric varieties*, 3.1]

## Tags

toric variety, fan
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {Z : Over (Spec (.of k))}

section SplitTorus

variable [ModObj (splitTorus k M) Z] (i : splitTorus k M ⟶ Z) [IsToricVariety i]

/-- The fan of a toric variety: the cones of its affine open subschemes that are stable under the
torus and contain it. -/
def fanOf : Set (PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M)) :=
  {σ | ∃ W : Z.left.Opens, IsAffineOpen W ∧ IsStable (splitTorus k M) W ∧ ⊤ ≤ i.left ⁻¹ᵁ W ∧
    coneOf i W = σ}

variable [Module.Free ℤ M] [Module.Finite ℤ M]

variable [IsAlgClosed k]

/-- Finitely many stable affine open subschemes that contain the torus cover the toric variety. -/
theorem exists_finite_cover : ∃ 𝒰 : Set Z.left.Opens, 𝒰.Finite ∧
    (∀ U ∈ 𝒰, IsAffineOpen U ∧ IsStable (splitTorus k M) U ∧ ⊤ ≤ i.left ⁻¹ᵁ U) ∧
    ∀ z, ∃ U ∈ 𝒰, z ∈ U := by
  have := noetherianSpace_left i
  choose W hz hW hs using exists_isAffineOpen_isStable_splitTorus i
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z ↦ (W z : Set Z.left))
    (fun z ↦ (W z).isOpen) fun z _ ↦ Set.mem_iUnion.2 ⟨z, hz z⟩
  refine ⟨W '' t, t.finite_toSet.image W, ?_, fun z ↦ ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨hW z, hs z, top_le_preimage_of_isStable i (hs z) fun h ↦ by simpa [h] using hz z⟩
  · obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
    exact ⟨W y, ⟨y, hy, rfl⟩, hzy⟩

/-- The fan of a toric variety is a fan. -/
theorem isFan_fanOf : IsFan (fanOf i) where
  finite := by
    obtain ⟨𝒰, h𝒰, h, hcov⟩ := exists_finite_cover i
    refine (h𝒰.biUnion (t := fun U ↦ {F | PointedCone.IsFaceOf F (coneOf i U)})
      fun U hU ↦ ?_).subset ?_
    · obtain ⟨h1, h2, h3⟩ := h U hU
      obtain ⟨t, ht⟩ := (isRationalCone_coneOf i h1 h2 h3).exists_hull_eq
      obtain ⟨a, ha⟩ := exists_finset_mem_hull_iff_forall_nonneg' ℝ t
      rw [ht] at ha
      exact PointedCone.IsFaceOf.finite_setOf ha
    · rintro _ ⟨W, hW, hs, hT, rfl⟩
      obtain ⟨U, hU, hWU⟩ := exists_le_of_forall_exists_mem i hW hs hT
        (fun U hU ↦ (h U hU).2.1) fun x _ ↦ hcov x
      obtain ⟨h1, h2, h3⟩ := h U hU
      exact Set.mem_iUnion₂.2 ⟨U, hU, isFaceOf_coneOf i hWU hW hs hT h1 h2 h3⟩
  isRationalCone := by
    rintro _ ⟨W, hW, hs, hT, rfl⟩
    exact isRationalCone_coneOf i hW hs hT
  mem_of_isFaceOf := by
    rintro _ ⟨W, hW, hs, hT, rfl⟩ τ hτ
    obtain ⟨W', -, h⟩ := exists_coneOf_eq_of_isFaceOf i hW hs hT hτ
    exact ⟨W', h⟩
  isFaceOf_inf := by
    rintro _ ⟨W, hW, hs, hT, rfl⟩ _ ⟨W', hW', hs', hT', rfl⟩
    have : IsSeparated Z.hom := inferInstance
    have h1 : IsAffineOpen (W ⊓ W') := isAffineOpen_inf_of_isSeparated Z.hom hW hW'
    have h2 : ⊤ ≤ i.left ⁻¹ᵁ (W ⊓ W') := fun x hx ↦ ⟨hT hx, hT' hx⟩
    rw [← coneOf_inf i hW hs hT hW' hs' hT']
    exact isFaceOf_coneOf i inf_le_left h1 (hs.inf hs') h2 hW hs hT

end SplitTorus

/-- **Notation 5.4**, the fan of a toric variety.

Source statement: "[...] there exist a fan and, for every cone $\sigma$ of this fan, an affine open
subscheme $U_\sigma$ of $Z$ such that the subschemes $U_\sigma$ cover $Z$ and contain $T$. Moreover,
there exist isomorphisms $U_\sigma \cong \operatorname{Spec}(k[\sigma^\vee \cap
\operatorname{X}^\ast(T)])$ under which the inclusion of $T = \operatorname{Spec}(k[
\operatorname{X}^\ast(T)])$ into $U_\sigma$ is induced by the inclusion of $k[\sigma^\vee \cap
\operatorname{X}^\ast(T)]$ into $k[\operatorname{X}^\ast(T)]$."

Let `Z` be a normal toric variety over an algebraically closed
field for a torus `T` that is isomorphic to the spectrum of $k[M]$ for a lattice `M`.  There are a
fan and, for every cone `σ` of it, an affine open subscheme $U_σ$ that is stable under `T` and
contains `T`, such that the $U_σ$ cover `Z` and $U_σ ∩ U_τ = U_{σ ∩ τ}$.  Moreover, $U_σ$ is the
image of an open immersion of $\mathrm{Spec}\,k[σ^∨ ∩ M]$ whose restriction to the torus is the
inclusion of `T`.  The print cites the statement; the stability and the intersections are stated in
addition, and the dimension of `Z` may be zero. -/
@[paper Lan26n "5.4" "the fan of a toric variety"]
theorem exists_isFan [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M]
    {T : Over (Spec (.of k))} [GrpObj T] [ModObj T Z] (e : splitTorus k M ≅ T) [IsMonHom e.hom]
    (i : T ⟶ Z) [IsToricVariety i] :
    ∃ (Δ : Set (PointedCone ℝ (ℝ ⊗[ℤ] Module.Dual ℤ M))) (U : Δ → Z.left.Opens), IsFan Δ ∧
      (∀ σ, IsAffineOpen (U σ) ∧ IsStable T (U σ) ∧ i.left.opensRange ≤ U σ) ∧
      (∀ z, ∃ σ, z ∈ U σ) ∧
      (∀ σ τ ρ : Δ, ρ.1 = σ.1 ⊓ τ.1 → U ρ = U σ ⊓ U τ) ∧
      ∀ σ : Δ, ∃ j : Spec (.of (monoidSubalgebra k (dualMonoid σ.1))) ⟶ Z.left,
        ∃ _ : IsOpenImmersion j, j.opensRange = U σ ∧
        Spec.map (CommRingCat.ofHom (monoidSubalgebra k (dualMonoid σ.1)).val.toRingHom) ≫ j =
          e.hom.left ≫ i.left := by
  let := Mod.scalarRestriction e.hom Z
  have := isToricVariety_scalarRestriction e i
  have h0 (σ : fanOf (e.hom ≫ i)) := σ.2
  choose U hW hs hT hU using h0
  refine ⟨fanOf (e.hom ≫ i), U, isFan_fanOf _, fun σ ↦ ⟨hW σ,
    (isStable_scalarRestriction_iff e).1 (hs σ), ?_⟩, fun z ↦ ?_, fun σ τ ρ h ↦ ?_, fun σ ↦ ?_⟩
  · exact opensRange_le_of_top_le_preimage_comp e i (hT σ)
  · obtain ⟨W, hz, hW', hs'⟩ := exists_isAffineOpen_isStable_splitTorus (e.hom ≫ i) z
    have hT' := top_le_preimage_of_isStable (e.hom ≫ i) hs' fun h ↦ by simp [h] at hz
    refine ⟨⟨_, W, hW', hs', hT', rfl⟩, ?_⟩
    rwa [eq_of_coneOf_eq (e.hom ≫ i) (hW _) (hs _) (hT _) hW' hs' hT' (hU _)]
  · have : IsSeparated Z.hom := inferInstance
    refine eq_of_coneOf_eq (e.hom ≫ i) (hW _) (hs _) (hT _)
      (isAffineOpen_inf_of_isSeparated Z.hom (hW σ) (hW τ)) ((hs σ).inf (hs τ))
      (fun x hx ↦ ⟨hT σ hx, hT τ hx⟩) ?_
    rw [coneOf_inf _ (hW σ) (hs σ) (hT σ) (hW τ) (hs τ) (hT τ), hU, hU, hU, h]
  · have h := exists_isOpenImmersion_spec (e.hom ≫ i) (hW σ) (hs σ) (hT σ)
    rw [hU] at h
    exact h

end DCAG.Toric
