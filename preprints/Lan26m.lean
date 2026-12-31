/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import SchemeTheory.ToricSchemes.Defs

/-!
# The numbered results of [Lan26m] proved in the first tier

Each numbered result of [Lan26m] whose tagged declaration needs Mathlib alone, stated against the
vocabulary of `library/SchemeTheory/ToricSchemes/Fans/Defs.lean` and
`library/SchemeTheory/ToricSchemes/Defs.lean` and proved by
`sorry`: the challenge of Lake's comparator `comparator/Lan26m.json`, whose solution is
`test/Comparator/Lan26m.lean`.  The results whose proofs need AxiomMath are stated in
`preprints/Full/Lan26m.lean`.  A theorem is named after the label of its result.  The results not
stated are listed, with the reason, in `preprints/Lan26m.todo`.

The source starts from a lattice $N$ and sets $M = \mathrm{Hom}(N, ℤ)$; here $M$ is the lattice and
$N = \mathrm{Hom}(M, ℤ)$.  The source has the ordered field $K = ℝ$ and the ring $R = ℤ$; the
statements hold for every ordered field `K` and every commutative ring `R`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*.
-/

namespace Lan26m

section

open AlgebraicGeometry CategoryTheory DCAG.Toric
open scoped TensorProduct

universe u v

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}
  {Δ Δ' Δ'' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] [IsFan Δ'] [IsFan Δ'']

/-- **Reminder B.1** (`remind:cd2-toric`), the second description of cones.

Source statement: "Equivalently, $\sigma$ contains no line and is the intersection of finitely many
sets $H_u^+$ with $u \in M$." -/
theorem remind_cd2_toric_second_description : IsRationalCone σ ↔
    (σ : ConvexCone K (K ⊗[ℤ] Module.Dual ℤ M)).Salient ∧
      ∃ s : Finset M, ∀ v, v ∈ σ ↔ ∀ m ∈ s, 0 ≤ characterPairing K m v := by
  sorry

omit [Module.Free ℤ M] in
/-- **Reminder B.1** (`remind:cd2-toric`), the monoid of a cone is finitely generated.

Source statement: "The elements $m \in M$ with $\sigma \subseteq H_m^+$ form a finitely generated
monoid $S_\sigma$." -/
theorem remind_cd2_toric_monoid (hσ : IsRationalCone σ) : (dualMonoid σ).FG := by
  sorry

/-- **Reminder B.1** (`remind:cd2-toric`), the faces of a cone: those in Mathlib's sense, which the
definition of a fan uses, are those of the source.

Source statement: "A face of $\sigma$ is a subset $\sigma \cap H_m^0$ with $m \in S_\sigma$." -/
theorem remind_cd2_toric_face (hσ : IsRationalCone σ) :
    τ.IsFaceOf σ ↔ ∃ m ∈ dualMonoid σ, σ ⊓ signedHalfSpace m 0 = τ := by
  sorry

/-- **Reminder B.1** (`remind:cd2-toric`), faces of cones.

Source statement: "Faces of cones are cones." -/
theorem remind_cd2_toric_faces_are_cones (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ) :
    IsRationalCone τ := by
  sorry

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Reminder B.1** (`remind:cd2-toric`), change of the ring.

Source statement: "Then $U_\sigma \times_{\operatorname{Spec}(\mathbb{Z})}
\operatorname{Spec}(\Lambda) = \operatorname{Spec}(\Lambda[S_\sigma])$." -/
theorem remind_cd2_toric_base_change (Λ : Type u) [CommRing Λ] [Algebra R Λ]
    (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) : IsPullback
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom (dualMonoid σ) (algebraMap R Λ))))
      (Spec.map (CommRingCat.ofHom (algebraMap Λ (AddMonoidAlgebra Λ (dualMonoid σ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R (AddMonoidAlgebra R (dualMonoid σ)))))
      (Spec.map (CommRingCat.ofHom (algebraMap R Λ))) := by
  sorry

/-- **Reminder B.1** (`remind:cd2-toric`), the open immersion of a face.

Source statement: "For a face $\tau$ of $\sigma$, the inclusion $S_\sigma \subseteq S_\tau$ induces
an open immersion $U_\tau \to U_\sigma$." -/
theorem remind_cd2_toric_open_immersion (hσ : IsRationalCone σ) (h : τ.IsFaceOf σ) :
    IsOpenImmersion (affineToricMap R h.le) := by
  sorry

/-- **Reminder B.1** (`remind:cd2-toric`), toric schemes are separated.

Source statement: "It is separated and of finite type over $\mathbb{Z}$." -/
theorem remind_cd2_toric_separated : IsSeparated (toricScheme.toSpec R Δ) := by
  sorry

/-- **Reminder B.1** (`remind:cd2-toric`), toric schemes are of finite type.

Source statement: "It is separated and of finite type over $\mathbb{Z}$." -/
theorem remind_cd2_toric_finite_type : LocallyOfFiniteType (toricScheme.toSpec R Δ) ∧
    QuasiCompact (toricScheme.toSpec R Δ) := by
  sorry

/-- **Reminder B.1** (`remind:cd2-toric`), the open subschemes of a toric scheme.

Source statement: "Moreover, every $U_\sigma$ is an open subscheme of $X_\Delta$, [...]" -/
theorem remind_cd2_toric_open_subscheme (σ : Δ) : IsOpenImmersion (toricScheme.ι R Δ σ) := by
  sorry

/-- **Reminder B.1** (`remind:cd2-toric`), the intersections of the open subschemes.

Source statement: "[...] and $U_\sigma \cap U_{\sigma^\prime} = U_{\sigma \cap \sigma^\prime}$ for
all $\sigma, \sigma^\prime \in \Delta$." -/
theorem remind_cd2_toric_intersections {σ τ ρ : Δ} (h : ρ.1 = σ.1 ⊓ τ.1) :
    (toricScheme.ι R Δ σ).opensRange ⊓ (toricScheme.ι R Δ τ).opensRange =
      (toricScheme.ι R Δ ρ).opensRange := by
  sorry

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.2 (1)** (`lem:cd2-toric-cones-face`), the monoid.

Source statement: "If $u \in S_\sigma$, then $S_{\sigma \cap H_u^0}$ consists of the elements
$m - pu$ with $m \in S_\sigma$ and $p \geq 0$ an integer." -/
theorem lem_cd2_toric_cones_face_monoid
    (hσ : IsRationalCone σ) {u : M} (hu : u ∈ dualMonoid σ) {n : M} :
    n ∈ dualMonoid (σ ⊓ signedHalfSpace u 0) ↔ ∃ m ∈ dualMonoid σ, ∃ p : ℕ, m - p • u = n := by
  sorry

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.2 (1)** (`lem:cd2-toric-cones-face`), the open subscheme.

Source statement: "In this case, $U_{\sigma \cap H_u^0}$ is the open subscheme of $U_\sigma$ on
which $\chi^u$ is invertible." -/
theorem lem_cd2_toric_cones_face_open_subscheme (hσ : IsRationalCone σ) {u : M}
    (hu : u ∈ dualMonoid σ) :
    ∃ _ : IsOpenImmersion (affineToricMap R (inf_le_left : σ ⊓ signedHalfSpace u 0 ≤ σ)),
      (affineToricMap R (inf_le_left : σ ⊓ signedHalfSpace u 0 ≤ σ)).opensRange =
        PrimeSpectrum.basicOpen (AddMonoidAlgebra.single (⟨u, hu⟩ : dualMonoid σ) (1 : R)) := by
  sorry

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.2 (2)** (`lem:cd2-toric-cones-integral`).

Source statement: "For every $m \in S_{\sigma \cap H_u^+}$, there exist integers $q \geq 1$ and
$p \geq 0$ with $qm - pu \in S_\sigma$." -/
theorem lem_cd2_toric_cones_integral (hσ : IsRationalCone σ) {u m : M}
    (hm : m ∈ dualMonoid (σ ⊓ signedHalfSpace u 1)) :
    ∃ q p : ℕ, 1 ≤ q ∧ q • m - p • u ∈ dualMonoid σ := by
  sorry

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- **Lemma B.2 (3)** (`lem:cd2-toric-cones-cover`).

Source statement: "We have $S_{\sigma \cap H_u^0} = S_{\sigma \cap H_u^+} \cup S_{\sigma \cap
H_u^-}$ and $S_\sigma = S_{\sigma \cap H_u^+} \cap S_{\sigma \cap H_u^-}$."

It holds for every cone, rational or not. -/
theorem lem_cd2_toric_cones_cover (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) (u : M) :
    (dualMonoid (σ ⊓ signedHalfSpace u 0) : Set M) =
        (dualMonoid (σ ⊓ signedHalfSpace u 1) : Set M) ∪
          dualMonoid (σ ⊓ signedHalfSpace u (-1)) ∧
      dualMonoid σ =
        dualMonoid (σ ⊓ signedHalfSpace u 1) ⊓ dualMonoid (σ ⊓ signedHalfSpace u (-1)) := by
  sorry

/-- **Lemma B.3** (`lem:cd2-toric-cut`).

Source statement: "Let $\Delta$ be a fan and $u \in M$. Denote by $\Delta_u$ the set of the subsets
$\sigma \cap H_u^s$ of $N_{\mathbb{R}}$ with $\sigma \in \Delta$ and $s \in \{+,-,0\}$. Then
$\Delta_u$ is a refinement of $\Delta$."

In the source a refinement is a fan. -/
theorem lem_cd2_toric_cut (Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))) [IsFan Δ] (u : M) :
    IsFan (cutFan Δ u) ∧ IsRefinement (cutFan Δ u) Δ := by
  sorry

/-- **Lemma B.4** (`lem:cd2-toric-refinement`); for the list `l` of
$u_1,\ldots,u_r$, the set $\Delta_{u_1,\ldots,u_r}$ is `l.foldl cutFan Δ`.

Source statement: "Let $\Delta^\prime$ be a refinement of a fan $\Delta$. For $u_1,\ldots,u_r \in
M$, define $\Delta_{u_1,\ldots,u_r} := (\Delta_{u_1,\ldots,u_{r-1}})_{u_r}$ and
$\Delta^\prime_{u_1,\ldots,u_r} := (\Delta^\prime_{u_1,\ldots,u_{r-1}})_{u_r}$ inductively. Then
there exist an integer $r \geq 1$ and elements $u_1,\ldots,u_r \in M$ with
$\Delta_{u_1,\ldots,u_r} = \Delta^\prime_{u_1,\ldots,u_r}$." -/
theorem lem_cd2_toric_refinement (h : IsRefinement Δ' Δ) :
    ∃ l : List M, l ≠ [] ∧ l.foldl cutFan Δ = l.foldl cutFan Δ' := by
  sorry

/-- **Lemma B.5 (1)** (`lem:cd2-toric-morphism-glue`).

Source statement: "There exists a unique morphism $f\colon X_{\Delta^\prime} \to X_\Delta$ with the
following property. For all $\tau \in \Delta^\prime$ and $\sigma \in \Delta$ with $\tau \subseteq
\sigma$, the restriction of $f$ to $U_\tau$ is the composite of the morphism $U_\tau \to U_\sigma$
induced by $S_\sigma \subseteq S_\tau$ with the inclusion of $U_\sigma$ into $X_\Delta$." -/
theorem lem_cd2_toric_morphism_glue (h : IsRefinement Δ' Δ) :
    ∃! f : toricScheme R Δ' ⟶ toricScheme R Δ, ∀ (τ : Δ') (σ : Δ) (hτ : τ.1 ≤ σ.1),
      toricScheme.ι R Δ' τ ≫ f = affineToricMap R hτ ≫ toricScheme.ι R Δ σ := by
  sorry

/-- **Lemma B.5 (2)** (`lem:cd2-toric-morphism-preimage`), for the morphism `f` with the
property of (1).

Source statement: "For every $\sigma \in \Delta$, the open subscheme $X_{\Delta^\prime}
\times_{X_\Delta} U_\sigma$ of $X_{\Delta^\prime}$ is the union of the open subschemes $U_\tau$ with
$\tau \in \Delta^\prime$ and $\tau \subseteq \sigma$." -/
theorem lem_cd2_toric_morphism_preimage
    (h : IsRefinement Δ' Δ) {f : toricScheme R Δ' ⟶ toricScheme R Δ}
    (hf : ∀ (τ : Δ') (σ : Δ) (hτ : τ.1 ≤ σ.1),
      toricScheme.ι R Δ' τ ≫ f = affineToricMap R hτ ≫ toricScheme.ι R Δ σ)
    (σ : Δ) : f ⁻¹ᵁ (toricScheme.ι R Δ σ).opensRange =
      ⨆ τ : {τ : Δ' // τ.1 ≤ σ.1}, (toricScheme.ι R Δ' τ.1).opensRange := by
  sorry

/-- **Lemma B.5 (3)** (`lem:cd2-toric-morphism-composite`), for the morphisms `f'` and `f` with the
property of (1); the composite has the property that characterizes the morphism of (1).

Source statement: "Let $\Delta^{\prime\prime}$ be a refinement of $\Delta^\prime$ and
$f^\prime\colon X_{\Delta^{\prime\prime}} \to X_{\Delta^\prime}$ be the morphism of (1). Then
$\Delta^{\prime\prime}$ is a refinement of $\Delta$, and $f \circ f^\prime$ is the morphism of (1)
for $\Delta^{\prime\prime}$ and $\Delta$." -/
theorem lem_cd2_toric_morphism_composite (h' : IsRefinement Δ'' Δ') (h : IsRefinement Δ' Δ)
    {f' : toricScheme R Δ'' ⟶ toricScheme R Δ'} {f : toricScheme R Δ' ⟶ toricScheme R Δ}
    (hf' : ∀ (ρ : Δ'') (τ : Δ') (hρ : ρ.1 ≤ τ.1),
      toricScheme.ι R Δ'' ρ ≫ f' = affineToricMap R hρ ≫ toricScheme.ι R Δ' τ)
    (hf : ∀ (τ : Δ') (σ : Δ) (hτ : τ.1 ≤ σ.1),
      toricScheme.ι R Δ' τ ≫ f = affineToricMap R hτ ≫ toricScheme.ι R Δ σ) :
    IsRefinement Δ'' Δ ∧ ∀ (ρ : Δ'') (σ : Δ) (hρ : ρ.1 ≤ σ.1),
      toricScheme.ι R Δ'' ρ ≫ f' ≫ f = affineToricMap R hρ ≫ toricScheme.ι R Δ σ := by
  sorry

end

end Lan26m
