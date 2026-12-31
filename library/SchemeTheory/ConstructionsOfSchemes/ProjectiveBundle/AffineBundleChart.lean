/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CoordinateMatrixChart

/-!
# Affine charts of the projective bundle of a cokernel on the projective space

Let $Q$ be the cokernel, on the projective space over a ring $K$, of a morphism given by a two by
two matrix $A$ of polynomials in the coordinates. The open subset $x_j \ne 0$, $l_i \ne 0$ of
$\mathbf{P}(Q)$ is the spectrum of the `K`-algebra that is universal for the solutions of $A(x) l =
0$ with $x_j = 1$ and $l_i = 1$.

## Main definitions

* `DCAG.RelativeProj.IsUniversalSolution`: the universal property.

## Main results

* `DCAG.RelativeProj.IsUniversalSolution.of_quotient`: a quotient of a polynomial ring as the
  universal solution.
* `DCAG.RelativeProj.exists_spec_isOpenImmersion_bundleChart`: the affine charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

universe u

namespace AlgebraicGeometry

/-- Every ring homomorphism to the global functions comes from a unique morphism to the spectrum. -/
theorem existsUnique_hom_Spec {T : Scheme.{u}} {B : Type u} [CommRing B] (φ : B →+* Γ(T, ⊤)) :
    ∃! k : T ⟶ Spec (.of B), (Scheme.ΓSpecIso (.of B)).inv ≫ k.appTop = CommRingCat.ofHom φ := by
  have h : (Scheme.ΓSpecIso (.of B)).inv ≫
      (T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop = CommRingCat.ofHom φ := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop,
      Iso.inv_hom_id]
    exact Category.comp_id _
  refine ⟨_, h, fun k hk ↦ ext_of_isAffine ?_⟩
  rw [← cancel_epi (Scheme.ΓSpecIso (.of B)).inv]
  exact hk.trans h.symm

end AlgebraicGeometry

namespace DCAG.RelativeProj

/-- The `K`-algebra `B` with the elements `x` and `l` is the universal solution of $A(x) l = 0$ with
$x_j = 1$ and $l_i = 1$: it is the ring of functions of the scheme of these solutions. -/
structure IsUniversalSolution {K B : Type u} [CommRing K] [CommRing B] {I : Type*}
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)) (j : I) (i : Fin 2)
    (s : K →+* B) (x : I → B) (l : Fin 2 → B) : Prop where
  /-- The coordinate $x_j$ is `1`. -/
  x_eq : x j = 1
  /-- The coordinate $l_i$ is `1`. -/
  l_eq : l i = 1
  /-- The relations hold. -/
  rel : ∀ r, evalMatrix A x r 0 * l 0 + evalMatrix A x r 1 * l 1 = 0
  /-- Every solution comes from a unique ring homomorphism. -/
  univ : ∀ {C : Type u} [CommRing C] (s' : K →+* C) (x' : I → C) (l' : Fin 2 → C),
    x' j = 1 → l' i = 1 → (∀ r, evalMatrix A x' r 0 * l' 0 + evalMatrix A x' r 1 * l' 1 = 0) →
    ∃! φ : B →+* C, φ.comp s = s' ∧ (∀ n, φ (x n) = x' n) ∧ ∀ n, φ (l n) = l' n

section

variable {K : Type u} [CommRing K] {I : Type*} {A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)}
  {j : I} {i : Fin 2}

/-- A quotient of a polynomial ring whose variables are some of the coordinates is the universal
solution, if in every solution the other coordinates are polynomials in these and the relations
of the quotient hold. -/
theorem IsUniversalSolution.of_quotient {m : ℕ} (G : Set (MvPolynomial (Fin m) K))
    (sel : Fin m → I ⊕ Fin 2) (px : I → MvPolynomial (Fin m) K)
    (pl : Fin 2 → MvPolynomial (Fin m) K) (hx : px j = 1) (hl : pl i = 1)
    (hrel : ∀ r,
      evalMatrix A (fun n ↦ Ideal.Quotient.mk (Ideal.span G) (px n)) r 0 *
          Ideal.Quotient.mk (Ideal.span G) (pl 0) +
        evalMatrix A (fun n ↦ Ideal.Quotient.mk (Ideal.span G) (px n)) r 1 *
          Ideal.Quotient.mk (Ideal.span G) (pl 1) = 0)
    (hsel : ∀ n, Sum.elim px pl (sel n) = X n)
    (hG : ∀ {C : Type u} [CommRing C] (s' : K →+* C) (x' : I → C) (l' : Fin 2 → C), x' j = 1 →
      l' i = 1 → (∀ r, evalMatrix A x' r 0 * l' 0 + evalMatrix A x' r 1 * l' 1 = 0) →
      (∀ g ∈ G, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) g = 0) ∧
      (∀ n, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) (px n) = x' n) ∧
      ∀ n, eval₂ s' (fun n ↦ Sum.elim x' l' (sel n)) (pl n) = l' n) :
    IsUniversalSolution A j i ((Ideal.Quotient.mk (Ideal.span G)).comp C)
      (fun n ↦ Ideal.Quotient.mk (Ideal.span G) (px n))
      (fun n ↦ Ideal.Quotient.mk (Ideal.span G) (pl n)) where
  x_eq := by rw [hx, map_one]
  l_eq := by rw [hl, map_one]
  rel := hrel
  univ s' x' l' h1 h2 h3 := by
    obtain ⟨g1, g2, g3⟩ := hG s' x' l' h1 h2 h3
    let ψ := eval₂Hom s' (fun n ↦ Sum.elim x' l' (sel n))
    have hψ : ∀ a ∈ Ideal.span G, ψ a = 0 := fun a ha ↦
      (Ideal.span_le (I := RingHom.ker ψ)).mpr g1 ha
    refine ⟨Ideal.Quotient.lift _ ψ hψ, ⟨?_, fun n ↦ g2 n, fun n ↦ g3 n⟩, ?_⟩
    · ext a
      exact eval₂_C _ _ _
    · rintro φ ⟨k1, k2, k3⟩
      refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun n ↦ ?_)
      · exact (RingHom.congr_fun k1 a).trans (eval₂_C _ _ _).symm
      · refine Eq.trans ?_ (eval₂_X s' _ n).symm
        rw [← hsel n]
        change φ (Ideal.Quotient.mk _ _) = _
        cases sel n with
        | inl n => exact k2 n
        | inr n => exact k3 n

end

variable {K : Type u} [CommRing K] {I : Type u} [DecidableEq I]
  {N E Q : (projectiveBundle (Spec (.of K)) (freeModule (T := (Spec (.of K))) I)).Modules}
    [Q.IsQuasicoherent]
  {σ : N ⟶ E} {A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)} (hA : HasCoordinateMatrix σ A)
  (v : E ⟶ Q) [Epi v] (w : σ ≫ v = 0) (hv : IsColimit (CokernelCofork.ofπ v w)) (j : I)

/-- A morphism to the spectrum of `B` lies over a morphism to the spectrum of `K` iff the ring
homomorphisms do. -/
theorem comp_specMap_eq_iff {K B : Type u} [CommRing K] [CommRing B] (s : K →+* B)
    {T : Scheme.{u}} (s' : T ⟶ Spec (.of K)) (k : T ⟶ Spec (.of B)) :
    k ≫ Spec.map (CommRingCat.ofHom s) = s' ↔
      ((Scheme.ΓSpecIso (.of B)).inv ≫ k.appTop).hom.comp s =
        ((Scheme.ΓSpecIso (.of K)).inv ≫ s'.appTop).hom := by
  have : CommRingCat.ofHom (((Scheme.ΓSpecIso (.of B)).inv ≫ k.appTop).hom.comp s) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (k ≫ Spec.map (CommRingCat.ofHom s)).appTop := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
    exact CommRingCat.ofHom_comp _ _
  constructor
  · rintro rfl
    exact congrArg CommRingCat.Hom.hom this
  · intro hh
    refine ext_of_isAffine ?_
    rw [← cancel_epi (Scheme.ΓSpecIso (.of K)).inv]
    exact this.symm.trans (congrArg CommRingCat.ofHom hh)

include w hv in
/-- **The affine charts of the projective bundle of the cokernel.** If `B` is the universal solution
of the relations with $x_j = 1$ and $l_i = 1$, then the open subset of $\mathbf{P}(Q)$ where $x_j$
and the `i`-th generator do not vanish is the spectrum of `B`, with the coordinates `x`. -/
theorem exists_spec_isOpenImmersion_bundleChart {i : Fin 2} {B : Type u} [CommRing B] {s : K →+* B}
    {x : I → B} {l : Fin 2 → B} (h : IsUniversalSolution A j i s x l) :
    ∃ (m : Spec (.of B) ⟶ projectiveBundle _ Q)
      (hf : Set.range (m ≫ projectiveBundleToBase _ Q).base ⊆ coordinateOpen (Spec (.of K)) j),
      IsOpenImmersion m ∧ Set.range m.base = bundleChart hA v j i ∧
      m ≫ projectiveBundleToBase _ Q ≫ projectiveBundleToBase _ _ = Spec.map (CommRingCat.ofHom s) ∧
      ∀ n, affineCoordinate j (m ≫ projectiveBundleToBase _ Q) hf n =
        (Scheme.ΓSpecIso (.of B)).inv (x n) := by
  let e := (Scheme.ΓSpecIso (.of B)).inv.hom
  refine exists_isOpenImmersion_bundleChart hA v w hv j i (Spec.map (CommRingCat.ofHom s))
    (fun n ↦ e (x n))
    (fun n ↦ e (l n)) (by rw [h.x_eq, map_one]) (by rw [h.l_eq, map_one]) (fun r ↦ ?_) ?_
  · rw [← map_evalMatrix, ← map_evalMatrix, ← map_mul, ← map_mul, ← map_add, h.rel, map_zero]
  · intro T' s' x' l' hx' hl' hr'
    let t : K →+* Γ(T', ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ s'.appTop).hom
    obtain ⟨φ, ⟨h1, h2, h3⟩, h4⟩ := h.univ t x' l' hx' hl' hr'
    obtain ⟨k, hk, hk'⟩ := AlgebraicGeometry.existsUnique_hom_Spec φ
    have hk0 (b : B) : k.appTop (e b) = φ b := congrArg (fun f ↦ f.hom b) hk
    refine ⟨k, ⟨(comp_specMap_eq_iff s s' k).mpr (by rw [hk]; exact h1),
      fun n ↦ (hk0 _).trans (h2 n),
      fun n ↦ (hk0 _).trans (h3 n)⟩, fun k₁ ⟨g1, g2, g3⟩ ↦ hk' k₁ ?_⟩
    have := h4 ((Scheme.ΓSpecIso (.of B)).inv ≫
        k₁.appTop).hom ⟨(comp_specMap_eq_iff s s' k₁).mp g1, g2, g3⟩
    exact congrArg CommRingCat.ofHom this

end DCAG.RelativeProj
