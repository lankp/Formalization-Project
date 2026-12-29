/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-!
# Bounded complexes with cohomology in a Serre class

Let `P` be a Serre class in an abelian category.  Suppose that for each object `M` and each
subobject `K` of `M` in `P` there is a subobject `N` of `M` with `N ∩ K = 0` and `M / N` in `P`; for
coherent modules supported on a closed subset this is the Artin-Rees lemma.  Then every bounded
complex with cohomology in `P` is quasi-isomorphic to a bounded complex with terms in `P`.

## Main results

* `HomologicalComplex.quasiIso_g_of_acyclic`: if the first term of a short exact sequence of
  complexes is acyclic, the second map is a quasi-isomorphism.
* `HomologicalComplex.acyclic_double_id`: the two-term complex of an identity morphism is acyclic.
* `CochainComplex.exists_quasiIso_forall_prop_X`: a bounded complex with cohomology in `P` is
  quasi-isomorphic to a bounded complex with terms in `P`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.2.

## Tags

Serre class, cochain complex, Artin-Rees
-/

public section

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι}

/-- If the first term of a short exact sequence of complexes is acyclic, the second map is a
quasi-isomorphism. -/
theorem quasiIso_g_of_acyclic {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact)
    (h : S.X₁.Acyclic) : QuasiIso S.g := by
  refine (quasiIso_iff _).2 fun i ↦ (quasiIsoAt_iff_isIso_homologyMap _ i).2 ?_
  have h₁ (j) : IsZero (S.X₁.homology j) := (h j).isZero_homology
  have : Mono (homologyMap S.g i) :=
    (hS.homology_exact₂ i).mono_g ((h₁ i).eq_of_src _ _)
  have : Epi (homologyMap S.g i) := by
    by_cases hi : c.Rel i (c.next i)
    · exact (hS.homology_exact₃ i _ hi).epi_f ((h₁ _).eq_of_tgt _ _)
    · have : Epi S.g := hS.epi_g
      exact epi_homologyMap_of_epi_of_not_rel S.g i fun j hj ↦ hi (c.next_eq' hj ▸ hj)
  exact isIso_of_mono_of_epi _

/-- The two-term complex of an identity morphism is acyclic. -/
theorem acyclic_double_id (X : C) {i₀ i₁ : ι} (hi : c.Rel i₀ i₁) (h : i₀ ≠ i₁) :
    (double (𝟙 X) hi).Acyclic := by
  intro j
  have hd : IsIso ((double (𝟙 X) hi).d i₀ i₁) := by
    rw [double_d _ _ h]
    infer_instance
  by_cases h₀ : j = i₀
  · subst h₀
    refine (exactAt_iff' _ _ j i₁ rfl (c.next_eq' hi)).2 ((ShortComplex.exact_iff_mono _ ?_).2 ?_)
    · exact double_d_eq_zero₁ _ hi _ _ h
    · exact inferInstanceAs (Mono ((double (𝟙 X) hi).d j i₁))
  by_cases h₁ : j = i₁
  · subst h₁
    refine (exactAt_iff' _ i₀ j _ (c.prev_eq' hi) rfl).2 ((ShortComplex.exact_iff_epi _ ?_).2 ?_)
    · exact double_d_eq_zero₀ _ hi _ _ h.symm
    · exact inferInstanceAs (Epi ((double (𝟙 X) hi).d i₀ j))
  exact ExactAt.of_isZero (isZero_double_X _ hi j h₀ h₁)

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex

variable (P : ObjectProperty C)

/-- Let `P` be a property of objects that is closed under isomorphisms, and let `N` be a subobject
of the term `K.X i` of a cochain complex `K` that meets the cycles in zero, with `K.X i / N` in `P`.
Then `K` has an epimorphism that is a quasi-isomorphism onto a complex `L` with `L.X i` in `P`, and
it is an isomorphism in the degrees other than `i` and `i + 1`: `L` is the quotient of `K` by the
contractible subcomplex `N ⟶ d(N)` in degrees `i`, `i + 1`. -/
theorem exists_quasiIso_of_inf_cycles_eq_bot [P.IsClosedUnderIsomorphisms]
    (K : CochainComplex C ℤ) (i : ℤ) {N : C} (n : N ⟶ K.X i) [Mono n] [Mono (n ≫ K.d i (i + 1))]
    (hN : P (cokernel n)) :
    ∃ (L : CochainComplex C ℤ) (π : K ⟶ L), QuasiIso π ∧ Epi π ∧ P (L.X i) ∧
      ∀ j, j ≠ i → j ≠ i + 1 → IsIso (π.f j) := by
  have hi : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have hne : i ≠ i + 1 := by lia
  let φ : double (𝟙 N) hi ⟶ K := mkHomFromDouble hi hne n (n ≫ K.d i (i + 1)) (by simp)
    fun k hk ↦ by simp
  have hφ (j) : Mono (φ.f j) := by
    by_cases h₀ : j = i
    · subst h₀
      rw [mkHomFromDouble_f₀]
      infer_instance
    by_cases h₁ : j = i + 1
    · subst h₁
      rw [mkHomFromDouble_f₁]
      infer_instance
    exact ⟨fun _ _ _ ↦ (isZero_double_X _ hi j h₀ h₁).eq_of_tgt _ _⟩
  have : Mono φ := mono_of_mono_f φ hφ
  let S := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel φ) }
  have hSj (j) : (S.map (eval C _ j)).ShortExact := hS.map_of_exact _
  refine ⟨cokernel φ, cokernel.π φ, quasiIso_g_of_acyclic hS (acyclic_double_id N hi hne),
    inferInstance, ?_, fun j h₀ h₁ ↦ ?_⟩
  · have e : cokernel (φ.f i) ≅ cokernel n := by
      refine cokernel.mapIso _ _ (doubleXIso₀ _ hi) (Iso.refl _) ?_
      simp [φ, mkHomFromDouble_f₀]
    exact P.prop_of_iso (e.symm ≪≫ (IsColimit.coconePointUniqueUpToIso (hSj i).gIsCokernel
      (cokernelIsCokernel (φ.f i))).symm) hN
  · exact (hSj j).isIso_g_iff.2 (isZero_double_X (𝟙 N) hi j h₀ h₁)

variable [P.IsSerreClass]

/-- If the cohomology of `K` in degree `i` and the term `K.X (i - 1)` lie in a Serre class `P`, so
do the cycles of `K` in degree `i`. -/
theorem prop_cycles (K : CochainComplex C ℤ) (i : ℤ) (h : P (K.X (i - 1)))
    (h' : P (K.homology i)) : P (K.cycles i) :=
  P.prop_X₂_of_exact (S := ShortComplex.mk (K.toCycles (i - 1) i) (K.homologyπ i) (by simp))
    (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (i - 1) i (by simp))) h h'

variable {P} in
/-- The terms of a bounded complex with cohomology in a Serre class `P` can be moved into `P` one
degree at a time, from the lowest degree on. -/
private theorem exists_quasiIso_of_lt (hP : ∀ ⦃K M : C⦄ (k : K ⟶ M) [Mono k], P K →
      ∃ (N : C) (n : N ⟶ M), Mono n ∧ P (cokernel n) ∧
        ∀ ⦃T : C⦄ (a : T ⟶ N) (b : T ⟶ K), a ≫ n = b ≫ k → a = 0)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsStrictlyGE a] (hK : ∀ i, P (K.homology i)) (m : ℕ) :
    ∃ (L : CochainComplex C ℤ) (π : K ⟶ L), QuasiIso π ∧ Epi π ∧ ∀ j < a + m, P (L.X j) := by
  induction m with
  | zero =>
    exact ⟨K, 𝟙 K, inferInstance, inferInstance, fun j hj ↦
      P.prop_of_isZero (K.isZero_of_isStrictlyGE a j (by simpa using hj))⟩
  | succ m ih =>
    obtain ⟨L, π, hπ, hπ', hL⟩ := ih
    have hLh : P (L.homology (a + m)) :=
      P.prop_of_iso (isoOfQuasiIsoAt π (a + m)) (hK _)
    obtain ⟨N, n, _, hN, hn⟩ := hP (L.iCycles (a + m))
      (prop_cycles P L _ (hL _ (by lia)) hLh)
    have : Mono (n ≫ L.d (a + m) (a + m + 1)) := Preadditive.mono_of_cancel_zero _ fun g hg ↦
      hn g (L.liftCycles (g ≫ n) (a + m + 1) (by simp) (by simpa using hg)) (by simp)
    obtain ⟨L', π', hπ₁, hπ₂, hi, hj⟩ := exists_quasiIso_of_inf_cycles_eq_bot P L (a + m) n hN
    refine ⟨L', π ≫ π', inferInstance, epi_comp _ _, fun j hj' ↦ ?_⟩
    obtain rfl | h := eq_or_ne j (a + m)
    · exact hi
    · have := hj j h (by push_cast at hj'; lia)
      exact P.prop_of_iso (asIso (π'.f j)) (hL j (by push_cast at hj'; lia))

variable {P} in
/-- Let `P` be a Serre class in an abelian category such that every object `M` has, for each
subobject `K` in `P`, a subobject `N` with `N ∩ K = 0` and `M / N` in `P`.  Then every bounded
complex `K` with cohomology in `P` has a quasi-isomorphism to a complex with terms in `P`,
bounded in the same degrees. -/
theorem exists_quasiIso_forall_prop_X (hP : ∀ ⦃K M : C⦄ (k : K ⟶ M) [Mono k], P K →
      ∃ (N : C) (n : N ⟶ M), Mono n ∧ P (cokernel n) ∧
        ∀ ⦃T : C⦄ (a : T ⟶ N) (b : T ⟶ K), a ≫ n = b ≫ k → a = 0)
    (K : CochainComplex C ℤ) (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]
    (hK : ∀ i, P (K.homology i)) :
    ∃ (L : CochainComplex C ℤ) (π : K ⟶ L), QuasiIso π ∧ L.IsStrictlyGE a ∧ L.IsStrictlyLE b ∧
      ∀ j, P (L.X j) := by
  obtain ⟨L, π, hπ, hπ', hL⟩ := exists_quasiIso_of_lt hP K a hK (b + 1 - a).toNat
  have hz (j) (h : IsZero (K.X j)) : IsZero (L.X j) := IsZero.of_epi (π.f j) h
  have : L.IsStrictlyLE b := (L.isStrictlyLE_iff b).2 fun j hj ↦
    hz j (K.isZero_of_isStrictlyLE b j hj)
  refine ⟨L, π, hπ, (L.isStrictlyGE_iff a).2 fun j hj ↦ hz j (K.isZero_of_isStrictlyGE a j hj),
    this, fun j ↦ ?_⟩
  by_cases hj : b < j
  · exact P.prop_of_isZero (L.isZero_of_isStrictlyLE b j hj)
  · exact hL j (by lia)

end CochainComplex
