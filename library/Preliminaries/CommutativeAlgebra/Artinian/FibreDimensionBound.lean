/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Artinian/FibreDimensionBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# The dimension of an algebra and of its fibres

## Main results

* `Algebra.finite_and_finrank_le_of_finrank_fiber_le`: let `B` be a finite algebra over a field `k`,
  and `A` a `B`-algebra whose fibres over the maximal ideals of `B` have dimension at most `n`. Then
  `dim_k A ≤ n · dim_k B`.

## References

* [Stacks Project, Tag 03J6](https://stacks.math.columbia.edu/tag/03J6)
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Algebra

/-- The dimension of a module which is a quotient of `n` copies of a finite algebra is at
most `n` times the dimension of that algebra. -/
private lemma finrank_le_of_surjective_pi {k B A : Type u} [Field k] [CommRing B] [Algebra k B]
    [AddCommGroup A] [Module B A] [Module k A] [IsScalarTower k B A] [Module.Finite k B] (n : ℕ)
    (f : (Fin n → B) →ₗ[B] A) (hf : Function.Surjective f) :
    Module.finrank k A ≤ n * Module.finrank k B := by
  simpa [Module.finrank_pi_fintype] using
    LinearMap.finrank_le_finrank_of_surjective (f := f.restrictScalars k) hf

open scoped Classical in
private theorem exists_span_eq_top_of_algebraMap_eq_ite_aux {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {n : ℕ} {v : MaximalSpectrum R → Fin n → M}
    {e : MaximalSpectrum R → R}
    (he : ∀ (m j : MaximalSpectrum R), (algebraMap R (Localization.AtPrime j.asIdeal)) (e m) =
      if j = m then 1 else 0) [Fintype (MaximalSpectrum R)] {j : Ideal R} [hj : j.IsMaximal]
    {i : Fin n} :
    let w (i : Fin n) : M := ∑ m : MaximalSpectrum R, e m • v m i
    let m : MaximalSpectrum R := { asIdeal := j, isMaximal := hj }
    (LocalizedModule.mkLinearMap j.primeCompl M) (w i) =
      (LocalizedModule.mkLinearMap j.primeCompl M) (v m i) := by
  intro w m
  classical
  have hsmul (a : R) (z : LocalizedModule j.primeCompl M) :
      a • z = algebraMap R (Localization.AtPrime j) a • z :=
    (IsScalarTower.algebraMap_smul (A := Localization.AtPrime j) a z).symm
  have he' (x : MaximalSpectrum R) :
      algebraMap R (Localization.AtPrime j) (e x) = if m = x then 1 else 0 := by
    simpa [m] using he x m
  simp only [w, map_sum, map_smul, hsmul]
  rw [Finset.sum_eq_single m]
  · simp [he']
  · intro x _ hxm
    simp [he', hxm.symm]
  · simp

open scoped Classical in
private theorem exists_span_eq_top_of_algebraMap_eq_ite {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [IsArtinianRing R] (n : ℕ)
    (v : MaximalSpectrum R → Fin n → M)
    (hv : ∀ (m : MaximalSpectrum R), Submodule.span (Localization.AtPrime m.asIdeal)
    (Set.range fun (i : Fin n) ↦ (LocalizedModule.mkLinearMap m.asIdeal.primeCompl M) (v m i)) = ⊤)
    (e : MaximalSpectrum R → R)
    (he : ∀ (m j : MaximalSpectrum R), (algebraMap R (Localization.AtPrime j.asIdeal)) (e m) =
    if j = m then 1 else 0) : ∃ (v : Fin n → M), Submodule.span R (Set.range v) = ⊤ := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum R)
  let w (i : Fin n) : M := ∑ m : MaximalSpectrum R, e m • v m i
  refine ⟨w, ?_⟩
  apply Submodule.eq_top_of_localization_maximal
    (fun P _ ↦ Localization.AtPrime P) (fun P _ ↦ LocalizedModule P.primeCompl M)
    (fun P _ ↦ LocalizedModule.mkLinearMap P.primeCompl M)
    (N := Submodule.span R (Set.range w)) ?_
  intro j hj
  let m : MaximalSpectrum R := ⟨j, hj⟩
  rw [Submodule.localized'_span]
  have hwi (i : Fin n) :
      LocalizedModule.mkLinearMap j.primeCompl M (w i) =
        LocalizedModule.mkLinearMap j.primeCompl M (v m i) :=
    exists_span_eq_top_of_algebraMap_eq_ite_aux he
  refine eq_top_mono (Submodule.span_le.2 ?_) (hv m)
  rintro x ⟨i, rfl⟩
  change LocalizedModule.mkLinearMap j.primeCompl M (v m i) ∈ _
  rw [← hwi i]
  exact Submodule.subset_span ⟨w i, ⟨i, rfl⟩, rfl⟩

/-- Generating families of `n` elements for all the localizations of a module at the maximal
ideals of an Artinian ring assemble into one global generating family of `n` elements. -/
private lemma exists_span_eq_top_of_localized {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [IsArtinianRing R] (n : ℕ)
    (h : ∀ m : MaximalSpectrum R, ∃ v : Fin n → M,
      Submodule.span (Localization.AtPrime m.asIdeal)
        (Set.range fun i ↦ LocalizedModule.mkLinearMap m.asIdeal.primeCompl M (v i)) = ⊤) :
    ∃ v : Fin n → M, Submodule.span R (Set.range v) = ⊤ := by
  classical
  let : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  choose v hv using h
  let d (m : MaximalSpectrum R) : MaximalSpectrum.PiLocalization R :=
    fun j ↦ if j = m then 1 else 0
  let e (m : MaximalSpectrum R) : R := (MaximalSpectrum.toPiLocalizationEquiv R).symm (d m)
  have he (m j : MaximalSpectrum R) :
      algebraMap R (Localization.AtPrime j.asIdeal) (e m) = if j = m then 1 else 0 := by
    calc
      algebraMap R (Localization.AtPrime j.asIdeal) (e m) =
          MaximalSpectrum.toPiLocalizationEquiv R (e m) j := rfl
      _ = d m j := by
        simpa [e] using congrArg (fun x : MaximalSpectrum.PiLocalization R ↦ x j)
          ((MaximalSpectrum.toPiLocalizationEquiv R).apply_symm_apply (d m))
      _ = if j = m then 1 else 0 := by simp [d]
  exact exists_span_eq_top_of_algebraMap_eq_ite n v hv e he

/-- If every localization of `A` at a maximal ideal of `B` is generated by `n` elements, then the
dimension of `A` over `k` is at most `n` times the dimension of `B`. -/
private lemma finrank_le_of_localized_span {k B A : Type u} [Field k] [CommRing B] [Algebra k B]
    [AddCommGroup A] [Module B A] [Module k A] [IsScalarTower k B A] [IsArtinianRing B]
    [Module.Finite k B] (n : ℕ)
    (h : ∀ m : MaximalSpectrum B, ∃ v : Fin n → A,
      Submodule.span (Localization.AtPrime m.asIdeal)
        (Set.range fun i ↦ LocalizedModule.mkLinearMap m.asIdeal.primeCompl A (v i)) = ⊤) :
    Module.finrank k A ≤ n * Module.finrank k B := by
  obtain ⟨v, hv⟩ := exists_span_eq_top_of_localized n h
  exact finrank_le_of_surjective_pi n (Fintype.linearCombination B v)
    ((span_range_eq_top_iff_surjective_fintypeLinearCombination B v).mp hv)

/-- If the localization `M` of the `B`-module `A` is generated by at most `n` elements, then it is
generated by the images of `n` elements of `A`. -/
private theorem exists_fin_span_localized_eq_top {B R A M : Type*} [CommRing B] [CommRing R]
    [Algebra B R] [AddCommGroup A] [Module B A] [AddCommGroup M] [Module B M] [Module R M]
    [IsScalarTower B R M] (S : Submonoid B) [IsLocalization S R] (f : A →ₗ[B] M)
    [IsLocalizedModule S f] {n : ℕ} (t : Finset M) (ht : t.card ≤ n)
    (hspan : Submodule.span R (t : Set M) = ⊤) :
    ∃ v : Fin n → A, Submodule.span R (Set.range fun i ↦ f (v i)) = ⊤ := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := t) (β := Fin n) (by simpa using ht)
  let w : Fin n → M := Function.extend g (↑) 0
  have h (i : Fin n) : ∃ (a : A) (s : S), s • w i = f a :=
    let ⟨⟨a, s⟩, h⟩ := IsLocalizedModule.surj S f (w i); ⟨a, s, h⟩
  choose a s hs using h
  refine ⟨a, top_le_iff.1 (hspan.ge.trans (Submodule.span_le.2 fun x hx ↦ ?_))⟩
  have hx' : w (g ⟨x, hx⟩) = x := g.injective.extend_apply _ _ _
  refine (Submodule.smul_mem_iff_of_isUnit _
    (IsLocalization.map_units R (s (g ⟨x, hx⟩)))).1 (Submodule.subset_span ⟨g ⟨x, hx⟩, ?_⟩)
  rw [algebraMap_smul]
  exact (hs _).symm.trans (congrArg _ hx')

/-- Nakayama's lemma at a maximal ideal. A bound on the dimension of the fibre of `A` at a maximal
ideal of `B` bounds the number of generators of the localization of `A` there. -/
private lemma exists_localized_span_of_finrank_fiber_le {B A : Type u} [CommRing B] [CommRing A]
    [Algebra B A] [Module.Finite B A] (n : ℕ) (m : MaximalSpectrum B)
    (hfiber : Module.finrank m.asIdeal.ResidueField (m.asIdeal.Fiber A) ≤ n) :
    ∃ v : Fin n → A,
      Submodule.span (Localization.AtPrime m.asIdeal)
        (Set.range fun i ↦ LocalizedModule.mkLinearMap m.asIdeal.primeCompl A (v i)) = ⊤ := by
  classical
  let R := Localization.AtPrime m.asIdeal
  let M := LocalizedModule m.asIdeal.primeCompl A
  let κ := m.asIdeal.ResidueField
  let eLoc : M ≃ₗ[R] R ⊗[B] A :=
    LocalizedModule.equivTensorProduct (R := B) m.asIdeal.primeCompl A
  let eFiber : κ ⊗[R] M ≃ₗ[κ] m.asIdeal.Fiber A :=
    (eLoc.baseChange R κ M (R ⊗[B] A)).trans
      (Algebra.TensorProduct.cancelBaseChange B R κ κ A).toLinearEquiv
  have hfg : (⊤ : Submodule R M).FG := Module.Finite.fg_top
  have hspanFinrank : (⊤ : Submodule R M).spanFinrank ≤ n := by
    calc
      (⊤ : Submodule R M).spanFinrank =
          (⊤ : Submodule κ (κ ⊗[R] (⊤ : Submodule R M))).spanFinrank :=
        (TensorProduct.spanFinrank_top_eq_of_residueField (N := (⊤ : Submodule R M)) hfg).symm
      _ = Module.finrank κ (κ ⊗[R] (⊤ : Submodule R M)) :=
        Module.finrank_eq_spanFinrank_of_free.symm
      _ = Module.finrank κ (κ ⊗[R] M) :=
        (Submodule.topEquiv.baseChange R κ (⊤ : Submodule R M) M).finrank_eq
      _ ≤ n := eFiber.finrank_eq.trans_le hfiber
  obtain ⟨t, ht, htspan⟩ := hfg.exists_span_finset_card_eq_spanFinrank
  exact exists_fin_span_localized_eq_top m.asIdeal.primeCompl _ t (ht.trans_le hspanFinrank) htspan

/-- If the fibres of a `B`-algebra `A` over the maximal ideals of a finite `k`-algebra `B` all
have dimension at most `n`, then `A` is a finite `k`-algebra of dimension at most `n` times the
dimension of `B`. -/
theorem finite_and_finrank_le_of_finrank_fiber_le {k B A : Type u} [Field k] [CommRing B]
    [CommRing A] [Algebra k B] [Algebra B A] [Algebra k A] [IsScalarTower k B A]
    [Module.Finite k B] (n : ℕ)
    (h : ∀ m : MaximalSpectrum B,
      Module.Finite m.asIdeal.ResidueField (m.asIdeal.Fiber A) ∧
        Module.finrank m.asIdeal.ResidueField (m.asIdeal.Fiber A) ≤ n) :
    Module.Finite k A ∧ Module.finrank k A ≤ n * Module.finrank k B := by
  have : IsArtinianRing B := IsArtinianRing.of_finite k B
  have : Algebra.QuasiFinite B A :=
    ⟨fun P hP ↦ (h ⟨P, (IsArtinianRing.isPrime_iff_isMaximal P).mp hP⟩).1⟩
  have : Module.Finite B A := Algebra.QuasiFinite.iff_of_isArtinianRing.mp inferInstance
  have : Module.Finite k A := Module.Finite.trans B A
  exact ⟨inferInstance, finrank_le_of_localized_span n fun m ↦
    exists_localized_span_of_finrank_fiber_le n m (h m).2⟩

end Algebra
