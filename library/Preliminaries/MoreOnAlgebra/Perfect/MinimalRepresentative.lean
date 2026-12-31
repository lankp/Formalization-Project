/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/MinimalRepresentative/PrincipalNeighbourhood.lean
StacksFrontier/Homology/Perfect/MinimalRepresentative/ElementarySplitting.lean
StacksFrontier/Homology/Perfect/MinimalRepresentative/TrivialSummands.lean
StacksFrontier/Homology/Perfect/MinimalRepresentative/HomEquations.lean
StacksFrontier/Homology/Perfect/MinimalRepresentative/LocalRing.lean
StacksFrontier/Homology/Perfect/Lifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.DerivedCategories.Embedding.TruncLEDegreewise
public import Preliminaries.MoreOnAlgebra.Perfect.AdaptedBasis
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars

/-!
# Free complexes of minimal rank near a prime

Let `R` be a commutative ring, `p` a prime of `R` and `K` a perfect object of `D(R)`. After
inverting an element outside `p`, `K` is represented by a bounded complex of free modules whose rank
in degree `i` is `dim Hⁱ(K ⊗ᴸ κ(p))`. A bounded below pseudo-coherent `K` with `Hⁱ(K ⊗ᴸ κ(p)) = 0`
for `i < a` is perfect near `p`, with such a complex in degrees `≥ a`.

A bounded above finite free representative is truncated below, where its fibre is exact; bases of
the terms of the fibre adapted to the differentials lift to a neighbourhood of `p`, and the complex
on the part of the bases that maps to the cohomology is the required one.

## Main results

* `DCAG.Perfect.exists_away_bounded_free_complex_representing`: the case of a perfect object.
* `DCAG.Perfect.exists_away_bounded_free_complex_representing_of_fibre_vanishing_below`: the case
  of a bounded below pseudo-coherent object.

## References

* [Stacks Project, Tag 0BCD](https://stacks.math.columbia.edu/tag/0BCD)
* [Stacks Project, Tag 0BYP](https://stacks.math.columbia.edu/tag/0BYP)
-/

@[expose] public section

open CategoryTheory Limits CochainComplex.DerivedExtensionScalars

open scoped TensorProduct

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

variable {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]

/-- The degreewise base change of a complex of `R`-modules to an `R`-algebra `A`. -/
private noncomputable abbrev baseChange (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) : CochainComplex (ModuleCat.{max u v} A) ℤ :=
  ((ModuleCat.extendScalars (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P

/-- The map `x ↦ 1 ⊗ x` from a term of a complex to the term of its base change. -/
private noncomputable def toBaseChange (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ) (x : P.X i) :
    (baseChange.{u, v} A P).X i :=
  (1 : A) ⊗ₜ[R] x

private lemma d_toBaseChange (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (i j : ℤ) (x : P.X i) :
    (baseChange.{u, v} A P).d i j (toBaseChange A P i x) = toBaseChange A P j (P.d i j x) :=
  rfl

/-- The terms of the base change are the tensor products `A ⊗ P.X i`: finite generation, generation
by the elements `1 ⊗ x`, and bases consisting of such elements are the same notions. -/
private lemma baseChange_X (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ) :
    (Module.Finite A ((baseChange.{u, v} A P).X i) ↔ Module.Finite A (A ⊗[R] P.X i)) ∧
      (Submodule.span A (Set.range (toBaseChange.{u, v} A P i)) = ⊤ ↔
        Submodule.span A (Set.range fun x : P.X i ↦ (1 : A) ⊗ₜ[R] x) = ⊤) ∧
      ∀ {ι : Type} (e : ι → P.X i),
        Function.Bijective (Finsupp.linearCombination A (toBaseChange.{u, v} A P i ∘ e)) ↔
          Function.Bijective (Finsupp.linearCombination A fun s ↦ (1 : A) ⊗ₜ[R] e s) := by
  have h : letI := (algebraMap R A).toAlgebra
      (Module.Finite A ((baseChange.{u, v} A P).X i) ↔ Module.Finite A (A ⊗[R] P.X i)) ∧
      (Submodule.span A (Set.range (toBaseChange.{u, v} A P i)) = ⊤ ↔
        Submodule.span A (Set.range fun x : P.X i ↦ (1 : A) ⊗ₜ[R] x) = ⊤) ∧
      ∀ {ι : Type} (e : ι → P.X i),
        Function.Bijective (Finsupp.linearCombination A (toBaseChange.{u, v} A P i ∘ e)) ↔
          Function.Bijective (Finsupp.linearCombination A fun s ↦ (1 : A) ⊗ₜ[R] e s) :=
    ⟨Iff.rfl, Iff.rfl, fun _ ↦ Iff.rfl⟩
  rwa [toAlgebra_algebraMap] at h

/-- The elements `1 ⊗ x` generate the terms of the base change. -/
private lemma span_toBaseChange (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ) :
    Submodule.span A (Set.range (toBaseChange.{u, v} A P i)) = ⊤ := by
  have h := Submodule.baseChange_top (R := R) (M := P.X i) A
  rw [← Submodule.span_univ, Submodule.baseChange_span, Set.image_univ] at h
  exact (baseChange_X A P i).2.1.2 h

/-- Let `P.X j` be finitely presented and free near `p`, and let the elements `1 ⊗ e s` form a basis
of its fibre at `p`. After inverting an element outside `p`, or a multiple of it, the elements
`1 ⊗ e s` form a basis of its base change. -/
private lemma exists_away_bijective_toBaseChange (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (j : ℤ) [Module.FinitePresentation R (P.X j)]
    (hP : (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.freeLocus R (P.X j)) {ι : Type}
    [Finite ι] (e : ι → P.X j) (h : Function.Bijective (Finsupp.linearCombination p.ResidueField
      (toBaseChange.{u, v} p.ResidueField P j ∘ e))) :
    ∃ g ∉ p, ∀ t, g ∣ t → Function.Bijective (Finsupp.linearCombination
      (Localization.Away t) (toBaseChange.{u, v} (Localization.Away t) P j ∘ e)) := by
  have := (Module.mem_freeLocus_iff_tensor _ (Localization.AtPrime p)).1 hP
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] P.X j) := .of_free
  obtain ⟨g, hg, hb⟩ :=
    exists_away_bijective_linearCombination p e (((baseChange_X p.ResidueField P j).2.2 _).1 h)
  exact ⟨g, hg, fun t ht ↦ ((baseChange_X _ P j).2.2 _).2 (hb t ht)⟩

/-- If `P.X j = 0` and the elements `1 ⊗ e s` are linearly independent in its base change to a
field, then they form a basis of its base change to every algebra. -/
private lemma bijective_linearCombination_toBaseChange_of_isZero (κ : Type u) [Field κ]
    [Algebra R κ] (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) {j : ℤ}
    (hz : IsZero (P.X j)) {ι : Type} (e : ι → P.X j)
    (h : LinearIndependent κ (toBaseChange.{u, v} κ P j ∘ e)) :
    Function.Bijective (Finsupp.linearCombination A (toBaseChange.{u, v} A P j ∘ e)) := by
  have hs (A : Type u) [CommRing A] [Algebra R A] : Subsingleton ((baseChange.{u, v} A P).X j) :=
    ModuleCat.subsingleton_of_isZero ((ModuleCat.extendScalars (algebraMap R A)).map_isZero hz)
  have := hs κ
  have := isEmpty_iff.2 fun s ↦ h.ne_zero s (Subsingleton.elim _ _)
  have := hs A
  exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Let `P` be a bounded complex of finitely presented modules that are free near `p`. After
inverting an element outside `p` it is quasi-isomorphic to a complex of free modules whose ranks
are the dimensions of the cohomology of its fibre at `p`. -/
private theorem exists_away_quasiIso_free (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] (hP : ∀ i, Module.FinitePresentation R (P.X i) ∧
      (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.freeLocus R (P.X i)) :
    ∃ f ∉ p, ∃ (Q : CochainComplex (ModuleCat.{max u v} (Localization.Away f)) ℤ)
      (π : baseChange.{u, v} (Localization.Away f) P ⟶ Q), QuasiIso π ∧
        Q.X = fun i ↦ ModuleCat.of (Localization.Away f)
          (ULift.{v} (Fin (Module.finrank p.ResidueField
            ((baseChange.{u, v} p.ResidueField P).homology i)) → Localization.Away f)) := by
  let κ := p.ResidueField
  have hfp (i : ℤ) := (hP i).1
  have (i : ℤ) : Module.Finite κ ((baseChange.{u, v} κ P).X i) :=
    (baseChange_X κ P i).1.2 inferInstance
  obtain ⟨m, β, η, h⟩ := exists_adapted_families (baseChange.{u, v} κ P)
    (toBaseChange.{u, v} κ P) (span_toBaseChange κ P)
  -- the family in degree `j`
  let e (i j : ℤ) := Sum.elim (Sum.elim (P.d i j ∘ β i) (β j)) (η j)
  have he (A : Type u) [CommRing A] [Algebra R A] (i j : ℤ) :
      Sum.elim (Sum.elim ((baseChange.{u, v} A P).d i j ∘ toBaseChange A P i ∘ β i)
        (toBaseChange A P j ∘ β j)) (toBaseChange A P j ∘ η j) = toBaseChange A P j ∘ e i j := by
    ext ((s | s) | s) <;> rfl
  have hκ (j : ℤ) : Function.Bijective
      (Finsupp.linearCombination κ (toBaseChange.{u, v} κ P j ∘ e (j - 1) j)) := by
    rw [← he κ]
    exact h (j - 1) j (by lia)
  choose g hg hbij using fun j ↦
    exists_away_bijective_toBaseChange.{u, v} p P j (hP j).2 (e (j - 1) j) (hκ j)
  refine ⟨∏ i ∈ Finset.Icc a b, g i, fun hm ↦ ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff).1 hm
    exact hg i hi
  refine exists_quasiIso_of_adapted_bases _ (fun i ↦ toBaseChange _ P i ∘ β i)
    (fun i ↦ toBaseChange _ P i ∘ η i) fun i j hij ↦ ?_
  obtain rfl : i = j - 1 := by lia
  rw [he]
  by_cases hj : j ∈ Finset.Icc a b
  · exact hbij j _ (Finset.dvd_prod_of_mem g hj)
  · exact bijective_linearCombination_toBaseChange_of_isZero.{u, v} κ _ P
      (P.isZero_X_of_notMem_Icc a b (by simpa using hj)) (e (j - 1) j) (hκ j).1

/-- A morphism of complexes of modules that is surjective in degree `i` and injective in degree
`i + 1` preserves exactness in degree `i`. -/
private lemma exactAt_of_surjective {S : Type*} [Ring S] {C D : CochainComplex (ModuleCat.{v} S) ℤ}
    (φ : C ⟶ D) (i : ℤ) (hs : Epi (φ.f i)) (hi : Mono (φ.f (i + 1))) (hC : C.ExactAt i) :
    D.ExactAt i := by
  rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hC ⊢
  intro y hy
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hs y
  obtain ⟨z, rfl⟩ := hC x ((ModuleCat.mono_iff_injective _).1 hi
    ((ConcreteCategory.congr_hom (φ.comm i (i + 1)) x).symm.trans (hy.trans (map_zero _).symm)))
  exact ⟨φ.f (i - 1) z, ConcreteCategory.congr_hom (φ.comm (i - 1) i) z⟩

/-- A morphism of complexes of modules that is surjective in degree `i - 1`, bijective in degree `i`
and injective in degree `i + 1` is a quasi-isomorphism in degree `i`. -/
private lemma quasiIsoAt_of_epi_of_isIso_of_mono {S : Type*} [Ring S]
    {C D : CochainComplex (ModuleCat.{v} S) ℤ} (φ : C ⟶ D) (i : ℤ) (h₁ : Epi (φ.f (i - 1)))
    (h₂ : IsIso (φ.f i)) (h₃ : Mono (φ.f (i + 1))) : QuasiIsoAt φ i := by
  rw [quasiIsoAt_iff' φ (i - 1) i (i + 1) (by simp) (by simp)]
  have : Epi (((HomologicalComplex.shortComplexFunctor' _ _ (i - 1) i (i + 1)).map φ).τ₁) := h₁
  have : IsIso (((HomologicalComplex.shortComplexFunctor' _ _ (i - 1) i (i + 1)).map φ).τ₂) := h₂
  have : Mono (((HomologicalComplex.shortComplexFunctor' _ _ (i - 1) i (i + 1)).map φ).τ₃) := h₃
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono _

/-- Truncating below a degree `n` does not change the dimensions of the cohomology of the base
change to a field, if that cohomology vanishes in the degrees `≤ n`. -/
private lemma finrank_homology_baseChange_truncGE (κ : Type u) [Field κ] [Algebra R κ]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (n : ℤ)
    (h : ∀ i ≤ n, IsZero ((baseChange.{u, v} κ P).homology i)) (i : ℤ) :
    Module.finrank κ ((baseChange.{u, v} κ (P.truncGE n)).homology i) =
      Module.finrank κ ((baseChange.{u, v} κ P).homology i) := by
  let G := ModuleCat.extendScalars.{u, u, max u v} (algebraMap R κ)
  have := Functor.preservesEpimorphisms_of_adjunction
    (ModuleCat.extendRestrictScalarsAdj.{max u v, u, u} (algebraMap R κ))
  let φ := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (P.πTruncGE n)
  have he (j : ℤ) : Epi (φ.f j) :=
    have : Epi ((P.πTruncGE n).f j) :=
      inferInstanceAs (Epi ((HomologicalComplex.πTruncGE P (ComplexShape.embeddingUpIntGE n)).f j))
    inferInstanceAs (Epi (G.map ((P.πTruncGE n).f j)))
  have hiso (j : ℤ) (hj : n < j) : IsIso (φ.f j) :=
    have : IsIso ((P.πTruncGE n).f j) := P.isIso_πTruncGE_f _
      (show (ComplexShape.embeddingUpIntGE n).f (j - n).natAbs = j by
        rw [ComplexShape.embeddingUpIntGE_f, Int.natAbs_of_nonneg (by lia), add_sub_cancel])
      (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff, Int.natAbs_eq_zero]; lia)
    inferInstanceAs (IsIso (G.map ((P.πTruncGE n).f j)))
  rcases lt_or_ge n i with hi | hi
  · have := hiso (i + 1) (by lia)
    have : QuasiIsoAt φ i :=
      quasiIsoAt_of_epi_of_isIso_of_mono φ i (he (i - 1)) (hiso i hi) inferInstance
    exact (isoOfQuasiIsoAt φ i).toLinearEquiv.finrank_eq.symm
  · have h₁ := h i hi
    have h₂ : IsZero ((baseChange.{u, v} κ (P.truncGE n)).homology i) := by
      rw [← HomologicalComplex.exactAt_iff_isZero_homology] at h₁ ⊢
      rcases hi.lt_or_eq with hi | rfl
      · exact .of_isZero (G.map_isZero ((P.truncGE n).isZero_of_isStrictlyGE n i hi))
      · have := hiso (i + 1) (by lia)
        exact exactAt_of_surjective φ i (he i) inferInstance h₁
    have := ModuleCat.subsingleton_of_isZero h₁
    have := ModuleCat.subsingleton_of_isZero h₂
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

/-- A bounded above complex of projective modules computes derived extension of scalars. -/
private noncomputable def derivedExtensionScalarsIso (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ i, Projective (P.X i)] {K : DerivedCategory (ModuleCat.{max u v} R)}
    (e : DerivedCategory.Q.obj P ≅ K) :
    (totalDerivedExtensionScalars.{u, u, v} (algebraMap R A)).functor.obj K ≅
      DerivedCategory.Q.obj (baseChange.{u, v} A P) :=
  have := (totalDerivedExtensionScalars.{u, u, v}
    (algebraMap R A)).comparison_isIso_of_projective P b
  (totalDerivedExtensionScalars.{u, u, v} (algebraMap R A)).functor.mapIso e.symm ≪≫
    @asIso _ _ _ _ ((totalDerivedExtensionScalars.{u, u, v} (algebraMap R A)).comparison.app P) this

/-- A bounded above complex `P` of projective modules that represents `K` computes the cohomology of
the derived extension of scalars. -/
private noncomputable def homologyExtendScalarsIso (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    [∀ i, Projective (P.X i)] {K : DerivedCategory (ModuleCat.{max u v} R)}
    (e : DerivedCategory.Q.obj P ≅ K) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj
        ((totalDerivedExtensionScalars.{u, u, v} (algebraMap R A)).functor.obj K) ≅
      (baseChange.{u, v} A P).homology i :=
  (DerivedCategory.homologyFunctor _ i).mapIso (derivedExtensionScalarsIso A P b e) ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _

/-- If `P.X i = 0`, then the base change of `P` has no cohomology in degree `i`. -/
private lemma isZero_homology_baseChange (A : Type u) [CommRing A] [Algebra R A]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) {i : ℤ} (h : IsZero (P.X i)) :
    IsZero ((baseChange.{u, v} A P).homology i) :=
  (HomologicalComplex.ExactAt.of_isZero
    ((ModuleCat.extendScalars (algebraMap R A)).map_isZero h)).isZero_homology

/-- Let `P` be a complex of finite free modules whose fibre at `p` has no cohomology in degree `m`.
The terms of its truncation in the degrees `≥ m + 1` are finitely presented and free near `p`. -/
private lemma truncGE_X_mem_freeLocus (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (m : ℤ)
    (hP : ∀ j : ℤ, Module.Finite R (P.X j) ∧ Module.Free R (P.X j))
    (h₀ : IsZero ((baseChange.{u, v} p.ResidueField P).homology m)) (i : ℤ) :
    Module.FinitePresentation R ((P.truncGE (m + 1)).X i) ∧
      (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.freeLocus R ((P.truncGE (m + 1)).X i) := by
  have hQ {M N : ModuleCat.{max u v} R} (e : N ≅ M) (hM : Module.FinitePresentation R M ∧
      (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.freeLocus R M) :
      Module.FinitePresentation R N ∧ (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈
        Module.freeLocus R N :=
    have := hM.1
    ⟨.of_equiv e.toLinearEquiv.symm, Module.freeLocus_congr e.toLinearEquiv ▸ hM.2⟩
  have hF (M : ModuleCat.{max u v} R) [Module.Finite R M] [Module.Projective R M] :
      Module.FinitePresentation R M ∧ (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈
        Module.freeLocus R M :=
    ⟨Module.finitePresentation_of_projective _ _,
      (Module.freeLocus_eq_univ (R := R) (M := M)).symm ▸ Set.mem_univ _⟩
  rcases lt_trichotomy i (m + 1) with hi | rfl | hi
  · have := ModuleCat.subsingleton_of_isZero
      ((P.truncGE (m + 1)).isZero_of_isStrictlyGE (m + 1) i hi)
    exact hF _
  · exact hQ (P.truncGEXIsoOpcycles (m + 1)) (mem_freeLocus_opcycles.{u, v} p P m hP h₀)
  · have := (hP i).1
    have := (hP i).2
    exact hQ (P.truncGEXIso (m + 1) i hi) (hF _)

/-- Let `P` be a bounded above complex of projective modules that represents `K`, and let `K` have
no cohomology below the degree `c ≥ n`. After inverting `f`, the truncation of `P` in the degrees
`≥ n` represents `K`. -/
private lemma nonempty_iso_baseChange_truncGE (f : R)
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (b n c : ℤ) (hc : n ≤ c) [P.IsStrictlyLE b]
    [∀ i, Projective (P.X i)] {K : DerivedCategory (ModuleCat.{max u v} R)} [K.IsGE c]
    (e : DerivedCategory.Q.obj P ≅ K) :
    Nonempty ((totalDerivedExtensionScalars.{u, u, v}
      (algebraMap R (Localization.Away f))).functor.obj K ≅
        DerivedCategory.Q.obj (baseChange.{u, v} (Localization.Away f) (P.truncGE n))) := by
  let F := ModuleCat.extendScalars.{u, u, max u v} (algebraMap R (Localization.Away f))
  have := (extendScalars_away_exact.{u, v} f).2.1
  have := (extendScalars_away_exact.{u, v} f).2.2
  have : QuasiIso (P.πTruncGE n) := by
    rw [CochainComplex.quasiIso_πTruncGE_iff]
    have := DerivedCategory.TStructure.t.isGE_of_iso e.symm c
    have := (DerivedCategory.isGE_Q_obj_iff P c).1 this
    exact P.isGE_of_ge n c hc
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (P.πTruncGE n)) :=
    inferInstance
  exact ⟨derivedExtensionScalarsIso (Localization.Away f) P b e ≪≫
    asIso (DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (P.πTruncGE n)))⟩

/-- A bounded complex of finite free modules is perfect. -/
private lemma isPerfect_of_iso_free {S : Type u} [CommRing S]
    (Q : CochainComplex (ModuleCat.{max u v} S) ℤ) (a b : ℤ) (ha : Q.IsStrictlyGE a)
    (hb : Q.IsStrictlyLE b) {n : ℤ → ℕ}
    (e : ∀ i, Q.X i ≅ ModuleCat.of S (ULift.{v} (Fin (n i) → S)))
    {K : DerivedCategory (ModuleCat.{max u v} S)} (eK : K ≅ DerivedCategory.Q.obj Q) :
    IsPerfect K := by
  have hfin (i : ℤ) : finiteProjective S (Q.X i) :=
    (finiteProjective _).prop_of_iso (e i).symm
      ⟨inferInstanceAs (Module.Finite _ (ULift.{v} (Fin _ → S))),
        inferInstanceAs (Module.Projective _ (ULift.{v} (Fin _ → S)))⟩
  exact ⟨Q, a, b, ha, hb, fun i ↦ (hfin i).1, fun i ↦ (hfin i).2, ⟨eK⟩⟩

/-- **Stacks 0BYP.** Let `R` be a commutative ring, `p` a prime of `R` and `K` a pseudo-coherent
object of `D(R)` which is bounded below. Set `dᵢ = dim_{κ(p)} Hⁱ(K ⊗ᴸ_R κ(p))`. If `dᵢ = 0` for
all `i < a`, then there is an `f ∈ R` outside `p` such that `K ⊗ᴸ_R R_f` is perfect and is
represented by a complex over `R_f` concentrated in degrees `[a, b]` whose term in degree `i` is
free of rank exactly `dᵢ`. -/
@[stacks 0BYP]
theorem exists_away_bounded_free_complex_representing_of_fibre_vanishing_below
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (K : DerivedCategory (ModuleCat.{max v u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hbounded : ∃ c : ℤ, K.IsGE c) (a : ℤ) :
    let k := p.ResidueField
    let H := fun i : ℤ ↦
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj
        ((totalDerivedExtensionScalars.{u, u, v} (algebraMap R k)).functor.obj K)
    (∀ i : ℤ, i < a → IsZero (H i)) →
      ∃ f : R, f ∉ p ∧
        let Kf := (totalDerivedExtensionScalars.{u, u, v}
          (algebraMap R (Localization.Away f))).functor.obj K
        IsPerfect Kf ∧
          ∃ (P : CochainComplex (ModuleCat.{max v u} (Localization.Away f)) ℤ) (b : ℤ),
            P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
              (∀ i : ℤ, Nonempty (P.X i ≅ ModuleCat.of (Localization.Away f)
                (ULift.{v} (Fin (Module.finrank k (H i)) → Localization.Away f)))) ∧
              Nonempty (DerivedCategory.Q.obj P ≅ Kf) := by
  intro k H hH
  obtain ⟨P, hP, ⟨eP⟩⟩ := hK
  obtain ⟨b, _⟩ := hP.upperBound
  obtain ⟨c, _⟩ := hbounded
  have hfree (i : ℤ) := (hP.finiteFree i).2
  have hproj (i : ℤ) : Projective (P.X i) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis R _)
  let e (i : ℤ) : H i ≅ (baseChange.{u, v} k P).homology i := homologyExtendScalarsIso k P b eP i
  -- truncate `P` in degree `m + 1`, where the cohomology of `P` and of the fibre vanish
  let m := min a c - 2
  have h₀ (i : ℤ) (hi : i ≤ m + 1) : IsZero ((baseChange.{u, v} k P).homology i) :=
    (hH i (by lia)).of_iso (e i).symm
  have hr := finrank_homology_baseChange_truncGE.{u, v} k P (m + 1) h₀
  have hP' := truncGE_X_mem_freeLocus.{u, v} p P m hP.finiteFree (h₀ m (by lia))
  obtain ⟨f, hf, Q, π, hπ, hQ⟩ := exists_away_quasiIso_free.{u, v} p (P.truncGE (m + 1)) (m + 1)
    b hP'
  have eQ (i : ℤ) : Q.X i ≅ ModuleCat.of (Localization.Away f)
      (ULift.{v} (Fin (Module.finrank k (H i)) → Localization.Away f)) :=
    eqToIso ((congrFun hQ i).trans (by rw [(e i).toLinearEquiv.finrank_eq, ← hr i]))
  have hz (i : ℤ) (hi : IsZero (H i)) : IsZero (Q.X i) := by
    have := ModuleCat.subsingleton_of_isZero hi
    have h : Module.finrank k (H i) = 0 := Module.finrank_zero_of_subsingleton
    exact .of_iso (by rw [h]; exact ModuleCat.isZero_of_subsingleton _) (eQ i)
  have hGE : Q.IsStrictlyGE a := (Q.isStrictlyGE_iff a).2 fun i hi ↦ hz i (hH i hi)
  have hLE : Q.IsStrictlyLE b := (Q.isStrictlyLE_iff b).2 fun i hi ↦
    hz i (.of_iso (isZero_homology_baseChange k P (P.isZero_of_isStrictlyLE b i hi)) (e i))
  obtain ⟨eT⟩ := nonempty_iso_baseChange_truncGE.{u, v} f P b (m + 1) c (by lia) eP
  have eK := eT ≪≫ asIso (DerivedCategory.Q.map π)
  exact ⟨f, hf, isPerfect_of_iso_free.{u, v} Q a b hGE hLE eQ eK, Q, b, hGE, hLE, fun i ↦ ⟨eQ i⟩,
    ⟨eK.symm⟩⟩

/-- **Stacks 0BCD.** Let `R` be a commutative ring, `p` a prime of `R` and `K` a perfect object of
`D(R)`. The dimensions `dᵢ = dim_{κ(p)} Hⁱ(K ⊗ᴸ_R κ(p))` are finite and only finitely many of them
are nonzero, and there is an `f ∈ R` outside `p` together with a strictly bounded complex over
`R_f` whose term in degree `i` is free of rank exactly `dᵢ` and which represents
`K ⊗ᴸ_R R_f`. -/
@[stacks 0BCD]
theorem exists_away_bounded_free_complex_representing
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (K : DerivedCategory (ModuleCat.{max v u} R)) (hK : IsPerfect K) :
    let k := p.ResidueField
    let H := fun i : ℤ ↦
      (DerivedCategory.homologyFunctor (ModuleCat.{max v u} k) i).obj
        ((totalDerivedExtensionScalars.{u, u, v} (algebraMap R k)).functor.obj K)
    (∀ i, Module.Finite k (H i)) ∧
      {i | Module.finrank k (H i) ≠ 0}.Finite ∧
      ∃ f : R, f ∉ p ∧
        ∃ (P : CochainComplex (ModuleCat.{max v u} (Localization.Away f)) ℤ) (a b : ℤ),
          P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
            (∀ i, Nonempty (P.X i ≅ ModuleCat.of (Localization.Away f)
              (ULift.{v} (Fin (Module.finrank k (H i)) → Localization.Away f)))) ∧
            Nonempty ((DerivedCategory.Q).obj P ≅
              (totalDerivedExtensionScalars.{u, u, v}
                (algebraMap R (Localization.Away f))).functor.obj K) := by
  intro k H
  have hpc := isPseudoCoherent_of_isPerfect K hK
  obtain ⟨P, a, b, _, _, hfin, hproj, ⟨eP⟩⟩ := hK
  have hproj' (i : ℤ) : Projective (P.X i) := (IsProjective.iff_projective _).1 (hproj i)
  let e (i : ℤ) : H i ≅ (baseChange.{u, v} k P).homology i :=
    homologyExtendScalarsIso k P b eP.symm i
  have hz (i : ℤ) (hi : IsZero (P.X i)) : IsZero (H i) :=
    .of_iso (isZero_homology_baseChange k P hi) (e i)
  obtain ⟨f, hf, -, Q, b', hQ⟩ :=
    exists_away_bounded_free_complex_representing_of_fibre_vanishing_below.{u, v} p K hpc
      ⟨a, DerivedCategory.TStructure.t.isGE_of_iso eP.symm a⟩ a
      fun i hi ↦ hz i (P.isZero_of_isStrictlyGE a i hi)
  refine ⟨fun i ↦ ?_, (Set.finite_Icc a b).subset fun i hi ↦ ?_, f, hf, Q, a, b', hQ⟩
  · have := (baseChange_X k P i).1.2 inferInstance
    have : Module.Finite k ((baseChange.{u, v} k P).homology i) :=
      PseudoCoherence.finite_homology_of_finite_X _ i
    exact .equiv (e i).toLinearEquiv.symm
  · by_contra h
    have := ModuleCat.subsingleton_of_isZero (hz i (P.isZero_X_of_notMem_Icc a b h))
    exact hi Module.finrank_zero_of_subsingleton

end DCAG.Perfect
