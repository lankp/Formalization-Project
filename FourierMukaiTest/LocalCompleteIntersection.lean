/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.DerivedCohomologyGrowth
import FourierMukai.ForStacks.AlgebraicGeometry.LocalCompleteIntersection
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import StacksFrontier.AlgebraicGeometry.CurveUnitDegree.Basic
import StacksFrontier.AlgebraicGeometry.TwistInvertibleOverBase.Basic
import StacksFrontier.RingTheory.CompleteIntersection.RingMap.Criteria
import StacksFrontier.RingTheory.Dualizing.ArtinianGorensteinSocle
import StacksFrontier.RingTheory.Dualizing.GorensteinLocalCompleteIntersection

/-!
# Examples for the results on local complete intersections

Examples for `AlgebraicGeometry.Scheme.IsLocalCompleteIntersection`,
`AlgebraicGeometry.Scheme.IsLocalCompleteIntersectionOver` and the statement of
[Lan26l, Lemma 5.4].

## Main results

* The spectrum of a field and every affine hypersurface $f = 0$, $f \neq 0$, are local complete
  intersections, also over the field.
* The spectrum of $k[x, y]/(x, y)^2$ is not a local complete intersection, over $k$ or absolutely:
  a local complete intersection over a field is Gorenstein (Stacks, Tag 0DWA), so the maximal
  ideal of this ring, whose square is zero, would be principal.
* [Lan26l, Lemma 5.4] applies to the structure sheaf and $\mathcal{O}(1)$ on the projective line,
  with $d = 1$, and to the zero object.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.4 and Lemma 5.4.
* [Stacks Project, Tag 0DWA](https://stacks.math.columbia.edu/tag/0DWA)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LocalCompleteIntersection MvPolynomial

open scoped ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Fields and hypersurfaces -/

/-- The spectrum of a field is a local complete intersection: its local rings are regular. -/
example (k : Type u) [Field k] : (Spec (CommRingCat.of k)).IsLocalCompleteIntersection :=
  (Scheme.isLocalCompleteIntersection_Spec_iff _).2
    (isLocalCompleteIntersectionRing_of_isRegularRing k)

/-- The spectrum of a field `k` is a local complete intersection over `k`. -/
example (k : Type u) [Field k] :
    Scheme.IsLocalCompleteIntersectionOver k (𝟙 (Spec (CommRingCat.of k))) :=
  (Scheme.isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver k (𝟙 _)).1
    ((Scheme.isLocalCompleteIntersection_Spec_iff _).2
      (isLocalCompleteIntersectionRing_of_isRegularRing k))

/-- A hypersurface $k[x_1, \ldots, x_n]/(f)$ with $f \neq 0$ is a global complete intersection
over $k$: it is zero or of dimension $n - 1$. -/
private theorem isGlobalCompleteIntersection_quotient_span_singleton (k : Type u) [Field k] {n : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    IsGlobalCompleteIntersection k (MvPolynomial (Fin n) k ⧸ Ideal.span {f}) := by
  rcases subsingleton_or_nontrivial (MvPolynomial (Fin n) k ⧸ Ideal.span {f}) with h | h
  · exact Or.inl h
  let g : Fin 1 → MvPolynomial (Fin n) k := fun _ ↦ f
  have hg : Ideal.span (Set.range g) = Ideal.span {f} := by simp [g]
  have hle : ringKrullDim (MvPolynomial (Fin n) k ⧸ Ideal.span {f}) + 1 ≤ n :=
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)).trans
      (by simp)
  have hge := mvpoly_quotient_span_range_ringKrullDim_ge k n 1 g (by rwa [hg])
  rw [hg] at hge
  have hn : 1 ≤ n := by
    by_contra h0
    obtain rfl : n = 0 := by lia
    exact absurd ((add_le_add_left hge 1).trans hle) (by decide)
  refine Or.inr ⟨n, 1, g, Ideal.quotientEquivAlgOfEq k hg.symm, hn, le_antisymm ?_ hge⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  generalize ringKrullDim (MvPolynomial (Fin (m + 1)) k ⧸ Ideal.span {f}) = e at hle
  induction e with
  | bot => exact bot_le
  | coe e =>
    have hle' : e + 1 ≤ (m : ℕ∞) + 1 := by exact_mod_cast hle
    exact_mod_cast (ENat.add_le_add_iff_right (by simp)).1 hle'

/-- An affine hypersurface over a field is a local complete intersection. -/
private theorem isLocalCompleteIntersection_hypersurface (k : Type u) [Field k] {n : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    (Spec (CommRingCat.of
      (MvPolynomial (Fin n) k ⧸ Ideal.span {f}))).IsLocalCompleteIntersection := by
  refine (Scheme.isLocalCompleteIntersection_Spec_iff _).2 fun p _ ↦ ?_
  have key := ((IsLocalCompleteIntersection.tfae k (MvPolynomial (Fin n) k ⧸ Ideal.span {f})).out
    1 2).1 (isGlobalCompleteIntersection_quotient_span_singleton k hf).isLocalCompleteIntersection
  exact (isCompleteIntersection_atPrime_iff_isCompleteIntersectionRing k _ p).1 (key p _)

/-- The structure morphism of the spectrum of a finite type algebra is locally of finite type. -/
private theorem locallyOfFiniteType_Spec_map (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 inferInstance)

/-- An affine hypersurface over a field `k` is a local complete intersection over `k`. -/
example (k : Type u) [Field k] {n : ℕ} {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) :
    Scheme.IsLocalCompleteIntersectionOver k (Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial (Fin n) k ⧸ Ideal.span {f})))) :=
  have := locallyOfFiniteType_Spec_map k (MvPolynomial (Fin n) k ⧸ Ideal.span {f})
  (Scheme.isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver k _).1
    (isLocalCompleteIntersection_hypersurface k hf)

/-! ### The ring $k[x, y]/(x, y)^2$ -/

section FatPoint

variable (k : Type u) [Field k]

/-- The ring $k[x, y]/(x, y)^2$.  An abbreviation, so that it has the instances of a quotient. -/
private abbrev FatPoint : Type u := MvPolynomial (Fin 2) k ⧸ idealOfVars (Fin 2) k ^ 2

private theorem idealOfVars_eq_ker :
    idealOfVars (Fin 2) k = RingHom.ker (constantCoeff (σ := Fin 2) (R := k)) := by
  ext p
  have h := mem_pow_idealOfVars_iff' (σ := Fin 2) (R := k) 1 p
  rw [pow_one] at h
  rw [h, RingHom.mem_ker, constantCoeff_eq]
  refine ⟨fun h ↦ h 0 (by simp), fun h x hx ↦ ?_⟩
  obtain rfl : x = 0 := by simpa [Finsupp.degree_eq_zero_iff] using hx
  exact h

/-- The constant and the linear terms of a polynomial in two variables. -/
private noncomputable def linearTerms :
    MvPolynomial (Fin 2) k →ₐ[k] TrivSqZeroExt k (Fin 2 → k) :=
  aeval fun i ↦ TrivSqZeroExt.inr (Pi.single i 1)

private theorem fst_linearTerms (p : MvPolynomial (Fin 2) k) :
    (linearTerms k p).fst = constantCoeff p := by
  have h : (TrivSqZeroExt.fstHom k k (Fin 2 → k)).comp (linearTerms k) =
      aeval (fun _ ↦ (0 : k)) := by
    ext i
    simp [linearTerms]
  simpa using DFunLike.congr_fun h p

private theorem linearTerms_eq_zero {p : MvPolynomial (Fin 2) k}
    (hp : p ∈ idealOfVars (Fin 2) k ^ 2) : linearTerms k p = 0 := by
  rw [pow_two] at hp
  refine Submodule.mul_induction_on hp (fun a ha b hb ↦ ?_) fun a b ha hb ↦ by
    rw [map_add, ha, hb, add_zero]
  rw [idealOfVars_eq_ker, RingHom.mem_ker, ← fst_linearTerms] at ha hb
  ext <;> simp [ha, hb]

/-- The two variables are not multiples of one element $z \in (x, y)$ modulo $(x, y)^2$. -/
private theorem not_forall_exists_sub_mul_mem {z : MvPolynomial (Fin 2) k}
    (hz : z ∈ idealOfVars (Fin 2) k) :
    ¬ ∀ i, ∃ a, X i - a * z ∈ idealOfVars (Fin 2) k ^ 2 := fun h ↦ by
  rw [idealOfVars_eq_ker, RingHom.mem_ker, ← fst_linearTerms] at hz
  choose a ha using h
  have key (i j : Fin 2) : (Pi.single i 1 : Fin 2 → k) j =
      (linearTerms k (a i)).fst * (linearTerms k z).snd j := by
    have hX : linearTerms k (X i) = TrivSqZeroExt.inr (Pi.single i 1) := by simp [linearTerms]
    have h := congrArg (fun t ↦ t.snd j) (linearTerms_eq_zero k (ha i))
    simpa [map_sub, map_mul, hX, hz, sub_eq_zero] using h
  have h₀₀ := key 0 0
  have h₀₁ := key 0 1
  have h₁₁ := key 1 1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (one_ne_zero (α := Fin 2))] at h₀₀ h₀₁ h₁₁
  grind

private theorem nilradical_fatPoint :
    nilradical (FatPoint k) = (idealOfVars (Fin 2) k).map (Ideal.Quotient.mk _) ∧
      (nilradical (FatPoint k)).IsMaximal := by
  let q := Ideal.Quotient.mk (idealOfVars (Fin 2) k ^ 2)
  have hmax : (idealOfVars (Fin 2) k).IsMaximal := by
    rw [idealOfVars_eq_ker]
    exact RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨C a, constantCoeff_C _ a⟩
  have hm : ((idealOfVars (Fin 2) k).map q).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]
      exact Ideal.pow_le_self two_ne_zero)
  have hle : (idealOfVars (Fin 2) k).map q ≤ nilradical (FatPoint k) :=
    Ideal.map_le_iff_le_comap.2 fun p hp ↦ ⟨2, by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hp 2)⟩
  have := hm.isPrime
  have heq := (nilradical_le_prime ((idealOfVars (Fin 2) k).map q)).antisymm hle
  exact ⟨heq, heq ▸ hm⟩

/-- The ring $k[x, y]/(x, y)^2$ is not Gorenstein: its maximal ideal, whose square is zero, is not
principal (AxiomMath's `Dualizing.IsGorensteinLocalRing.exists_maximalIdeal_eq_span_singleton`). -/
private theorem not_isGorensteinRing_fatPoint : ¬ Dualizing.IsGorensteinRing (FatPoint k) := by
  intro h
  obtain ⟨hnil, hmax⟩ := nilradical_fatPoint k
  have : IsLocalRing (FatPoint k) := IsLocalRing.of_isMaximal_nilradical _
  have : Ring.KrullDimLE 0 (FatPoint k) := Ring.KrullDimLE.of_isMaximal_nilradical _
  have hm : IsLocalRing.maximalIdeal (FatPoint k) =
      (idealOfVars (Fin 2) k).map (Ideal.Quotient.mk _) :=
    (IsLocalRing.eq_maximalIdeal hmax).symm.trans hnil
  have hloc : Dualizing.IsGorensteinLocalRing (FatPoint k) :=
    Dualizing.isGorensteinLocalRing_of_ringEquiv
      (IsLocalization.atUnits (FatPoint k) (IsLocalRing.maximalIdeal (FatPoint k)).primeCompl
        (S := Localization.AtPrime (IsLocalRing.maximalIdeal (FatPoint k)))
        fun x hx ↦ IsLocalRing.notMem_maximalIdeal.1 hx).toRingEquiv (h _)
  obtain ⟨z, hz⟩ := hloc.exists_maximalIdeal_eq_span_singleton
    (ringKrullDimZero_iff_ringKrullDim_eq_zero.1 inferInstance) (by
    rw [hm, ← Ideal.map_pow, Ideal.map_quotient_self])
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hzm : z ∈ idealOfVars (Fin 2) k := by
    have hz' : Ideal.Quotient.mk (idealOfVars (Fin 2) k ^ 2) z ∈
        (idealOfVars (Fin 2) k).map (Ideal.Quotient.mk _) := by
      rw [← hm, hz]
      exact Ideal.mem_span_singleton_self _
    rwa [Ideal.mem_quotient_iff_mem (Ideal.pow_le_self two_ne_zero)] at hz'
  refine not_forall_exists_sub_mul_mem k hzm fun i ↦ ?_
  have hX : Ideal.Quotient.mk (idealOfVars (Fin 2) k ^ 2) (X i) ∈
      IsLocalRing.maximalIdeal (FatPoint k) := by
    rw [hm]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  rw [hz, Ideal.mem_span_singleton'] at hX
  obtain ⟨a, ha⟩ := hX
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨a, Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_sub, map_mul, ha, sub_self])⟩

/-- The spectrum of $k[x, y]/(x, y)^2$ is not a local complete intersection. -/
private theorem not_isLocalCompleteIntersection_fatPoint :
    ¬ (Spec (CommRingCat.of (FatPoint k))).IsLocalCompleteIntersection := fun h ↦ by
  have := locallyOfFiniteType_Spec_map k (FatPoint k)
  have hs := (Scheme.isLocalCompleteIntersection_iff_syntomic k
    (Spec.map (CommRingCat.ofHom (algebraMap k (FatPoint k))))).1 h
  rw [HasRingHomProperty.Spec_iff (P := @Syntomic), CommRingCat.hom_ofHom,
    RingHom.syntomic_iff] at hs
  exact not_isGorensteinRing_fatPoint k (Dualizing.isGorensteinRing_of_isLocalCompleteIntersection
    _ ((RingHom.syntomic_iff_flat_and_isLocalCompleteIntersection _).1 hs).2 fun p _ ↦
      Dualizing.IsRegularLocalRing.isGorensteinLocalRing (Localization.AtPrime p))

/-- The spectrum of $k[x, y]/(x, y)^2$ is not a local complete intersection over $k$. -/
example : ¬ Scheme.IsLocalCompleteIntersectionOver k
    (Spec.map (CommRingCat.ofHom (algebraMap k (FatPoint k)))) := fun h ↦
  have := locallyOfFiniteType_Spec_map k (FatPoint k)
  not_isLocalCompleteIntersection_fatPoint k
    ((Scheme.isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver k _).2 h)

end FatPoint

/-! ### Growth of cohomology -/

/-- A coherent module placed in degree zero is an object of $D^b_{\mathrm{coh}}(X)$. -/
private theorem boundedCoherentDerived_singleFunctor_obj {X : Scheme.{u}} (G : X.Modules)
    [G.IsCoherent] :
    boundedCoherentDerived X ((DerivedCategory.singleFunctor X.Modules 0).obj G) := by
  have hlt (j : ℤ) (hj : j < 0) := DerivedCategory.isZero_of_isGE
    ((DerivedCategory.singleFunctor X.Modules 0).obj G) 0 j hj
  have hgt (j : ℤ) (hj : 0 < j) := DerivedCategory.isZero_of_isLE
    ((DerivedCategory.singleFunctor X.Modules 0).obj G) 0 j hj
  refine ⟨⟨⟨0, hlt⟩, ⟨0, hgt⟩⟩, fun j ↦ ?_⟩
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · exact SheafOfModules.isCoherent_of_isZero (hlt j hj)
  · exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (N := G)
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app G)
  · exact SheafOfModules.isCoherent_of_isZero (hgt j hj)

/-- [Lan26l, Lemma 5.4] for the structure sheaf of the projective line, placed in degree zero, and
$\mathcal{O}(1)$: $\dim_k H^i(\mathbb{P}^1_k, \mathcal{O}(m)) = O(m)$. -/
example (k : Type u) [Field k] (i : ℤ) :
    (fun m : ℕ ↦ (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k))).obj
        (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
          (projectiveSpaceOver 1 (Spec (.of k))).sheaf).obj
            ((DerivedCategory.singleFunctor _ 0).obj
              (Stacks.Ample.unitModule (projectiveSpaceOver 1 (Spec (.of k)))))).obj
          ((DerivedCategory.singleFunctor _ 0).obj (Stacks.Ample.tensorPowModule _
            (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf 1 (Spec (.of k)))
              m))))) : ℝ)) =O[Filter.atTop]
      fun m : ℕ ↦ (m : ℝ) ^ 1 := by
  have := isProper_projectiveSpaceOver 1 (Spec (.of k))
  have : IsLocallyNoetherian (projectiveSpaceOver 1 (Spec (.of k))) :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k))
  have hcoh := Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit
    (projectiveSpaceOver 1 (Spec (.of k)))
  refine (finite_and_isBigO_finrank_derivedCohomologyOverField_tensorPow k _ _ 1 _
    (boundedCoherentDerived_singleFunctor_obj _) ?_ i).2
  exact (congrArg (fun Z : Set _ ↦ topologicalKrullDim Z)
    (Scheme.Modules.derivedSupp_singleFunctor_obj _)).le.trans
      ((topologicalKrullDim_supp_unit _).le.trans
        (by exact_mod_cast topologicalKrullDim_le_one_projectiveSpaceOver_one k))

/-- The hypotheses of [Lan26l, Lemma 5.4] hold for `Spec k` over itself, the structure sheaf and
the zero object, so the lemma has an instance. -/
example (k : Type u) [Field k] (i : ℤ) :
    (fun m : ℕ ↦ (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver (𝟙 (Spec (CommRingCat.of k)))).obj
        (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor
          (Spec (CommRingCat.of k)).sheaf).obj
            (0 : DerivedCategory (Spec (CommRingCat.of k)).Modules)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (Stacks.Ample.tensorPowModule _
            (Stacks.Ample.unitModule (Spec (CommRingCat.of k))) m))))) : ℝ)) =O[Filter.atTop]
      fun m : ℕ ↦ (m : ℝ) ^ 0 := by
  have hz (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor
      (Spec (CommRingCat.of k)).Modules n).obj 0) :=
    (DerivedCategory.homologyFunctor _ n).map_isZero (isZero_zero _)
  refine (finite_and_isBigO_finrank_derivedCohomologyOverField_tensorPow k (𝟙 _) _ 0 0
    ⟨⟨⟨0, fun n _ ↦ hz n⟩, ⟨0, fun n _ ↦ hz n⟩⟩, fun n ↦
      SheafOfModules.isCoherent_of_isZero (hz n)⟩ ?_ i).2
  rw [Scheme.Modules.derivedSupp_eq_empty_of_isZero (isZero_zero _),
    (topologicalKrullDim_eq_bot_iff_isEmpty _).2 (Set.isEmpty_coe_sort.2 rfl)]
  exact bot_le
