/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/GradedFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.MvPolynomial.WeightedGradedPieces
import Mathlib.RingTheory.Smooth.Quotient

/-!
# Finite presentation of graded modules flat over a local ring

Let `R` be a local ring with maximal ideal `𝔪` and let `S = R[x_1, …, x_n]` be graded by positive
weights `w_i = deg(x_i)`, that is, by `MvPolynomial.weightedHomogeneousSubmodule R w`. A graded
`S`-module `M` is given by a family `𝓜 : ℤ → Submodule R M` with `SetLike.GradedSMul` and
`DirectSum.Decomposition 𝓜`. If `M` is finite over `S` and flat over `R`, then `M` is a finitely
presented `S`-module.

## Main results

* `finitePresentation_of_finite_flat_of_isLocalRing`: a graded module over `S` that is finite
  over `S` and flat over the local ring `R` is finitely presented.

## References

* [Stacks Project, Tag 053C](https://stacks.math.columbia.edu/tag/053C)
-/

@[expose] public section

open MvPolynomial

section Generators

variable {R : Type*} [CommRing R] {n r : ℕ}
  {M : Type*} [AddCommGroup M] [Module (MvPolynomial (Fin n) R) M]

/-- Let `I` be a maximal ideal of `R` and `J = IS`. Every submodule `K` of `S^r` contains a finite
set `G` with `K ≤ span S G ⊔ J • S^r`. -/
private lemma exists_finset_le_span_sup_smul_top (I : Ideal R) [I.IsMaximal]
    (K : Submodule (MvPolynomial (Fin n) R) (Fin r → MvPolynomial (Fin n) R)) :
    ∃ G : Finset (Fin r → MvPolynomial (Fin n) R), ↑G ⊆ (K : Set (Fin r → MvPolynomial (Fin n) R)) ∧
      K ≤ Submodule.span (MvPolynomial (Fin n) R) G ⊔
        I.map (algebraMap R (MvPolynomial (Fin n) R)) • ⊤ := by
  classical
  set S := MvPolynomial (Fin n) R
  set J : Ideal S := I.map (algebraMap R S)
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  have : IsNoetherianRing (S ⧸ J) :=
    isNoetherianRing_of_ringEquiv _ (quotientEquivQuotientMvPolynomial I).toRingEquiv
  have : IsNoetherian (S ⧸ J) ((Fin r → S) ⧸ J • (⊤ : Submodule S (Fin r → S))) :=
    have := Module.Finite.of_restrictScalars_finite S (S ⧸ J)
      ((Fin r → S) ⧸ J • (⊤ : Submodule S (Fin r → S)))
    isNoetherian_of_isNoetherianRing_of_finite _ _
  let N := K.map (J • (⊤ : Submodule S (Fin r → S))).mkQ
  have hfg : N.FG := by
    have h := (IsNoetherian.noetherian (Submodule.span (S ⧸ J)
      (SetLike.coe N))).restrictScalars_of_surjective (R := S) Ideal.Quotient.mk_surjective
    rwa [Submodule.restrictScalars_span _ _ Ideal.Quotient.mk_surjective, Submodule.span_eq] at h
  obtain ⟨T, hT⟩ := hfg
  obtain ⟨G, hGK, rfl⟩ := Finset.subset_set_image_iff.mp
    ((Submodule.subset_span (R := S)).trans_eq (congrArg SetLike.coe hT))
  refine ⟨G, hGK, ?_⟩
  rw [Finset.coe_image, ← Submodule.map_span] at hT
  simpa [Submodule.comap_map_eq, sup_comm] using (Submodule.map_le_iff_le_comap.mp hT.ge)

/-- Let `J = IS` for an ideal `I` of `R`. If `M` is flat over `R` and `F : S^r → M` is surjective,
then `ker F ⊓ J • S^r ≤ J • ker F`. -/
private lemma ker_inf_map_smul_top_le [Module R M] [IsScalarTower R (MvPolynomial (Fin n) R) M]
    [Module.Flat R M] (I : Ideal R)
    {F : (Fin r → MvPolynomial (Fin n) R) →ₗ[MvPolynomial (Fin n) R] M}
    (hF : Function.Surjective F) :
    LinearMap.ker F ⊓ I.map (algebraMap R (MvPolynomial (Fin n) R)) • ⊤ ≤
      I.map (algebraMap R (MvPolynomial (Fin n) R)) • LinearMap.ker F := by
  rintro z ⟨hzK, hz⟩
  have hz' : z ∈ I • (⊤ : Submodule R (Fin r → MvPolynomial (Fin n) R)) := by
    have h := (Ideal.smul_restrictScalars I
      (⊤ : Submodule (MvPolynomial (Fin n) R) (Fin r → MvPolynomial (Fin n) R))).le
    rw [Submodule.restrictScalars_top] at h
    exact h hz
  exact (Ideal.smul_restrictScalars I (LinearMap.ker F)).ge
    ((LinearMap.ker_inf_smul_top_eq_smul_of_flat I (F.restrictScalars R) hF).le ⟨hzK, hz'⟩)

/-- Let `R` be local and `J = 𝔪S`. If `M` is flat over `R` and `F : S^r → M` is surjective, then
`K = ker F` contains a finite set `G` with `K ≤ span S G ⊔ J • K`. -/
private lemma exists_finset_ker_le_span_sup_smul_ker [IsLocalRing R] [Module R M]
    [IsScalarTower R (MvPolynomial (Fin n) R) M] [Module.Flat R M]
    {F : (Fin r → MvPolynomial (Fin n) R) →ₗ[MvPolynomial (Fin n) R] M}
    (hF : Function.Surjective F) :
    ∃ G : Finset (Fin r → MvPolynomial (Fin n) R), (∀ g ∈ G, g ∈ LinearMap.ker F) ∧
      LinearMap.ker F ≤ Submodule.span (MvPolynomial (Fin n) R) G ⊔
        (IsLocalRing.maximalIdeal R).map (algebraMap R (MvPolynomial (Fin n) R)) •
          LinearMap.ker F := by
  obtain ⟨G, hG, hle⟩ :=
    exists_finset_le_span_sup_smul_top (IsLocalRing.maximalIdeal R) (LinearMap.ker F)
  refine ⟨G, hG, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, p, hp, rfl⟩ := Submodule.mem_sup.mp (hle hx)
  have hpK : p ∈ LinearMap.ker F :=
    ((LinearMap.ker F).add_mem_iff_right (Submodule.span_le.mpr hG hs)).mp hx
  exact Submodule.add_mem_sup hs (ker_inf_map_smul_top_le _ hF ⟨hpK, hp⟩)

end Generators

section Components

variable {R : Type*} [CommRing R] {n r : ℕ} (w : Fin n → ℤ) (deg : Fin r → ℤ)

/-- The degree `e` component of `S^r` for the grading in which the `i`-th basis vector has degree
`deg i`: the `i`-th coordinate of the image of `x` is the component of `x i` of degree
`e - deg i`. -/
private noncomputable def shiftedComponent (e : ℤ) :
    (Fin r → MvPolynomial (Fin n) R) →ₗ[R] (Fin r → MvPolynomial (Fin n) R) :=
  LinearMap.pi fun i ↦ weightedHomogeneousComponent w (e - deg i) ∘ₗ LinearMap.proj i

private lemma shiftedComponent_apply (e : ℤ) (x : Fin r → MvPolynomial (Fin n) R) (i : Fin r) :
    shiftedComponent w deg e x i = weightedHomogeneousComponent w (e - deg i) (x i) :=
  rfl

/-- Every element of `S^r` is a finite sum of components. -/
private lemma exists_sum_shiftedComponent_eq (x : Fin r → MvPolynomial (Fin n) R) :
    ∃ D : Finset ℤ, ∑ e ∈ D, shiftedComponent w deg e x = x := by
  classical
  have hfin (i : Fin r) : (Function.support
      fun e ↦ weightedHomogeneousComponent w (e - deg i) (x i)).Finite :=
    (weightedHomogeneousComponent_finsupp (w := w) (x i)).preimage
      (Equiv.subRight (deg i)).injective.injOn
  refine ⟨Finset.univ.biUnion fun i ↦ (hfin i).toFinset, funext fun i ↦ ?_⟩
  simp only [Finset.sum_apply, shiftedComponent_apply]
  rw [← finsum_eq_sum_of_support_subset]
  · exact (finsum_comp_equiv (Equiv.subRight (deg i))
      (f := fun e ↦ weightedHomogeneousComponent w e (x i))).trans
      (sum_weightedHomogeneousComponent w (x i))
  · intro e he
    simpa using ⟨i, he⟩

/-- A component is its own component of the same degree. -/
private lemma shiftedComponent_shiftedComponent (e : ℤ) (x : Fin r → MvPolynomial (Fin n) R) :
    shiftedComponent w deg e (shiftedComponent w deg e x) = shiftedComponent w deg e x :=
  funext fun i ↦ weightedHomogeneousComponent_eq_self
    (weightedHomogeneousComponent_isWeightedHomogeneous _ (x i))

/-- If `x` is homogeneous of degree `d`, the degree `e` component of `p • x` is the degree
`e - d` component of `p` acting on `x`. -/
private lemma decompose_smul_eq_weightedHomogeneousComponent_smul
    {M : Type*} [AddCommGroup M] [Module (MvPolynomial (Fin n) R) M] [Module R M]
    (𝓜 : ℤ → Submodule R M) [SetLike.GradedSMul (weightedHomogeneousSubmodule R w) 𝓜]
    [DirectSum.Decomposition 𝓜] {d : ℤ} {x : M} (hx : x ∈ 𝓜 d) (p : MvPolynomial (Fin n) R)
    (e : ℤ) :
    (DirectSum.decompose 𝓜 (p • x) e : M) = weightedHomogeneousComponent w (e - d) p • x := by
  let := weightedDecomposition R w
  rw [gradedPiece_decompose_smul_of_mem R w M 𝓜 hx p e]
  exact congrArg (· • x) (weightedDecomposition.decompose'_apply R w p (e - d))

/-- The degree `e` component of `c • h`, for `h` homogeneous of degree `d`, is a multiple of
`h`. -/
private lemma shiftedComponent_smul (c : MvPolynomial (Fin n) R) (d e : ℤ)
    (x : Fin r → MvPolynomial (Fin n) R) :
    shiftedComponent w deg e (c • shiftedComponent w deg d x) =
      weightedHomogeneousComponent w (e - d) c • shiftedComponent w deg d x := by
  let := weightedGradedAlgebra R w
  funext i
  have h := decompose_smul_eq_weightedHomogeneousComponent_smul w (weightedHomogeneousSubmodule R w)
    (weightedHomogeneousComponent_mem w (x i) (d - deg i)) c (e - deg i)
  rw [sub_sub_sub_cancel_right] at h
  exact (weightedDecomposition.decompose'_apply R w _ _).symm.trans h

/-- The span of homogeneous elements contains the components of its elements. -/
private lemma shiftedComponent_mem_span {G : Set (Fin r → MvPolynomial (Fin n) R)}
    (hG : ∀ g ∈ G, ∃ d x, g = shiftedComponent w deg d x) (e : ℤ)
    {s : Fin r → MvPolynomial (Fin n) R} (hs : s ∈ Submodule.span (MvPolynomial (Fin n) R) G) :
    shiftedComponent w deg e s ∈ Submodule.span (MvPolynomial (Fin n) R) G := by
  induction hs using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul_mem c g hg =>
    obtain ⟨d, x, rfl⟩ := hG g hg
    rw [shiftedComponent_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hg)

variable {w deg} {M : Type*} [AddCommGroup M] [Module (MvPolynomial (Fin n) R) M] [Module R M]
  (𝓜 : ℤ → Submodule R M) [SetLike.GradedSMul (weightedHomogeneousSubmodule R w) 𝓜]
  [DirectSum.Decomposition 𝓜] {m : Fin r → M} (hm : ∀ i, m i ∈ 𝓜 (deg i))

include hm

/-- The map `S^r → M` given by homogeneous elements `m i` of degree `deg i` commutes with taking
components. -/
private lemma decompose_linearCombination (e : ℤ) (x : Fin r → MvPolynomial (Fin n) R) :
    (DirectSum.decompose 𝓜 (Fintype.linearCombination (MvPolynomial (Fin n) R) m x) e : M) =
      Fintype.linearCombination (MvPolynomial (Fin n) R) m (shiftedComponent w deg e x) := by
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, DirectSum.decompose_sum,
    DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦
    decompose_smul_eq_weightedHomogeneousComponent_smul w 𝓜 (hm i) (x i) e

/-- The kernel of `S^r → M` contains the components of its elements. -/
private lemma shiftedComponent_mem_ker (e : ℤ) {x : Fin r → MvPolynomial (Fin n) R}
    (hx : x ∈ LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin n) R) m)) :
    shiftedComponent w deg e x ∈
      LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin n) R) m) := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← decompose_linearCombination (w := w) 𝓜 hm, hx, DirectSum.decompose_zero,
    DFinsupp.zero_apply, ZeroMemClass.coe_zero]

/-- Suppose that the weights are positive, that `S^r → M` is surjective and that `𝓜 e` is a
finitely presented `R`-module. Then the degree `e` components of the elements of the kernel form a
finitely generated `R`-module. -/
private lemma fg_map_shiftedComponent_ker [IsScalarTower R (MvPolynomial (Fin n) R) M]
    (hw : ∀ i, 0 < w i)
    (hF : Function.Surjective (Fintype.linearCombination (MvPolynomial (Fin n) R) m)) (e : ℤ)
    [Module.FinitePresentation R (𝓜 e)] :
    (((LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin n) R) m)).restrictScalars R).map
      (shiftedComponent w deg e)).FG := by
  set F := Fintype.linearCombination (MvPolynomial (Fin n) R) m
  let ι : (Π i, weightedHomogeneousSubmodule R w (e - deg i)) →ₗ[R]
      (Fin r → MvPolynomial (Fin n) R) :=
    LinearMap.pi fun i ↦ Submodule.subtype _ ∘ₗ LinearMap.proj i
  have hι (s) : shiftedComponent w deg e (ι s) = ι s :=
    funext fun i ↦ weightedHomogeneousComponent_eq_self (s i).2
  have hFι (s) : (DirectSum.decompose 𝓜 (F (ι s)) e : M) = F (ι s) := by
    rw [decompose_linearCombination (w := w) 𝓜 hm, hι]
  let φ : (Π i, weightedHomogeneousSubmodule R w (e - deg i)) →ₗ[R] 𝓜 e :=
    (F.restrictScalars R ∘ₗ ι).codRestrict (𝓜 e) fun s ↦ hFι s ▸ SetLike.coe_mem _
  let c (x : Fin r → MvPolynomial (Fin n) R) (i : Fin r) :
      weightedHomogeneousSubmodule R w (e - deg i) :=
    ⟨weightedHomogeneousComponent w (e - deg i) (x i), weightedHomogeneousComponent_mem _ _ _⟩
  have hc (x) : (φ (c x) : M) = DirectSum.decompose 𝓜 (F x) e :=
    (decompose_linearCombination 𝓜 hm e x).symm
  have hφ : Function.Surjective φ := fun y ↦ by
    obtain ⟨x, hx⟩ := hF y
    exact ⟨c x, Subtype.ext (by rw [hc, hx, DirectSum.decompose_coe, DirectSum.of_eq_same])⟩
  have (i : Fin r) := weightedHomogeneousSubmodule_finite_of_pos R w hw (e - deg i)
  convert (Module.FinitePresentation.fg_ker φ hφ).map ι
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨c x, Subtype.ext ((hc x).trans (by simp [LinearMap.mem_ker.mp hx])), rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨ι s, congrArg Subtype.val (LinearMap.mem_ker.mp hs), hι s⟩

/-- Let `R` be local, `M` flat over `R` and `S^r → M` surjective. If the weights are positive and
the pieces of `M` are finitely presented over `R`, then the kernel of `S^r → M` is finitely
generated. -/
private lemma fg_ker_linearCombination [IsLocalRing R] [IsScalarTower R (MvPolynomial (Fin n) R) M]
    [Module.Flat R M] (hw : ∀ i, 0 < w i) [∀ e, Module.FinitePresentation R (𝓜 e)]
    (hF : Function.Surjective (Fintype.linearCombination (MvPolynomial (Fin n) R) m)) :
    (LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin n) R) m)).FG := by
  classical
  set K := LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin n) R) m)
  obtain ⟨G, hG, hle⟩ := exists_finset_ker_le_span_sup_smul_ker hF
  choose D hD using exists_sum_shiftedComponent_eq (R := R) w deg
  let G' := G.biUnion fun g ↦ (D g).image (shiftedComponent w deg · g)
  have hG' : ∀ g ∈ SetLike.coe G', ∃ d x, g = shiftedComponent w deg d x := by
    simp only [G', Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion₂, Set.mem_image]
    rintro _ ⟨g, _, d, _, rfl⟩
    exact ⟨d, g, rfl⟩
  set K' := Submodule.span (MvPolynomial (Fin n) R) (SetLike.coe G')
  have hGK' : Submodule.span (MvPolynomial (Fin n) R) (G : Set _) ≤ K' :=
    Submodule.span_le.mpr fun g hg ↦ by
      rw [SetLike.mem_coe, ← hD g]
      exact sum_mem fun e he ↦ Submodule.subset_span
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ he⟩)
  have hK'K : K' ≤ K := Submodule.span_le.mpr fun g hg ↦ by
    obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hg
    exact shiftedComponent_mem_ker 𝓜 hm e (hG x hx)
  suffices h : ∀ e, (K.restrictScalars R).map (shiftedComponent w deg e) ≤
      K'.restrictScalars R from
    ⟨G', le_antisymm hK'K fun x hx ↦ hD x ▸ sum_mem fun e _ ↦ h e ⟨x, hx, rfl⟩⟩
  intro e
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (fg_map_shiftedComponent_ker 𝓜 hm hw hF e)
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, p, hp, rfl⟩ := Submodule.mem_sup.mp (hle hx)
  rw [map_add, ← Submodule.map_smul'']
  exact Submodule.add_mem_sup (shiftedComponent_mem_span w deg hG' e (hGK' hs))
    ⟨p, (Ideal.smul_restrictScalars (IsLocalRing.maximalIdeal R) K).le hp, rfl⟩

end Components

/-- Let `R` be a local ring and let `S = R[x_1, …, x_n]` be graded by positive weights
`w_i = deg(x_i)`. If a graded `S`-module `M` is finite over `S` and flat over `R`, then `M` is a
finitely presented `S`-module. See also [EGA, IV 11.2.9.4] and [SGA, 6 VI 1.6]. -/
@[stacks 053C]
theorem finitePresentation_of_finite_flat_of_isLocalRing
    (R : Type*) [CommRing R] [IsLocalRing R]
    (n : ℕ) (w : Fin n → ℤ) (hw : ∀ i, 0 < w i)
    (M : Type*) [AddCommGroup M] [Module (MvPolynomial (Fin n) R) M]
    [Module R M] [IsScalarTower R (MvPolynomial (Fin n) R) M]
    (𝓜 : ℤ → Submodule R M)
    [SetLike.GradedSMul (weightedHomogeneousSubmodule R w) 𝓜]
    [DirectSum.Decomposition 𝓜]
    [Module.Finite (MvPolynomial (Fin n) R) M]
    [Module.Flat R M] :
    Module.FinitePresentation (MvPolynomial (Fin n) R) M := by
  obtain ⟨r, m, deg, hm, hspan⟩ := exists_homogeneous_generators R (MvPolynomial (Fin n) R) M 𝓜
  have (e : ℤ) : Module.FinitePresentation R (𝓜 e) :=
    have := gradedPiece_finite_of_finite R w hw M 𝓜 e
    have := gradedPiece_free_of_finite R w hw M 𝓜 e
    Module.finitePresentation_of_projective R (𝓜 e)
  have hF := (span_range_eq_top_iff_surjective_fintypeLinearCombination _ m).mp hspan
  exact Module.finitePresentation_of_surjective _ hF (fg_ker_linearCombination 𝓜 hm hw hF)
