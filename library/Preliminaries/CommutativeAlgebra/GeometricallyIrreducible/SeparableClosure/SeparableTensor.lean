/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparableTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; the proofs replaced by shorter ones.
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Fields separably closed in an extension

Let `K/F` be a field extension with separable closure of `F` in `K` equal to `F`.

## Main results

* `irreducible_map_minpoly_of_separableClosure_eq_bot`: the minimal polynomial over `F` of a
  separable integral element stays irreducible over `K`.
* `isField_tensor_intermediateField`: `K ⊗[F] L` is a field for a finite separable extension `L/F`.
* `isField_tensor_separableClosure`: `K ⊗[F] F^sep` is a field.
-/

@[expose] public section

open Polynomial
open scoped TensorProduct

/-- If `F` is separably closed in `K` and the monic `f ∈ K[X]` divides the image of the separable
`p ∈ F[X]`, then `f` has coefficients in `F`. -/
private theorem mem_lifts_of_dvd {F K : Type*} [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥) {p : F[X]} (hp : p.Separable) {f : K[X]} (hf : f.Monic)
    (hfp : f ∣ p.map (algebraMap F K)) : f ∈ lifts (algebraMap F K) := by
  let Ω := AlgebraicClosure K
  have hroots (r) (hr : r ∈ (f.map (algebraMap K Ω)).roots) :
      r ∈ (algebraMap (separableClosure F Ω) Ω).range := by
    have hr0 : aeval r p = 0 := by
      have := eval_eq_zero_of_dvd_of_eval_eq_zero (Polynomial.map_dvd (algebraMap K Ω) hfp)
        (isRoot_of_mem_roots hr)
      rwa [map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap] at this
    exact ⟨⟨r, mem_separableClosure_iff.2 (hp.of_dvd (minpoly.dvd F r hr0))⟩, rfl⟩
  have h := (IsAlgClosed.splits (f.map (algebraMap K Ω))).mem_lift_of_roots_mem_range
    (hf.map _) _ hroots
  rw [lifts_iff_coeff_lifts] at h ⊢
  intro n
  obtain ⟨c, hc⟩ := h n
  rw [coeff_map] at hc
  have hn : f.coeff n ∈ separableClosure F K :=
    (map_mem_separableClosure_iff (IsScalarTower.toAlgHom F K Ω)).1 (hc ▸ c.2)
  rwa [hsc] at hn

/-- If `F` is separably closed in `K` and `α` is separable over `F`, then the image in `K[X]` of the
minimal polynomial of `α` is irreducible. -/
theorem irreducible_map_minpoly_of_separableClosure_eq_bot (F K : Type*) [Field F] [Field K]
    [Algebra F K] (hsc : separableClosure F K = ⊥) {E : Type*} [Field E] [Algebra F E] (α : E)
    (hα : IsIntegral F α) (hsα : (minpoly F α).Separable) :
    Irreducible ((minpoly F α).map (algebraMap F K)) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (minpoly F α)
    (minpoly.degree_pos hα).ne'
  have hr' : aeval r ((minpoly F α).map (algebraMap F K)) = 0 := by rwa [aeval_map_algebraMap]
  have hrK : IsIntegral K r := ⟨_, (minpoly.monic hα).map _, by rwa [← aeval_def]⟩
  obtain ⟨q, hq, -, -⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_dvd hsc hsα (minpoly.monic hrK) (minpoly.dvd K r hr')) (minpoly.monic hrK)
  have hdvd : minpoly F α ∣ q := by
    rw [minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hα) hr (minpoly.monic hα)]
    exact minpoly.dvd F r (by rw [← aeval_map_algebraMap K, hq, minpoly.aeval])
  rw [eq_of_monic_of_associated ((minpoly.monic hα).map _) (minpoly.monic hrK)
    (associated_of_dvd_dvd (hq ▸ Polynomial.map_dvd _ hdvd) (minpoly.dvd K r hr'))]
  exact minpoly.irreducible hrK

/-- Let `F` be separably closed in `K`, and `L/F` finite separable. Then `K ⊗[F] L` is a field. -/
@[ega "IV 4.3.2" "special case"]
theorem isField_tensor_intermediateField (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥)
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L] :
    IsField (K ⊗[F] L) := by
  have : Algebra.IsSeparable F L := IntermediateField.isSeparable_tower_bot F L
  let pb := Field.powerBasisOfFiniteOfSeparable F L
  let p : K[X] := (minpoly F pb.gen).map (algebraMap F K)
  have : Fact (Irreducible p) := ⟨irreducible_map_minpoly_of_separableClosure_eq_bot F K hsc pb.gen
    (.of_finite F pb.gen) (Algebra.IsSeparable.isSeparable F pb.gen)⟩
  have hp : p ≠ 0 := (Fact.out : Irreducible p).ne_zero
  have : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  let g : L →ₐ[F] AdjoinRoot p := pb.lift (AdjoinRoot.root p) (by
    rw [← aeval_map_algebraMap K, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
  let φ : K ⊗[F] L →ₐ[K] AdjoinRoot p :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) g fun _ _ ↦ .all _ _
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff]
    rintro x rfl
    exact ⟨1 ⊗ₜ pb.gen, by simp [φ, g]⟩
  have hdim : Module.finrank K (K ⊗[F] L) = Module.finrank K (AdjoinRoot p) := by
    rw [Module.finrank_baseChange, pb.finrank, ← pb.natDegree_minpoly,
      (AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim, natDegree_map]
  exact MulEquiv.isField (Field.toIsField (AdjoinRoot p)) (AlgEquiv.ofBijective φ
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩).toMulEquiv

/-- An element of `A ⊗[F] E` comes from `A ⊗[F] L` as soon as the intermediate field `L` contains a
certain finite set. -/
theorem exists_finset_forall_exists_map_eq (F A : Type*) {E : Type*} [Field F] [CommRing A]
    [Algebra F A] [Field E] [Algebra F E] (x : A ⊗[F] E) :
    ∃ s : Finset E, ∀ L : IntermediateField F E, (s : Set E) ⊆ L →
      ∃ z : A ⊗[F] L, Algebra.TensorProduct.map (AlgHom.id F A) L.val z = x := by
  obtain ⟨C, ⟨s, hs⟩, hx⟩ := exists_fg_and_mem_baseChange x
  obtain ⟨z, rfl⟩ := hx
  refine ⟨s, fun L hL ↦ ?_⟩
  have hC : C ≤ L.toSubalgebra := hs ▸ Algebra.adjoin_le hL
  exact ⟨Algebra.TensorProduct.map (AlgHom.id F A) (Subalgebra.inclusion hC) z,
    DFunLike.congr_fun (Algebra.TensorProduct.map_comp (AlgHom.id F A) (AlgHom.id F A)
      L.val (Subalgebra.inclusion hC)).symm z⟩

/-- If `F` is separably closed in `K`, then `K ⊗[F] F^sep` is a field: it is the union of the fields
`K ⊗[F] L` with `L/F` finite. -/
theorem isField_tensor_separableClosure (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥) :
    IsField (K ⊗[F] (SeparableClosure F)) := by
  refine ⟨exists_pair_ne _, mul_comm, fun {a} ha ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_finset_forall_exists_map_eq F K a
  let L := IntermediateField.adjoin F (s : Set (SeparableClosure F))
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  obtain ⟨z, rfl⟩ := hs L (IntermediateField.subset_adjoin F _)
  obtain ⟨w, hw⟩ := (isField_tensor_intermediateField F K hsc L).mul_inv_cancel
    (a := z) fun h ↦ ha (by rw [h, map_zero])
  exact ⟨Algebra.TensorProduct.map (AlgHom.id F K) L.val w, by rw [← map_mul, hw, map_one]⟩
