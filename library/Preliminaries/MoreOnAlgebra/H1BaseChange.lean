/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/H1BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Equalizer
public import Preliminaries.MoreOnAlgebra.Relations
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change of the first Koszul homology

Let `A → B` and `A → A'` be ring maps, `f_1, …, f_r` a sequence in `B`, `B' = B ⊗_A A'` and
`f'_i = f_i ⊗ 1`.  The comparison map `H_1(K_•(B, f)) ⊗_A A' ⟶ H_1(K_•(B', f'))` is
`[z] ⊗ a' ↦ [z ⊗ a']`. It is surjective if `B/(f_1, …, f_r)` is flat over `A`.

## References

* [Stacks Project, Tag 063Q](https://stacks.math.columbia.edu/tag/063Q)

## Main definitions

* `relInKer f`, `H1 f`: the trivial relations in the kernel of `d_1`, and `H_1(K_•(B, f))`.
* `bcKerTensor f`: the map from the base change of the kernel of `d_1`.

## Main results

* `cmp_surjective`: the comparison map is surjective.
-/

@[expose] public section

namespace KoszulH1

open Koszul

open scoped TensorProduct

variable {B : Type*} [CommRing B] {r : ℕ}

/-- `im(d_2)` viewed as a submodule of `ker(d_1)`. -/
noncomputable def relInKer (f : Fin r → B) : Submodule B (LinearMap.ker (seqDual f)) :=
  Submodule.comap (LinearMap.ker (seqDual f)).subtype (relSpan f)

/-! ## The first Koszul homology -/

/-- First Koszul homology `H_1(K_•(B, f)) = ker(d_1) / im(d_2)`, as a `B`-module
(hence also, by restriction of scalars, an `A`-module for any base `A`). -/
@[ega "III 1.1.3" "(f)"]
noncomputable abbrev H1 (f : Fin r → B) : Type _ :=
  (LinearMap.ker (seqDual f)) ⧸ (relInKer f)

/-- The class map `ker(d_1) → H_1`, `z ↦ [z]`. -/
noncomputable def toH1 (f : Fin r → B) : (LinearMap.ker (seqDual f)) →ₗ[B] H1 f :=
  (relInKer f).mkQ

/-- The class map to `H_1` is surjective. -/
theorem toH1_surjective (f : Fin r → B) : Function.Surjective (toH1 f) :=
  (relInKer f).mkQ_surjective

section BaseChange

/-! ## Base change -/

variable {A A' : Type*} [CommRing A] [Algebra A B] [CommRing A'] [Algebra A A']

/-- The canonical algebra inclusion `B → B' = B ⊗_A A'`, `b ↦ b ⊗ 1`. -/
noncomputable abbrev inclLeft : B →ₐ[A] (B ⊗[A] A') :=
  Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := A')

/-- The componentwise base-change `A`-linear map `B^r → (B')^r`, `z ↦ z ⊗ 1`. -/
noncomputable def bc0 : (Fin r → B) →ₗ[A] (Fin r → (B ⊗[A] A')) :=
  LinearMap.compLeft (inclLeft (A := A) (A' := A')).toLinearMap (Fin r)

/-- The `i`-th component of `bc0 b` is `b i ⊗ 1`. -/
@[simp] lemma bc0_apply (b : Fin r → B) (i : Fin r) :
    bc0 (A := A) (A' := A') b i = inclLeft (A := A) (A' := A') (b i) := rfl

/-- The base-changed sequence `f' : Fin r → B'`, `f'_i = f_i ⊗ 1`. -/
noncomputable def fp (f : Fin r → B) : Fin r → (B ⊗[A] A') :=
  fun i ↦ inclLeft (A := A) (A' := A') (f i)

/-- The `i`-th term of the base-changed sequence is `f i ⊗ 1`. -/
@[simp] lemma fp_apply (f : Fin r → B) (i : Fin r) :
    fp (A := A) (A' := A') f i = inclLeft (A := A) (A' := A') (f i) := rfl

/-- `d_1` is compatible with base change: `d_1' (z ⊗ 1) = (d_1 z) ⊗ 1`. -/
lemma seqDual_fp_bc0 (f b : Fin r → B) :
    seqDual (fp (A := A) (A' := A') f) (bc0 (A := A) (A' := A') b)
      = inclLeft (A := A) (A' := A') (seqDual f b) := by
  simp only [seqDual_apply, bc0_apply, fp_apply, map_sum, map_mul]

/-- The base change of a Koszul relation is the corresponding Koszul relation for `f'`. -/
lemma bc0_trivRel (f : Fin r → B) (i j : Fin r) :
    bc0 (A := A) (A' := A') (trivRel f i j)
      = trivRel (fp (A := A) (A' := A') f) i j := by
  funext k
  simp only [bc0_apply, trivRel_apply, fp_apply, map_sub, apply_ite inclLeft, map_zero]

/-- Base change sends `ker(d_1)` into `ker(d_1')`. -/
lemma bc0_mem_ker (f : Fin r → B) {b : Fin r → B} (hb : b ∈ LinearMap.ker (seqDual f)) :
    bc0 (A := A) (A' := A') b ∈ LinearMap.ker (seqDual (fp (A := A) (A' := A') f)) := by
  rw [LinearMap.mem_ker] at hb ⊢
  rw [seqDual_fp_bc0, hb, map_zero]

/-- Base change is `inclLeft`-semilinear: `bc0 (c • x) = (c ⊗ 1) • bc0 x`. -/
lemma bc0_smul (c : B) (x : Fin r → B) :
    bc0 (A := A) (A' := A') (c • x)
      = inclLeft (A := A) (A' := A') c • bc0 (A := A) (A' := A') x := by
  funext k
  simp [bc0_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]

/-- Base change sends `im(d_2)` into `im(d_2')`. -/
lemma bc0_mem_relSpan (f : Fin r → B) {b : Fin r → B} (hb : b ∈ relSpan f) :
    bc0 (A := A) (A' := A') b ∈ relSpan (fp (A := A) (A' := A') f) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      rw [bc0_trivRel]
      exact Submodule.subset_span ⟨p, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [bc0_smul]; exact Submodule.smul_mem _ _ hx

/-- Base change restricted to kernels, as an `A`-linear map
`ker(d_1) → ker(d_1')`. -/
noncomputable def bcKer (f : Fin r → B) :
    (LinearMap.ker (seqDual f)).restrictScalars A →ₗ[A]
      (LinearMap.ker (seqDual (fp (A := A) (A' := A') f))).restrictScalars A :=
  LinearMap.restrict (bc0 (A := A) (A' := A')) (fun _ hb ↦ bc0_mem_ker f hb)

/-- As an element of `(B')^r`, `bcKer f x` is the base change `bc0 x`. -/
@[simp] lemma bcKer_coe (f : Fin r → B) (x : (LinearMap.ker (seqDual f)).restrictScalars A) :
    (bcKer (A := A) (A' := A') f x : Fin r → (B ⊗[A] A'))
      = bc0 (A := A) (A' := A') (x : Fin r → B) := rfl

/-- `bcKer` sends `im(d_2)` (inside `ker(d_1)`) into `im(d_2')` (inside `ker(d_1')`). -/
lemma relInKer_le_comap_bcKer (f : Fin r → B) :
    (relInKer f).restrictScalars A
      ≤ Submodule.comap (bcKer (A := A) (A' := A') f)
          ((relInKer (fp (A := A) (A' := A') f)).restrictScalars A) := by
  intro x hx
  exact bc0_mem_relSpan f hx

/-! ## The comparison map -/

/-- The `A`-linear map on first homology induced by base change,
`cmpBase [z] = [z ⊗ 1]`. -/
noncomputable def cmpBase (f : Fin r → B) :
    H1 f →ₗ[A] H1 (fp (A := A) (A' := A') f) :=
  Submodule.mapQ ((relInKer f).restrictScalars A)
    ((relInKer (fp (A := A) (A' := A') f)).restrictScalars A)
    (bcKer (A := A) (A' := A') f) (relInKer_le_comap_bcKer f)

/-- On the class of a cycle `z`, `cmpBase [z] = [bcKer f z]`. -/
@[simp] lemma cmpBase_toH1 (f : Fin r → B) (z : LinearMap.ker (seqDual f)) :
    cmpBase (A := A) (A' := A') f (toH1 f z)
      = toH1 (fp (A := A) (A' := A') f) (bcKer (A := A) (A' := A') f z) := by
  rfl

/-- The canonical algebra map `A' → B' = B ⊗_A A'`, `a' ↦ 1 ⊗ a'`.  This realizes
the `A'`-action on the `B'`-module `H_1(B', f')` (and `z ⊗ a' = (1 ⊗ a') · (z ⊗ 1)`). -/
noncomputable abbrev inclRight : A' →ₐ[A] (B ⊗[A] A') := Algebra.TensorProduct.includeRight

/-- The bilinear map `H_1(B, f) × A' → H_1(B', f')`, `(h, a') ↦ (1 ⊗ a') • cmpBase h`,
underlying the canonical comparison map.  On a class `[z]`, `(h, a') ↦ [z ⊗ a']`. -/
noncomputable def cmpBilin (f : Fin r → B) :
    H1 f →ₗ[A] A' →ₗ[A] H1 (fp (A := A) (A' := A') f) :=
  LinearMap.mk₂ A
    (fun h a' ↦ inclRight (A := A) (B := B) (A' := A') a' • cmpBase (A := A) (A' := A') f h)
    (fun _ _ _ ↦ by rw [map_add, smul_add])
    (fun _ _ _ ↦ by rw [map_smul, smul_comm])
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_assoc])

/-- The `A`-linear comparison map
`Φ : H_1(K_•(B, f)) ⊗_A A' ⟶ H_1(K_•(B', f'))`, characterized by
`Φ([z] ⊗ a') = [z ⊗ a']`. -/
noncomputable def cmp (f : Fin r → B) :
    (H1 f) ⊗[A] A' →ₗ[A] H1 (fp (A := A) (A' := A') f) :=
  TensorProduct.lift (cmpBilin (A := A) (A' := A') f)

/-- The characterization of `Φ` on simple tensors `[z] ⊗ a'`: `Φ([z] ⊗ a') = [z ⊗ a']`,
where `z ⊗ a' = (1 ⊗ a') · (z ⊗ 1)` is the image of `z` scaled by `a'` in `ker(d_1')`. -/
@[simp] lemma cmp_tmul (f : Fin r → B) (z : LinearMap.ker (seqDual f)) (a' : A') :
    cmp (A := A) (A' := A') f (toH1 f z ⊗ₜ[A] a')
      = (inclRight (A := A) (B := B) (A' := A') a')
          • toH1 (fp (A := A) (A' := A') f) (bcKer (A := A) (A' := A') f z) := by
  simp only [cmp, TensorProduct.lift.tmul, cmpBilin, LinearMap.mk₂_apply, cmpBase_toH1]

end BaseChange

section MainProof

variable {A A' : Type*} [CommRing A] [Algebra A B] [CommRing A'] [Algebra A A']

/-- The image of `d_1 = seqDual f` is the ideal `(f_1, …, f_r)`. -/
theorem range_seqDual (f : Fin r → B) :
    LinearMap.range (seqDual f) = Ideal.span (Set.range f) :=
  Fintype.range_linearCombination B f

/-- The image of `d_1 = seqDual f`, as an `A`-submodule of `B`, is the ideal `(f_1, …, f_r)`. -/
theorem range_seqDual_restrictScalars (f : Fin r → B) :
    LinearMap.range ((seqDual f).restrictScalars A)
      = (Ideal.span (Set.range f)).restrictScalars A :=
  SetLike.coe_injective <| by rw [← range_seqDual f]; rfl

/-- If `B ⧸ J` is `A`-flat, then `J ⊗_A A' → B ⊗_A A'` is injective. -/
theorem rTensor_subtype_injective_of_flat_quotient (J : Submodule A B)
    [Module.Flat A (B ⧸ J)] : Function.Injective (J.subtype.rTensor A') := by
  have key : J.subtype.rTensor A' = (TensorProduct.comm A A' B).toLinearMap ∘ₗ
      J.subtype.lTensor A' ∘ₗ (TensorProduct.comm A J A').toLinearMap := by
    ext x a
    simp
  rw [key]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (TensorProduct.comm A A' B).injective.comp
    ((LinearMap.lTensor_injective_of_exact_of_flat J.mkQ J.mkQ_surjective J.subtype
      J.subtype_injective (LinearMap.exact_subtype_mkQ J) A').comp
      (TensorProduct.comm A J A').injective)

/-- Under `(B^r) ⊗_A A' ≃ (B')^r`, the differential `d_1'` is the base change of `d_1`. -/
theorem seqDual_fp_comp_piLeft (f : Fin r → B) :
    (seqDual (fp (A := A) (A' := A') f)).restrictScalars A ∘ₗ
        (TensorProduct.piLeft A A' fun _ : Fin r ↦ B).toLinearMap
      = ((seqDual f).restrictScalars A).rTensor A' := by
  refine TensorProduct.ext' fun b a' ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.rTensor_tmul, LinearMap.coe_restrictScalars, seqDual_apply, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [TensorProduct.piLeft, Algebra.TensorProduct.tmul_mul_tmul]

/-- If `B ⧸ (f_1, …, f_r)` is `A`-flat, the kernel of `d_1 ⊗ A'` is the image of
`ker(d_1) ⊗_A A'`. -/
theorem ker_rTensor_seqDual_eq_range (f : Fin r → B)
    [Module.Flat A (B ⧸ Ideal.span (Set.range f))] :
    LinearMap.ker (((seqDual f).restrictScalars A).rTensor A')
      = LinearMap.range
          (((LinearMap.ker (seqDual f)).restrictScalars A).subtype.rTensor A') := by
  set D := (seqDual f).restrictScalars A
  have : Module.Flat A (B ⧸ LinearMap.range D) := by
    rw [range_seqDual_restrictScalars]
    exact Module.Flat.of_linearEquiv (Submodule.Quotient.restrictScalarsEquiv A _)
  have hexact : Function.Exact ((LinearMap.ker (seqDual f)).restrictScalars A).subtype
      D.rangeRestrict := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    exact LinearMap.ker_rangeRestrict _
  rw [← LinearMap.exact_iff.mp (rTensor_exact A' hexact D.surjective_rangeRestrict)]
  conv_lhs => rw [← LinearMap.subtype_comp_codRestrict D _ (LinearMap.mem_range_self D),
    LinearMap.rTensor_comp]
  exact LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot_of_injective (rTensor_subtype_injective_of_flat_quotient _))

/-- The image of `ker(d_1) ⊗_A A'` in `(B')^r` lies in `ker(d_1')`. -/
theorem piLeft_rTensor_mem_ker (f : Fin r → B)
    (u : ((LinearMap.ker (seqDual f)).restrictScalars A) ⊗[A] A') :
    TensorProduct.piLeft A A' (fun _ : Fin r ↦ B)
        (((LinearMap.ker (seqDual f)).restrictScalars A).subtype.rTensor A' u)
      ∈ (LinearMap.ker (seqDual (fp (A := A) (A' := A') f))).restrictScalars A := by
  have h := LinearMap.congr_fun (seqDual_fp_comp_piLeft (A' := A') f)
    (((LinearMap.ker (seqDual f)).restrictScalars A).subtype.rTensor A' u)
  have hzero : (seqDual f).restrictScalars A ∘ₗ
      ((LinearMap.ker (seqDual f)).restrictScalars A).subtype = 0 :=
    LinearMap.ext fun x ↦ x.2
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars] at h
  rw [Submodule.restrictScalars_mem, LinearMap.mem_ker, h, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, hzero, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- The `A'`-linearization `ker(d_1) ⊗_A A' → ker(d_1')` of base change, `z ⊗ a' ↦ z ⊗ a'`. -/
noncomputable def bcKerTensor (f : Fin r → B) :
    ((LinearMap.ker (seqDual f)).restrictScalars A) ⊗[A] A' →ₗ[A]
      (LinearMap.ker (seqDual (fp (A := A) (A' := A') f))).restrictScalars A :=
  ((TensorProduct.piLeft A A' fun _ : Fin r ↦ B).toLinearMap ∘ₗ
    ((LinearMap.ker (seqDual f)).restrictScalars A).subtype.rTensor A').codRestrict _
    (piLeft_rTensor_mem_ker f)

/-- As an element of `(B')^r`, `bcKerTensor f u` is the image of `u` under
`ker(d_1) ⊗_A A' → B^r ⊗_A A' ≃ (B')^r`. -/
@[simp] lemma bcKerTensor_coe (f : Fin r → B)
    (u : ((LinearMap.ker (seqDual f)).restrictScalars A) ⊗[A] A') :
    (bcKerTensor f u : Fin r → B ⊗[A] A')
      = TensorProduct.piLeft A A' (fun _ : Fin r ↦ B)
          (((LinearMap.ker (seqDual f)).restrictScalars A).subtype.rTensor A' u) := rfl

/-- On a simple tensor, `bcKerTensor f (z ⊗ a') = (1 ⊗ a') • bcKer f z`. -/
@[simp] lemma bcKerTensor_tmul (f : Fin r → B)
    (z : (LinearMap.ker (seqDual f)).restrictScalars A) (a' : A') :
    bcKerTensor f (z ⊗ₜ[A] a')
      = (inclRight (A := A) (B := B) (A' := A') a') • bcKer (A := A) (A' := A') f z := by
  apply Subtype.ext
  funext i
  change _ = ((inclRight (A := A) (B := B) (A' := A') a') •
    (bcKer (A := A) (A' := A') f z : Fin r → B ⊗[A] A')) i
  simp [TensorProduct.piLeft, Algebra.TensorProduct.tmul_mul_tmul]

/-- The comparison map `Φ` is compatible with `bcKerTensor` through homology. -/
theorem cmp_rTensor_toH1 (f : Fin r → B)
    (u : ((LinearMap.ker (seqDual f)).restrictScalars A) ⊗[A] A') :
    cmp (A := A) (A' := A') f (((toH1 f).restrictScalars A).rTensor A' u)
      = toH1 (fp (A := A) (A' := A') f) (bcKerTensor f u) := by
  induction u using TensorProduct.inductionOn with
  | tmul z a' =>
    exact (cmp_tmul f z a').trans
      ((congrArg _ (bcKerTensor_tmul f z a')).trans (map_smul (toH1 _) _ _)).symm
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans <| (map_add _ _ _).trans <|
      (congrArg₂ (· + ·) hx hy).trans
        ((congrArg _ (map_add _ x y)).trans (map_add (toH1 _) _ _)).symm

/-- If `B ⧸ (f_1, …, f_r)` is `A`-flat, then every class `toH1 (fp f) w` in `H_1(K_•(B', f'))` lies
in the range of the comparison map `Φ = cmp f` ([Stacks, Tag 063Q]). The proof tensors an exact
sequence with flat cokernel, by `Module.Flat.rTensor_exact`. -/
lemma exists_cmp_eq_toH1 (f : Fin r → B)
    [Module.Flat A (B ⧸ Ideal.span (Set.range f))]
    (w : LinearMap.ker (seqDual (fp (A := A) (A' := A') f))) :
    ∃ t : (H1 f) ⊗[A] A', cmp (A := A) (A' := A') f t = toH1 (fp (A := A) (A' := A') f) w := by
  obtain ⟨u, hu⟩ : (TensorProduct.piLeft A A' fun _ : Fin r ↦ B).symm w
      ∈ LinearMap.range
          (((LinearMap.ker (seqDual f)).restrictScalars A).subtype.rTensor A') := by
    rw [← ker_rTensor_seqDual_eq_range f, LinearMap.mem_ker, ← seqDual_fp_comp_piLeft,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact w.property
  refine ⟨((toH1 f).restrictScalars A).rTensor A' u, ?_⟩
  rw [cmp_rTensor_toH1]
  congr 1
  exact Subtype.ext (by rw [bcKerTensor_coe, hu, LinearEquiv.apply_symm_apply])

/-- Let `A → B` and `A → A'` be ring maps, `f_1, …, f_r` a sequence in `B` with `B/(f_1, …, f_r)`
flat over `A`, `B' = B ⊗_A A'` and `f'_i = f_i ⊗ 1`.  The comparison map
`H_1(K_•(B, f)) ⊗_A A' ⟶ H_1(K_•(B', f'))` is surjective. -/
@[stacks 063Q]
theorem cmp_surjective
    {A B A' : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing A'] [Algebra A A']
    {r : ℕ} (f : Fin r → B)
    (hflat : Module.Flat A (B ⧸ Ideal.span (Set.range f))) :
    Function.Surjective (cmp (A := A) (A' := A') f) := by
  intro y
  obtain ⟨w, rfl⟩ := toH1_surjective (fp (A := A) (A' := A') f) y
  exact exists_cmp_eq_toH1 f w

end MainProof

end KoszulH1
