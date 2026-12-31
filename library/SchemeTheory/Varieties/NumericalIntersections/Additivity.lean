/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/Additivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Varieties.NumericalIntersections.DivisorFirstDifference

/-!
# Additivity of the intersection number in each invertible module

Let `k` be a field, let `X` be a proper scheme over `k`, let `i : Z ⟶ X` be a closed subscheme
of dimension at most `d` and let `𝓛_1, …, 𝓛_d` be invertible `𝒪_X`-modules. The intersection
number `(𝓛_1 ⋯ 𝓛_d · Z)` is additive in each `𝓛_j`: if `𝓛_j ≅ 𝓛_j' ⊗ 𝓛_j''`, then

`(𝓛_1 ⋯ 𝓛_j ⋯ 𝓛_d · Z) = (𝓛_1 ⋯ 𝓛_j' ⋯ 𝓛_d · Z) + (𝓛_1 ⋯ 𝓛_j'' ⋯ 𝓛_d · Z)`.

## Main definitions

* `AlgebraicGeometry.twistedSheafConsOneIso`: a twist with first exponent `1` is the twist by the
  other modules, tensored by the first.
* `AlgebraicGeometry.twistedSheafSplitIso`: raising one exponent of a twist by one tensors the
  twist by the module.
* `AlgebraicGeometry.pullbackTensorObjIso`: the pullback of a tensor product is the tensor product
  of the pullbacks.
* `AlgebraicGeometry.chiOverField`: the alternating sum of the dimensions of the cohomology groups
  of a module.

## Main results

* `AlgebraicGeometry.sum_neg_one_pow_mul_sub_chiOverField_twistedSheaf_eq_zero`: a mixed finite
  difference of order `d + 1` of the Euler characteristics of the twists of `𝒪_Z` is zero.
* `AlgebraicGeometry.intersectionNumber_tensor`: additivity of the intersection number.

## References

* [Stacks Project, Tag 0BER](https://stacks.math.columbia.edu/tag/0BER)
* [Stacks Project, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP)
* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules.TensorSheafification

universe u

namespace AlgebraicGeometry

/-! ### Comparing twists -/

section Twists

variable {X : Scheme.{u}} {r d : ℕ}

/-- The `m`-th tensor powers of two equal invertible modules are equal. -/
theorem tensorPower_congr {M N : X.Modules} (h : M = N)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] (m : ℤ) :
    DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 M m =
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 N m := by
  subst h
  rfl

/-- The zeroth tensor powers of any two invertible modules are equal: both are the structure sheaf.
-/
theorem tensorPower_eq_of_eq_zero (M N : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] {m : ℤ} (hm : m = 0) :
    DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 M m =
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 N m := by
  subst hm
  rfl

/-- Let `𝓛` and `𝓛'` be two families of invertible modules with `𝓛_q^{⊗ e_q} = 𝓛'_q^{⊗ e_q}` for all
`q`. Then the successive twists of a module along a list of indices by the two families are equal.
-/
theorem twistList_eq_of_forall_tensorPower_eq {L L' : Fin r → X.Modules}
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L' q)] (e : Fin r → ℤ)
    (h : ∀ q, DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (L q) (e q) =
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (L' q) (e q))
    (l : List (Fin r)) (M : X.Modules) : twistList L e l M = twistList L' e l M :=
  congrArg (fun g : X.Modules → Fin r → X.Modules ↦ List.foldl g M l)
    (funext fun N ↦ funext fun q ↦
      congrArg (fun A ↦ (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
          Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          (X.ringCatSheaf.2)⟩).obj (N)).obj (A))) (h q))

/-- Let `𝓛` and `𝓛'` be two families of invertible modules with `𝓛_q^{⊗ e_q} = 𝓛'_q^{⊗ e_q}` for all
`q`. Then the twists of a module `ℱ` by the two families with exponents `e` are equal. -/
theorem twistedSheaf_eq_of_forall_tensorPower_eq (F : X.Modules)
    {L L' : Fin r → X.Modules}
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L' q)] (e : Fin r → ℤ)
    (h : ∀ q, DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (L q) (e q) =
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (L' q) (e q)) :
    twistedSheaf F L e = twistedSheaf F L' e :=
  twistList_eq_of_forall_tensorPower_eq e h (List.finRange r) F

/-- The successive twists of `ℱ` by `𝓜_0, …, 𝓜_d` along the indices `q + 1`, for `q` in a list `l`,
are the successive twists by the shifted family `𝓜_1, …, 𝓜_d` along `l`. -/
theorem twistList_map_succ_tail (M : Fin (d + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M t)] (n : Fin (d + 1) → ℤ)
    (l : List (Fin d)) (F : X.Modules) : twistList M n (l.map Fin.succ) F =
      twistList (fun q : Fin d ↦ M q.succ) (fun q ↦ n q.succ) l F :=
  List.foldl_map ..

/-- The first factor of a twist can be taken into the module: the twist of `ℱ` by `𝓜_0, …, 𝓜_d` with
exponents `n_0, …, n_d` is the twist of `ℱ ⊗ 𝓜_0^{⊗ n_0}` by `𝓜_1, …, 𝓜_d` with exponents `n_1, …,
n_d`. -/
theorem twistedSheaf_succ_eq (F : X.Modules) (M : Fin (d + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M t)] (n : Fin (d + 1) → ℤ)
      :
    twistedSheaf F M n =
      twistedSheaf ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
          Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          (X.ringCatSheaf.2)⟩).obj (F)).obj
          ((DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (M 0) (n 0)))))
        (fun q : Fin d ↦ M q.succ) (fun q ↦ n q.succ) := by
  change twistList M n (List.finRange (d + 1)) F = _
  rw [List.finRange_succ]
  exact twistList_map_succ_tail M n (List.finRange d) _

/-- The isomorphism

`ℱ ⊗ 𝓜_0 ⊗ 𝓜_1^{⊗ e_1} ⊗ ⋯ ⊗ 𝓜_d^{⊗ e_d} ≅ (ℱ ⊗ 𝓜_1^{⊗ e_1} ⊗ ⋯ ⊗ 𝓜_d^{⊗ e_d}) ⊗ 𝓜_0`. -/
noncomputable def twistedSheafConsOneIso (F : X.Modules) (M : Fin (d + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M t)] (e : Fin d → ℤ) :
    twistedSheaf F M (Fin.cons 1 e) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          (X.presheaf) (forget₂ CommRingCat RingCat) (X.ringCatSheaf.2)⟩).obj
          ((twistedSheaf F (fun q : Fin d ↦ M q.succ) e))).obj ((M 0))) :=
  have he : DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (M 0)
        ((Fin.cons 1 e : Fin (d + 1) → ℤ) 0) =
      DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.2 (M 0) 1 := by
    simp
  eqToIso (twistedSheaf_succ_eq F M (Fin.cons 1 e)) ≪≫
    twistListIso (fun q : Fin d ↦ M q.succ) e (List.finRange d)
      (tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl F)
        (eqToIso he ≪≫ DCAG.SheafOfModules.TensorPower.tensorPowerOneIso X.presheaf X.ringCatSheaf.2
          (M 0))) ≪≫
    twistListTensorIso (fun q : Fin d ↦ M q.succ) e (List.finRange d) F (M 0)

/-- Let `n` and `m` be exponent vectors with `n_j = m_j + 1` and `n_q = m_q` for `q ≠ j`. Then the
twist of `ℱ` with exponents `n` is isomorphic to the twist with exponents `m` tensored by `𝓝_j`. -/
noncomputable def twistedSheafSplitIso (F : X.Modules) (N : Fin r → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (N q)] {n m : Fin r → ℤ}
    (j : Fin r) (hj : n j = m j + 1) (h : ∀ q, q ≠ j → n q = m q) :
    twistedSheaf F N n ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          (X.presheaf) (forget₂ CommRingCat RingCat) (X.ringCatSheaf.2)⟩).obj
          ((twistedSheaf F N m))).obj ((N j))) :=
  twistListUpdateIso N j hj (List.finRange r) (List.nodup_finRange r) (List.mem_finRange j)
    (fun q _ hq ↦ h q hq) F

/-- The family `𝓜, 𝓝_1, …, 𝓝_d` consists of invertible modules if `𝓜` and the `𝓝_q` are invertible.
-/
theorem isInvertible_finCons (M : X.Modules) (N : Fin d → X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (N q)] (t : Fin (d + 1)) :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Fin.cons (α := fun _ ↦ X.Modules) M N t) := by
  refine Fin.cases ?_ (fun q ↦ ?_) t
  · simpa only [Fin.cons_zero] using
      (inferInstance : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M)
  · simpa only [Fin.cons_succ] using
      (inferInstance : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (N q))

/-- A family of invertible modules stays one when a member is replaced by an invertible module. -/
theorem isInvertible_update (N : Fin d → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (N q)] (j : Fin d)
    (M : X.Modules) [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (q : Fin d) :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (Function.update N j M q) := by
  by_cases hq : q = j
  · subst hq
    rw [Function.update_self]
    infer_instance
  · rw [Function.update_of_ne hq]
    infer_instance

end Twists

attribute [local instance] isInvertible_update

/-! ### Pullback and the tensor product -/

/-- The pullback of a tensor product of `𝒪_X`-modules along a morphism of schemes is the tensor
product of the pullbacks ([Stacks, Tag 01CD]). -/
noncomputable def pullbackTensorObjIso {X Z : Scheme.{u}} (i : Z ⟶ X) (A B : X.Modules) :
    (Scheme.Modules.pullback i).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj (A)).obj (B))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          (Z.presheaf) (forget₂ CommRingCat RingCat) (Z.ringCatSheaf.2)⟩).obj
          (((Scheme.Modules.pullback i).obj A))).obj (((Scheme.Modules.pullback i).obj B))) :=
  (DCAG.PullbackTensorIso.pullbackTensorIso i.toLRSHom.toShHom).app (A, B)

/-! ### The alternating sum of cohomology dimensions -/

section Chi

variable (k : Type u) [Field k] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k))

/-- The alternating sum of the dimensions over `k` of the cohomology groups of a module on `Z`. For
a coherent module on a proper scheme it is `AlgebraicGeometry.eulerCharacteristic`. -/
noncomputable def chiOverField (M : Z.Modules) : ℤ :=
  ∑ᶠ m : ℕ, (-1 : ℤ) ^ m * (Module.finrank k (cohomologyOverField k g M m) : ℤ)

/-- Isomorphic modules have the same alternating sum of dimensions of cohomology groups. -/
theorem chiOverField_eq_of_iso {M N : Z.Modules} (e : M ≅ N) :
    chiOverField k g M = chiOverField k g N :=
  finsum_congr fun m ↦ by rw [finrank_cohomologyOverField_eq_of_iso k g e m]

end Chi

/-! ### The intersection number as a sum of alternating sums -/

/-- The intersection number `(𝓛_1 ⋯ 𝓛_d · Z)` is the sum over the subsets `T` of `{1, …, d}` of
`(-1)^{d - |T|}` times the alternating sum of cohomology dimensions of `⨂_{q ∈ T} 𝓛_q|_Z`. -/
theorem intersectionNumber_eq_sum_chiOverField (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) (L : Fin d → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)] :
    intersectionNumber k f i d hd L =
      ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) *
        chiOverField k (i ≫ f) (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
          (fun q ↦ (Scheme.Modules.pullback i).obj (L q))
          (fun q ↦ if q ∈ T then 1 else 0)) := rfl

/-! ### Alternating sums of first differences of Euler characteristics -/

/-- Let `Z` be a closed subscheme of dimension at most `d` of a proper scheme `X` over a field, and
let `𝓜_0, …, 𝓜_d` be invertible `𝒪_X`-modules. Then

`∑_{T ⊆ {1, …, d}} (-1)^{d - |T|} (χ(Z, 𝓜_0 ⊗ ⨂_{q ∈ T} 𝓜_q|_Z) - χ(Z, ⨂_{q ∈ T} 𝓜_q|_Z)) = 0`,

since the Euler characteristics of the twists are the values of a polynomial of total degree at most
`d` ([Stacks, Tag 0BEM]). -/
theorem sum_neg_one_pow_mul_sub_chiOverField_twistedSheaf_eq_zero (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) (M : Fin (d + 1) → X.Modules)
    [∀ t, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M t)] :
    ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) *
        (chiOverField k (i ≫ f) (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
            (fun t ↦ (Scheme.Modules.pullback i).obj (M t))
            (Fin.cons 1 fun q ↦ if q ∈ T then 1 else 0)) -
          chiOverField k (i ≫ f) (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
            (fun t ↦ (Scheme.Modules.pullback i).obj (M t))
            (Fin.cons 0 fun q ↦ if q ∈ T then 1 else 0))) = 0 := by
  obtain ⟨P, hdeg, hP⟩ := exists_eulerPolynomial_twistedSheaf_of_isProper k (i ≫ f)
    (fun t ↦ (Scheme.Modules.pullback i).obj (M t)) (SheafOfModules.unit Z.ringCatSheaf)
    (DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ f))
  have hPdeg : P.totalDegree ≤ d := by
    rcases hdeg with h | h
    · simp [h]
    · exact_mod_cast h.trans ((topologicalKrullDim_subspace_le _ _).trans hd)
  have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) = 0 :=
    MvPolynomial.coeff_equivFunOnFinite_symm_one_eq_zero_of_totalDegree_lt
      (Nat.lt_succ_of_le hPdeg)
  have hval (c : ℤ) (q : ℚ) (T : Finset (Fin d)) (hq : q = c) :
      MvPolynomial.eval
          (Fin.cons q fun q ↦ if q ∈ T then (1 : ℚ) else 0 : Fin (d + 1) → ℚ) P =
        ((chiOverField k (i ≫ f) (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
          (fun t ↦ (Scheme.Modules.pullback i).obj (M t))
          (Fin.cons c fun q ↦ if q ∈ T then 1 else 0)) : ℤ) : ℚ) := by
    subst hq
    exact intCast_finCons_ite c T ▸ hP (Fin.cons c fun q ↦ if q ∈ T then (1 : ℤ) else 0)
  refine Int.cast_injective (α := ℚ) ?_
  rw [Int.cast_zero, ← hcoeff,
    ← MvPolynomial.sum_neg_one_pow_mul_sub_eval_cons_eq_coeff_one P (hPdeg.trans d.le_succ) 1]
  push_cast
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [hval 1 1 T (by norm_num), hval 0 (1 - 1) T (by norm_num)]

/-! ### The combinatorial identity -/

private theorem neg_one_pow_sub_card_insert {d : ℕ} {j : Fin d} {T : Finset (Fin d)}
    (hT : j ∉ T) : (-1 : ℤ) ^ (d - (insert j T).card) = -(-1 : ℤ) ^ (d - T.card) := by
  have hlt : T.card < d := by
    simpa using (Finset.card_lt_iff_ne_univ T).2 fun h ↦ hT (h ▸ Finset.mem_univ j)
  rw [Finset.card_insert_of_notMem hT, show d - T.card = d - (T.card + 1) + 1 by lia, pow_succ]
  ring

/-- Let `a`, `c`, `c'` and `c''` be integer-valued functions on the subsets of `{1, …, d}`, and let
`j` be an index. Suppose that the sum of `(-1)^{d - |T|} (a(T) - c'(T))` over all `T` is zero, that
`a(T) = c(T)` if `j ∈ T`, and that `a(T) = c''(T ∪ {j})` and `c(T) = c''(T)` if `j ∉ T`. Then

`∑_T (-1)^{d - |T|} c(T) = ∑_T (-1)^{d - |T|} c'(T) + ∑_T (-1)^{d - |T|} c''(T)`. -/
theorem sum_neg_one_pow_mul_eq_add_of_sum_sub_eq_zero {d : ℕ} (j : Fin d)
    (a c c' c'' : Finset (Fin d) → ℤ)
    (hsum : ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) * (a T - c' T) = 0)
    (hmem : ∀ T : Finset (Fin d), j ∈ T → a T = c T)
    (hnotMem : ∀ T : Finset (Fin d), j ∉ T → a T = c'' (insert j T))
    (hagree : ∀ T : Finset (Fin d), j ∉ T → c T = c'' T) :
    ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) * c T =
      (∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) * c' T) +
        ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) * c'' T := by
  have key : ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) * (c T - c'' T - a T) = 0 := by
    refine Finset.sum_ninvolution (fun T ↦ if j ∈ T then T.erase j else insert j T) ?_
      (fun T _ ↦ ?_) (fun _ ↦ Finset.mem_univ _) ?_
    · intro T
      by_cases hT : j ∈ T
      · have hTe : j ∉ T.erase j := Finset.notMem_erase j T
        have hins : insert j (T.erase j) = T := Finset.insert_erase hT
        have hs : (-1 : ℤ) ^ (d - T.card) = -(-1 : ℤ) ^ (d - (T.erase j).card) := by
          have h := neg_one_pow_sub_card_insert hTe
          rwa [hins] at h
        rw [ite_eq_left hT, hmem T hT, hagree _ hTe, hnotMem _ hTe, hins, hs]
        ring
      · rw [ite_eq_right hT, hagree T hT, hnotMem T hT,
          hmem _ (Finset.mem_insert_self j T), neg_one_pow_sub_card_insert hT]
        ring
    · by_cases hT : j ∈ T
      · rw [ite_eq_left hT]
        intro h
        exact Finset.notMem_erase j T (by rw [h]; exact hT)
      · rw [ite_eq_right hT]
        intro h
        exact hT (h ▸ Finset.mem_insert_self j T)
    · intro T
      by_cases hT : j ∈ T
      · rw [ite_eq_left hT, ite_eq_right (Finset.notMem_erase j T), Finset.insert_erase hT]
      · rw [ite_eq_right hT, ite_eq_left (Finset.mem_insert_self j T), Finset.erase_insert hT]
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum key
  linarith

/-- Let two families of invertible `𝒪_X`-modules agree away from `j`, and let `e` be an exponent
vector with `e_j = 0`. Then the twists of `𝒪_Z` with exponents `e` by the pullbacks of the two
families are equal. -/
private theorem twistedSheaf_pullback_eq_of_forall_ne {X Z : Scheme.{u}} {d : ℕ} (i : Z ⟶ X)
    (A B : Fin d → X.Modules)
      [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (A q)]
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (B q)] (e : Fin d → ℤ)
    (j : Fin d) (hj : e j = 0) (h : ∀ q, q ≠ j → A q = B q) :
    twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
        (fun q ↦ (Scheme.Modules.pullback i).obj (A q)) e =
      twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
        (fun q ↦ (Scheme.Modules.pullback i).obj (B q)) e :=
  twistedSheaf_eq_of_forall_tensorPower_eq _ _ fun q ↦ by
    by_cases hq : q = j
    · subst hq
      exact tensorPower_eq_of_eq_zero _ _ hj
    · exact tensorPower_congr (congrArg (fun A ↦ (Scheme.Modules.pullback i).obj A) (h q hq)) _

/-! ### Additivity of the intersection number -/

/-- The twist of `𝒪_Z` by the pullbacks to `Z` of a family of invertible modules on `X`. -/
private abbrev twistPullback {X Z : Scheme.{u}} {r : ℕ} (i : Z ⟶ X) (A : Fin r → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (A q)] (e : Fin r → ℤ) :
    Z.Modules :=
  twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
    (fun q ↦ (Scheme.Modules.pullback i).obj (A q)) e

section Slot

variable {X Z : Scheme.{u}} {d : ℕ} (i : Z ⟶ X)

/-- Inserting `j ∉ T` into the set of factors tensors the twist by the module in slot `j`. -/
private def twistPullbackInsertIso (A : Fin d → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (A q)] {j : Fin d}
    {T : Finset (Fin d)} (hT : j ∉ T) :
    twistPullback i A (fun q ↦ if q ∈ insert j T then 1 else 0) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          (Z.presheaf) (forget₂ CommRingCat RingCat) (Z.ringCatSheaf.2)⟩).obj
          (twistPullback i A fun q ↦ if q ∈ T then 1 else 0)).obj
          ((Scheme.Modules.pullback i).obj (A j))) :=
  twistedSheafSplitIso _ _ j (by simp [hT]) fun q hq ↦ by simp [Finset.mem_insert, hq]

variable (L L' L'' : Fin d → X.Modules)
  [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
  [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L' q)]
  [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L'' q)]

attribute [local instance] isInvertible_finCons

omit [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)] in
/-- The twist by `𝓛''_j` with exponent `0` and the `𝓛'_q` is the twist by the `𝓛'_q`. -/
private theorem nonempty_consTwist_zero_iso (j : Fin d) (e : Fin d → ℤ) :
    Nonempty (twistPullback i (Fin.cons (α := fun _ ↦ X.Modules) (L'' j) L') (Fin.cons 0 e) ≅
      twistPullback i L' e) :=
  ⟨twistedSheafConsZeroIso _ _ _⟩

omit [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)] in
/-- If `𝓛'` and `𝓛''` agree away from `j ∉ T`, the twist by `𝓛''_j` and the `𝓛'_q` with `q ∈ T` is
the twist by the `𝓛''_q` with `q ∈ T ∪ {j}`. -/
private theorem nonempty_consTwist_iso_of_notMem {j : Fin d} {T : Finset (Fin d)} (hT : j ∉ T)
    (h : ∀ q, q ≠ j → L' q = L'' q) :
    Nonempty (twistPullback i (Fin.cons (α := fun _ ↦ X.Modules) (L'' j) L')
        (Fin.cons 1 fun q ↦ if q ∈ T then 1 else 0) ≅
      twistPullback i L'' fun q ↦ if q ∈ insert j T then 1 else 0) :=
  ⟨twistedSheafConsOneIso _ _ _ ≪≫
    tensorProductIso Z.presheaf Z.ringCatSheaf.2
      (eqToIso (twistedSheaf_pullback_eq_of_forall_ne i L' L'' (fun q ↦ if q ∈ T then 1 else 0)
        j (by simp [hT]) h))
      (Iso.refl ((Scheme.Modules.pullback i).obj (L'' j))) ≪≫
    (twistPullbackInsertIso i L'' hT).symm⟩

/-- If `𝓛_j ≅ 𝓛'_j ⊗ 𝓛''_j`, `j ∉ T` and `𝓛` and `𝓛'` agree away from `j`, the twist by `𝓛''_j` and
the `𝓛'_q` with `q ∈ T ∪ {j}` is the twist by the `𝓛_q` with `q ∈ T ∪ {j}`. -/
private theorem nonempty_consTwist_iso_of_mem {j : Fin d} {T : Finset (Fin d)} (hT : j ∉ T)
    (h : ∀ q, q ≠ j → L' q = L q)
    (hj : L j ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj (L' j)).obj (L'' j)) :
    Nonempty (twistPullback i (Fin.cons (α := fun _ ↦ X.Modules) (L'' j) L')
        (Fin.cons 1 fun q ↦ if q ∈ insert j T then 1 else 0) ≅
      twistPullback i L fun q ↦ if q ∈ insert j T then 1 else 0) :=
  ⟨twistedSheafConsOneIso _ _ _ ≪≫
    tensorProductIso Z.presheaf Z.ringCatSheaf.2 (twistPullbackInsertIso i L' hT)
      (Iso.refl ((Scheme.Modules.pullback i).obj (L'' j))) ≪≫
    tensorProductAssociator Z.presheaf Z.ringCatSheaf.2 _
      ((Scheme.Modules.pullback i).obj (L' j)) ((Scheme.Modules.pullback i).obj (L'' j)) ≪≫
    tensorProductIso Z.presheaf Z.ringCatSheaf.2
      (eqToIso (twistedSheaf_pullback_eq_of_forall_ne i L' L (fun q ↦ if q ∈ T then 1 else 0)
        j (by simp [hT]) h))
      (((Scheme.Modules.pullback i).mapIso hj ≪≫
        pullbackTensorObjIso i (L' j) (L'' j)).symm) ≪≫
    (twistPullbackInsertIso i L hT).symm⟩

end Slot

/-- **[Stacks, Tag 0BER]** The intersection number is additive in each invertible module. Let `Z` be
a closed subscheme of dimension at most `d` of a proper scheme `X` over a field `k`. If `𝓛_j ≅ 𝓛_j'
⊗ 𝓛_j''`, and the three families `𝓛`, `𝓛'` and `𝓛''` of invertible `𝒪_X`-modules agree away from
`j`, then

`(𝓛_1 ⋯ 𝓛_j ⋯ 𝓛_d · Z) = (𝓛_1 ⋯ 𝓛_j' ⋯ 𝓛_d · Z) + (𝓛_1 ⋯ 𝓛_j'' ⋯ 𝓛_d · Z)`. -/
@[stacks 0BER "additivity of the intersection number in each invertible module"]
theorem intersectionNumber_tensor (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) (j : Fin d) (L L' L'' : Fin d → X.Modules)
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L q)]
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L' q)]
    [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L'' q)]
    (hL' : ∀ q, q ≠ j → L' q = L q) (hL'' : ∀ q, q ≠ j → L'' q = L q)
    (hj : L j ≅ (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj ((L' j))).obj ((L'' j)))) :
    intersectionNumber k f i d hd L =
      intersectionNumber k f i d hd L' + intersectionNumber k f i d hd L'' := by
  have hinv := isInvertible_finCons (L'' j) L'
  let χ {r : ℕ} (A : Fin r → X.Modules)
      [∀ q, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (A q)] (e : Fin r → ℤ) :
        ℤ :=
    chiOverField k (i ≫ f) (twistPullback i A e)
  let M : Fin (d + 1) → X.Modules := Fin.cons (α := fun _ ↦ X.Modules) (L'' j) L'
  have hzero (e : Fin d → ℤ) : χ L' e = χ M (Fin.cons 0 e) :=
    (chiOverField_eq_of_iso k (i ≫ f) (nonempty_consTwist_zero_iso i L' L'' j e).some).symm
  have hsum : ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) *
      (χ M (Fin.cons 1 fun q ↦ if q ∈ T then 1 else 0) - χ L' fun q ↦ if q ∈ T then 1 else 0) = 0 :=
    (Finset.sum_congr rfl fun T _ ↦ by rw [hzero]).trans
      (sum_neg_one_pow_mul_sub_chiOverField_twistedSheaf_eq_zero k f i d hd M)
  rw [intersectionNumber_eq_sum_chiOverField k f i d hd L,
    intersectionNumber_eq_sum_chiOverField k f i d hd L',
    intersectionNumber_eq_sum_chiOverField k f i d hd L'']
  refine sum_neg_one_pow_mul_eq_add_of_sum_sub_eq_zero j
    (fun T ↦ χ M (Fin.cons 1 fun q ↦ if q ∈ T then 1 else 0)) _ _ _ hsum
    (fun T hT ↦ ?_) (fun T hT ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨S, hS, rfl⟩ : ∃ S, j ∉ S ∧ insert j S = T :=
      ⟨T.erase j, Finset.notMem_erase j T, Finset.insert_erase hT⟩
    exact chiOverField_eq_of_iso k (i ≫ f)
      (nonempty_consTwist_iso_of_mem i L L' L'' hS hL' hj).some
  · exact chiOverField_eq_of_iso k (i ≫ f) (nonempty_consTwist_iso_of_notMem i L' L'' hT
      fun q hq ↦ (hL' q hq).trans (hL'' q hq).symm).some
  · exact congrArg (chiOverField k (i ≫ f))
      (twistedSheaf_pullback_eq_of_forall_ne i L L'' (fun q ↦ if q ∈ T then 1 else 0) j
        (by simp [hT]) fun q hq ↦ (hL'' q hq).symm)

end AlgebraicGeometry
