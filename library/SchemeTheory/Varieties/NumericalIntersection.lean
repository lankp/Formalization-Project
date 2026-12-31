/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.Varieties.CurveEulerBridge.Basic

/-!
# Numerical intersection numbers on a proper scheme over a field

Let `k` be a field, let `X` be a proper scheme over `k`, let `i : Z ⟶ X` be a closed subscheme
of dimension at most `d` and let `𝓛_1, …, 𝓛_d` be invertible `𝒪_X`-modules. The intersection
number `(𝓛_1 ⋯ 𝓛_d · Z)` is the coefficient of `n_1 ⋯ n_d` in the numerical polynomial

`χ(Z, 𝓛_1^{⊗ n_1} ⊗ ⋯ ⊗ 𝓛_d^{⊗ n_d}|_Z)`.

The coefficient of `n_1 ⋯ n_d` in a polynomial `P` of total degree at most `d` is the `d`-fold mixed
finite difference `∑_{T ⊆ {1, …, d}} (-1)^{d - |T|} P(1_T)` of its values at the indicator
functions `1_T`. The intersection number is defined by this alternating sum of Euler
characteristics, so it is an integer by definition.

## Main definitions

* `AlgebraicGeometry.intersectionNumber`: the intersection number `(𝓛_1 ⋯ 𝓛_d · Z)`.

## Main results

* `AlgebraicGeometry.isCoherent_twistedSheafUnitPullback`: the twists of `𝒪_Z` are coherent.
* `AlgebraicGeometry.intersectionNumber_eq_sum`: the defining alternating sum.
* `AlgebraicGeometry.intersectionNumber_eq_sum_eulerCharacteristic`: the same sum written with
  `AlgebraicGeometry.eulerCharacteristic`.
* `AlgebraicGeometry.intersectionNumber_eq_coeff`: the intersection number is the coefficient of
  `n_1 ⋯ n_d` in every rational polynomial of total degree at most `d` whose values at the
  integral tuples are the Euler characteristics of the twists.
* `AlgebraicGeometry.intersectionNumber_zero`: for `d = 0` the intersection number is `χ(Z, 𝒪_Z)`.
* `AlgebraicGeometry.intersectionNumber_one_eq_invertibleCurveDegree`: `(𝓛 · Z) = deg(𝓛|_Z)` for
  `Z` of dimension at most one.

## References

* [Stacks Project, Tag 0BEP](https://stacks.math.columbia.edu/tag/0BEP)
* [Stacks Project, Tag 0BEQ](https://stacks.math.columbia.edu/tag/0BEQ)
* [Stacks Project, Tag 0BEY](https://stacks.math.columbia.edu/tag/0BEY)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

open DCAG.SheafOfModules.Invertible

/-! ### The restriction of an invertible module to a subscheme -/

/-- The pullback of an invertible module along a morphism of schemes is invertible ([Stacks, Tag
0B8L]). -/
instance isInvertible_pullbackObj {X Z : Scheme.{u}} (i : Z ⟶ X) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj L) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback i L

/-! ### The intersection number -/

/-- **[Stacks, Tag 0BEP]** Let `X` be a proper scheme over a field `k`, let `i : Z ⟶ X` be a closed
subscheme of dimension at most `d` and let `𝓛_1, …, 𝓛_d` be invertible `𝒪_X`-modules. The
intersection number `(𝓛_1 ⋯ 𝓛_d · Z)` is the integer

`∑_{T ⊆ {1, …, d}} (-1)^{d - |T|} χ(Z, ⨂_{j ∈ T} 𝓛_j|_Z)`,

where `χ` is the alternating sum of the dimensions over `k` of the cohomology groups. By
`AlgebraicGeometry.intersectionNumber_eq_coeff` it is the coefficient of `n_1 ⋯ n_d` in the
numerical polynomial `χ(Z, 𝓛_1^{⊗ n_1} ⊗ ⋯ ⊗ 𝓛_d^{⊗ n_d}|_Z)`. -/
@[stacks 0BEP, sga "6 XIII 2.1", sga "6 X 4.4" "defn of (L_1..L_d;F)"]
noncomputable def intersectionNumber (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (_hd : topologicalKrullDim Z ≤ d) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] : ℤ :=
  ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) *
    ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k (cohomologyOverField k (i ≫ f)
        (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
          (fun j ↦ (Scheme.Modules.pullback i).obj (L j))
          (fun j ↦ if j ∈ T then 1 else 0)) n) : ℤ)

/-- The intersection number `(𝓛_1 ⋯ 𝓛_d · Z)` is the sum over the subsets `T` of `{1, …, d}` of
`(-1)^{d - |T|}` times the alternating sum of the dimensions of the cohomology groups of `⨂_{j ∈ T}
𝓛_j|_Z`. -/
theorem intersectionNumber_eq_sum (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    intersectionNumber k f i d hd L =
      ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) *
        ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
          (Module.finrank k (cohomologyOverField k (i ≫ f)
            (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
              (fun j ↦ (Scheme.Modules.pullback i).obj (L j))
              (fun j ↦ if j ∈ T then 1 else 0)) n) : ℤ) := rfl

/-- Let `Z` be a closed subscheme of a proper scheme `X` over a field and let `𝓛_1, …, 𝓛_d` be
invertible `𝒪_X`-modules. Then `𝓛_1^{⊗ n_1} ⊗ ⋯ ⊗ 𝓛_d^{⊗ n_d}|_Z` is a coherent `𝒪_Z`-module for all
integers `n_1, …, n_d`. -/
theorem isCoherent_twistedSheafUnitPullback (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    {d : ℕ} (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] (n : Fin d → ℤ) :
    (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
      (fun j ↦ (Scheme.Modules.pullback i).obj (L j)) n).IsCoherent :=
  have : (SheafOfModules.unit Z.ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ f)
  twistedSheaf_isCoherent _ _ n

/-- The intersection number is the `d`-fold mixed finite difference of Euler characteristics

`(𝓛_1 ⋯ 𝓛_d · Z) = ∑_{T ⊆ {1, …, d}} (-1)^{d - |T|} χ(Z, ⨂_{j ∈ T} 𝓛_j|_Z)`. -/
theorem intersectionNumber_eq_sum_eulerCharacteristic (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    intersectionNumber k f i d hd L =
      ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) *
        @eulerCharacteristic k _ Z (i ≫ f) inferInstance
          (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
            (fun j ↦ (Scheme.Modules.pullback i).obj (L j))
            (fun j ↦ if j ∈ T then 1 else 0))
          (isCoherent_twistedSheafUnitPullback k f i L fun j ↦ if j ∈ T then 1 else 0) := rfl

/-- **[Stacks, Tag 0BEP]** Let `P` be a rational polynomial in `d` variables of total degree at most
`d` whose values at the integral tuples `(n_1, …, n_d)` are the Euler characteristics `χ(Z, 𝓛_1^{⊗
n_1} ⊗ ⋯ ⊗ 𝓛_d^{⊗ n_d}|_Z)`. Then the intersection number `(𝓛_1 ⋯ 𝓛_d · Z)` is the coefficient of
`n_1 ⋯ n_d` in `P`. -/
@[stacks 0BEP "the coefficient of n_1 ⋯ n_d",
  sga "6 XIII 2.1" "coeff of n_1⋯n_s",
  sga "6 X 4.4" "defn of (L_1..L_d;F)"]
theorem intersectionNumber_eq_coeff (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (d : ℕ) (hd : topologicalKrullDim Z ≤ d) (L : Fin d → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    (P : MvPolynomial (Fin d) ℚ)
    (hP : ∀ n : Fin d → ℤ, MvPolynomial.eval (fun j ↦ (n j : ℚ)) P =
      ((@eulerCharacteristic k _ Z (i ≫ f) inferInstance
        (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
          (fun j ↦ (Scheme.Modules.pullback i).obj (L j)) n)
        (isCoherent_twistedSheafUnitPullback k f i L n) : ℤ) : ℚ))
    (hdeg : P.totalDegree ≤ d) :
    ((intersectionNumber k f i d hd L : ℤ) : ℚ) =
      P.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
  have hval : ∀ T : Finset (Fin d),
      MvPolynomial.eval (fun j ↦ if j ∈ T then (1 : ℚ) else 0) P =
        ((@eulerCharacteristic k _ Z (i ≫ f) inferInstance
          (twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
            (fun j ↦ (Scheme.Modules.pullback i).obj (L j))
            (fun j ↦ if j ∈ T then 1 else 0))
          (isCoherent_twistedSheafUnitPullback k f i L
            fun j ↦ if j ∈ T then 1 else 0) : ℤ) : ℚ) := by
    intro T
    have h := hP fun j ↦ if j ∈ T then (1 : ℤ) else 0
    rw [show (fun j : Fin d ↦ (((if j ∈ T then (1 : ℤ) else 0) : ℤ) : ℚ)) =
        fun j : Fin d ↦ if j ∈ T then (1 : ℚ) else 0 from
      funext fun j ↦ by split_ifs <;> simp] at h
    exact h
  rw [← MvPolynomial.sum_neg_one_pow_mul_eval_indicator_eq_coeff_one P hdeg,
    intersectionNumber_eq_sum_eulerCharacteristic]
  push_cast
  exact Finset.sum_congr rfl fun T _ ↦ by rw [hval T]

/-- A polynomial in `d` variables of total degree less than `d` has no term `x_1 ⋯ x_d`. -/
theorem _root_.MvPolynomial.coeff_equivFunOnFinite_symm_one_eq_zero_of_totalDegree_lt {R : Type*}
    [CommSemiring R] {d : ℕ} {P : MvPolynomial (Fin d) R} (h : P.totalDegree < d) :
    P.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) = 0 := by
  have hs : (Finsupp.equivFunOnFinite.symm fun _ : Fin d ↦ 1).support = Finset.univ := by
    ext
    simp
  refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
  rw [hs]
  simpa using h

/-- The integer vector `(m, 1_S)` with first entry `m`, followed by the indicator function of `S ⊆
{1, …, d}`, has as its image in `ℚ^{d+1}` the rational vector `(m, 1_S)`. -/
theorem intCast_finCons_ite {d : ℕ} (m : ℤ) (S : Finset (Fin d)) :
    (fun t : Fin (d + 1) ↦
        (((Fin.cons m fun l ↦ if l ∈ S then (1 : ℤ) else 0 : Fin (d + 1) → ℤ) t : ℤ) : ℚ)) =
      (Fin.cons (m : ℚ) fun l ↦ if l ∈ S then (1 : ℚ) else 0 : Fin (d + 1) → ℚ) := by
  refine funext fun t ↦ Fin.cases (by simp) (fun l ↦ ?_) t
  simp only [Fin.cons_succ]
  split_ifs <;> simp

/-- For `d = 0` the intersection number of a closed subscheme `Z` of dimension at most zero is the
Euler characteristic `χ(Z, 𝒪_Z)` of its structure sheaf. -/
theorem intersectionNumber_zero (k : Type u) [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (hd : topologicalKrullDim Z ≤ (0 : ℕ)) (L : Fin 0 → X.Modules)
    [∀ j, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    intersectionNumber k f i 0 hd L =
      @eulerCharacteristic k _ Z (i ≫ f) inferInstance (SheafOfModules.unit Z.ringCatSheaf)
        (DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ f)) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
  rw [intersectionNumber_eq_sum, huniv, Finset.sum_singleton, Finset.card_empty, Nat.sub_self,
    pow_zero, one_mul]
  exact (@eulerCharacteristic_eq_finsum k _ Z (i ≫ f) _ (SheafOfModules.unit Z.ringCatSheaf)
    (DCAG.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (i ≫ f))).symm

/-! ### Intersection numbers in dimension one -/

private theorem finsum_finrank_cohomologyOverField_eq_of_iso (k : Type u) [Field k]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) {M N : Z.Modules} (e : M ≅ N) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k g M n) : ℤ)) =
      ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k g N n) : ℤ) :=
  finsum_congr fun n ↦ by rw [finrank_cohomologyOverField_eq_of_iso k g e n]

/-- **[Stacks, Tag 0BEY]** Let `Z` be a closed subscheme of dimension at most one of a proper scheme
`X` over a field `k`, and let `𝓛` be an invertible `𝒪_X`-module. Then the intersection number `(𝓛 ·
Z)` is the degree `deg(𝓛|_Z)` of [Stacks, Tag 0AYR]. -/
@[stacks 0BEY]
theorem intersectionNumber_one_eq_invertibleCurveDegree (k : Type u) [Field k]
    {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (i : Z ⟶ X) [IsClosedImmersion i]
    (hdim : topologicalKrullDim Z ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    intersectionNumber k f i 1 hdim (fun _ ↦ L) =
      invertibleCurveDegree k (i ≫ f) hdim ((Scheme.Modules.pullback i).obj L) := by
  classical
  have e₁ : twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
      (fun _ : Fin 1 ↦ (Scheme.Modules.pullback i).obj L) (fun _ ↦ (1 : ℤ)) ≅
        (Scheme.Modules.pullback i).obj L :=
    tensorProductIso Z.presheaf Z.ringCatSheaf.2 (Iso.refl _)
        (DCAG.SheafOfModules.TensorPower.tensorPowerOneIso Z.presheaf Z.ringCatSheaf.2
          ((Scheme.Modules.pullback i).obj L)) ≪≫
      tensorProductLeftUnitor Z.presheaf Z.ringCatSheaf.2
        ((Scheme.Modules.pullback i).obj L)
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hzero : (fun j : Fin 1 ↦ if j ∈ (∅ : Finset (Fin 1)) then (1 : ℤ) else 0) = 0 := by
    simp [funext_iff]
  have hone : (fun j : Fin 1 ↦ if j ∈ ({0} : Finset (Fin 1)) then (1 : ℤ) else 0) =
      fun _ ↦ (1 : ℤ) := by
    funext j
    simp [Subsingleton.elim j 0]
  have hdeg : invertibleCurveDegree k (i ≫ f) hdim ((Scheme.Modules.pullback i).obj L) =
      (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k (i ≫ f)
          ((Scheme.Modules.pullback i).obj L) n) : ℤ)) -
        ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k (i ≫ f)
          (SheafOfModules.unit Z.ringCatSheaf) n) : ℤ) := rfl
  refine (intersectionNumber_eq_sum k f i 1 hdim fun _ ↦ L).trans ?_
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton, hzero, hone,
    finsum_finrank_cohomologyOverField_eq_of_iso k (i ≫ f)
      (twistedSheafZeroIso (SheafOfModules.unit Z.ringCatSheaf)
        (fun _ : Fin 1 ↦ (Scheme.Modules.pullback i).obj L)),
    finsum_finrank_cohomologyOverField_eq_of_iso k (i ≫ f) e₁, hdeg]
  simp only [Finset.card_empty, Finset.card_singleton]
  ring

end AlgebraicGeometry
