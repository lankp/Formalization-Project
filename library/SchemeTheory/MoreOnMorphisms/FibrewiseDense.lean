/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/FibrewiseDense.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.SeparableBaseChange
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.MoreOnFlatness.GeometricallyIntegral.OpenLocus
public import SchemeTheory.MoreOnMorphisms.ReducedLocus

/-!
# Spreading out of scheme-theoretic density in the fibres

Let `A` be a domain and `B` an `A`-algebra of finite type.  The open `D(g₁) ∪ … ∪ D(gₘ)` is
scheme-theoretically dense in `Spec B` if and only if `b ↦ (g₁ b, …, gₘ b)` is injective.  If this
holds after base change to the fraction field of `A`, it holds after base change to the residue
fields of a nonempty open of `Spec A`.

## Main definitions

* `Module.smulTuple`: the map `n ↦ (g₁ n, …, gₘ n)`.

## Main results

* `Algebra.eq_zero_of_forall_exists_pow_mul_eq_zero`: if `0` is the only element annihilated by all
  `g j`, it is the only one annihilated by a power of each `g j`.
* `Algebra.isReduced_of_forall_isReduced_away`: a ring is reduced if a scheme-theoretically dense
  union of reduced basic opens is given.
* `Algebra.exists_ne_zero_forall_injective_lTensor`: injectivity of a map of finite modules spreads
  out from the generic fibre.
* `Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus_of_forall_isReduced_away`:
  geometric reducedness of the fibres spreads out if a dense union of basic opens has geometrically
  reduced fibres.

## References

* [Stacks Project, Tag 0573](0573)
* [Stacks Project, Tag 0578](0578)
* [Stacks Project, Tag 056C](056C)
* [Stacks Project, Tag 056E](056E)
* [Stacks Project, Tag 0565](0565)
-/

@[expose] public section

open TensorProduct

universe u

namespace Algebra

section Annihilator

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Let `0` be the only element of `R` annihilated by all `g j`.  Then it is the only element
annihilated by a power of each `g j`. -/
theorem eq_zero_of_forall_exists_pow_mul_eq_zero (g : Fin m → R)
    (hann : ∀ b : R, (∀ j, g j * b = 0) → b = 0) (b : R)
    (hb : ∀ j, ∃ n : ℕ, g j ^ n * b = 0) : b = 0 := by
  have hle : Ideal.span (Set.range g) ≤ (Submodule.span R {b}).annihilator.radical := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨n, hn⟩ := hb j
    exact ⟨n, (Submodule.mem_annihilator_span_singleton _ _).mpr hn⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Submodule.fg_span (Set.finite_range g))
  have key (k : ℕ) (h : ∀ c ∈ Ideal.span (Set.range g) ^ k, c * b = 0) : b = 0 := by
    induction k with
    | zero => simpa using h 1 (by simp)
    | succ k ih =>
      refine ih fun c hc ↦ hann _ fun j ↦ ?_
      rw [← mul_assoc]
      exact h _ (by
        rw [pow_succ']
        exact Ideal.mul_mem_mul (Ideal.subset_span ⟨j, rfl⟩) hc)
  exact key k fun c hc ↦ (Submodule.mem_annihilator_span_singleton _ _).mp (hk hc)

/-- Let `0` be the only element of `R` annihilated by all `g j`, and let the localizations `R_{g j}`
be reduced.  Then `R` is reduced. -/
theorem isReduced_of_forall_isReduced_away (g : Fin m → R)
    (hann : ∀ b : R, (∀ j, g j * b = 0) → b = 0)
    (hred : ∀ j, IsReduced (Localization.Away (g j))) : IsReduced R := by
  refine ⟨fun x hx ↦ eq_zero_of_forall_exists_pow_mul_eq_zero g hann x fun j ↦ ?_⟩
  have h0 : algebraMap R (Localization.Away (g j)) x = 0 :=
    (hred j).eq_zero _ (hx.map (algebraMap R (Localization.Away (g j))))
  obtain ⟨⟨s, n, rfl⟩, hs⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (g j))
      (Localization.Away (g j)) x).mp h0
  exact ⟨n, hs⟩

end Annihilator

section Tuple

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B N K : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N] [CommRing K] [Algebra A K]

/-- The `B`-linear map `n ↦ (g₁ n, …, gₘ n)` from `N` to `Nᵐ`. -/
def _root_.Module.smulTuple {m : ℕ} (g : Fin m → B) : N →ₗ[B] (Fin m → N) :=
  LinearMap.pi fun j ↦ LinearMap.lsmul B N (g j)

/-- The components of `K ⊗ Nᵐ ≃ (K ⊗ N)ᵐ` are the base changes of the projections. -/
private theorem piRight_apply_eq_lTensor_proj {m : ℕ} (w : K ⊗[A] (Fin m → N)) (j : Fin m) :
    _root_.TensorProduct.piRight A A K (fun _ : Fin m ↦ N) w j
      = LinearMap.lTensor K (LinearMap.proj j : (Fin m → N) →ₗ[A] N) w := by
  induction w using TensorProduct.inductionOn with
  | tmul c v => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- Under `K ⊗ N ≃ N ⊗ K`, the base change of the multiplication by `b` on `N` is the multiplication
by `b`. -/
private theorem comm_lTensor_lsmul (b : B) (z : K ⊗[A] N) :
    (_root_.TensorProduct.comm A K N)
        (LinearMap.lTensor K ((LinearMap.lsmul B N b).restrictScalars A) z)
      = b • (_root_.TensorProduct.comm A K N) z := by
  induction z using TensorProduct.inductionOn with
  | tmul c n => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [hx, hy]

/-- The base change to `K` of `n ↦ (g₁ n, …, gₘ n)` is injective if and only if `0` is the only
element of `N ⊗[A] K` annihilated by all `g j`. -/
theorem _root_.Module.injective_lTensor_smulTuple_iff {m : ℕ} (g : Fin m → B) :
    Function.Injective
        (LinearMap.lTensor K ((Module.smulTuple (N := N) g).restrictScalars A)) ↔
      ∀ ξ : N ⊗[A] K, (∀ j, g j • ξ = 0) → ξ = 0 := by
  have hproj (j : Fin m) : (LinearMap.proj j : (Fin m → N) →ₗ[A] N) ∘ₗ
      ((Module.smulTuple (N := N) g).restrictScalars A)
      = (LinearMap.lsmul B N (g j)).restrictScalars A := rfl
  have h (z : K ⊗[A] N) :
      LinearMap.lTensor K ((Module.smulTuple (N := N) g).restrictScalars A) z = 0 ↔
        ∀ j, g j • _root_.TensorProduct.comm A K N z = 0 := by
    rw [← (_root_.TensorProduct.piRight A A K fun _ : Fin m ↦ N).map_eq_zero_iff, funext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [piRight_apply_eq_lTensor_proj, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hproj j,
      ← comm_lTensor_lsmul, (_root_.TensorProduct.comm A K N).map_eq_zero_iff, Pi.zero_apply]
  rw [injective_iff_map_eq_zero]
  exact ⟨fun H ξ hξ ↦ (_root_.TensorProduct.comm A K N).symm.map_eq_zero_iff.mp
      (H _ ((h _).mpr fun j ↦ by simpa using hξ j)),
    fun H z hz ↦ (_root_.TensorProduct.comm A K N).map_eq_zero_iff.mp (H _ ((h z).mp hz))⟩

/-- The element `0` is the only one of `K ⊗[A] B` annihilated by all `1 ⊗ g j` if and only if it is
the only one of `B ⊗[A] K` annihilated by all `g j`. -/
private theorem forall_mul_eq_zero_iff {m : ℕ} (g : Fin m → B) :
    (∀ z : K ⊗[A] B, (∀ j, ((1 : K) ⊗ₜ g j) * z = 0) → z = 0) ↔
      ∀ ξ : B ⊗[A] K, (∀ j, g j • ξ = 0) → ξ = 0 := by
  let e := Algebra.TensorProduct.comm A K B
  have he (j : Fin m) (z : K ⊗[A] B) : e (((1 : K) ⊗ₜ g j) * z) = g j • e z := by
    rw [map_mul, Algebra.smul_def, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  exact ⟨fun h ξ hξ ↦ (map_eq_zero_iff e.symm e.symm.injective).mp
      (h _ fun j ↦ e.injective (by rw [he, e.apply_symm_apply, hξ, map_zero])),
    fun h z hz ↦ (map_eq_zero_iff e e.injective).mp
      (h _ fun j ↦ by rw [← he, hz, map_zero])⟩

end Tuple

section SpreadOut

/-- If `Q_f` is free over `A_f`, then `A_f ⊗[A] Q` is flat over `A_f`. -/
theorem flat_baseChange_of_isFinitePresentationFreeAway
    {A B Q : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup Q] [Module B Q] [Module A Q] [IsScalarTower A B Q] (f : A)
    (h : Algebra.IsFinitePresentationFreeAway A B Q f) :
    Module.Flat (Localization.Away f) (Localization.Away f ⊗[A] Q) := by
  have hfree : Module.Free (Localization.Away f)
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers f)) ⊗[B] Q) := h.2.2.2
  let l : Q →ₗ[B] Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers f)) ⊗[B] Q :=
    TensorProduct.mk B _ Q 1
  have h1 : IsLocalizedModule (Submonoid.powers (algebraMap A B f)) l := by
    rw [← Algebra.algebraMapSubmonoid_powers]
    exact inferInstance
  have h3 := (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) (Localization.Away f)
    (l.restrictScalars A)).mp (IsLocalizedModule.restrictScalars_powers f l)
  have : Module.Flat (Localization.Away f)
      (Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers f)) ⊗[B] Q) :=
    Module.Flat.of_free
  exact Module.Flat.of_linearEquiv h3.equiv

/-- If each `x : X` is annihilated by some `a : A` that is a unit in `E`, then `E ⊗[A] X = 0`. -/
theorem subsingleton_tensorProduct_of_forall_exists_smul_eq_zero {A E X : Type u} [CommRing A]
    [CommRing E] [Algebra A E] [AddCommGroup X] [Module A X]
    (hX : ∀ x : X, ∃ a : A, IsUnit (algebraMap A E a) ∧ a • x = 0) :
    Subsingleton (E ⊗[A] X) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨a, ha, hax⟩ := hX x
    refine ha.smul_eq_zero.mp ?_
    rw [algebraMap_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul, hax,
      TensorProduct.tmul_zero]
  | add z w hz hw => rw [hz, hw, add_zero]

/-- For `A → E → K`, if the base change to `K` of the base change of `φ` to `E` is injective, so is
that of `φ`. -/
theorem injective_lTensor_of_injective_lTensor_baseChange
    {A E K M N : Type u} [CommRing A] [CommRing E] [Algebra A E] [CommRing K] [Algebra A K]
    [Algebra E K] [IsScalarTower A E K]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N)
    (h : Function.Injective (LinearMap.lTensor K (LinearMap.baseChange E φ))) :
    Function.Injective (LinearMap.lTensor K φ) := by
  have hcomm := AlgebraTensorModule.lTensor_comp_cancelBaseChange A E K
    (M := K) (N := M) (Q := N) φ
  have hT : Function.Injective
      (AlgebraTensorModule.lTensor K K (AlgebraTensorModule.lTensor E E φ)) := h
  intro x y hxy
  obtain ⟨u, rfl⟩ := (AlgebraTensorModule.cancelBaseChange A E K K M).surjective x
  obtain ⟨v, rfl⟩ := (AlgebraTensorModule.cancelBaseChange A E K K M).surjective y
  have h1 := LinearMap.congr_fun hcomm u
  have h2 := LinearMap.congr_fun hcomm v
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at h1 h2
  have hxy' : (AlgebraTensorModule.cancelBaseChange A E K K N)
      ((AlgebraTensorModule.lTensor K K (AlgebraTensorModule.lTensor E E φ)) u) =
      (AlgebraTensorModule.cancelBaseChange A E K K N)
      ((AlgebraTensorModule.lTensor K K (AlgebraTensorModule.lTensor E E φ)) v) := by
    rw [← h1, ← h2]; exact hxy
  exact congrArg _ (hT ((AlgebraTensorModule.cancelBaseChange A E K K N).injective hxy'))

/-- Let `M → N → Q → 0` be exact over `A`, and let `E` be flat over `A` such that `E ⊗ Q` is flat
over `E` and `E ⊗ ker φ = 0`.  Then `φ : M → N` is injective after base change to each `E`-algebra
`K`. -/
private theorem injective_lTensor_of_flat_quotient_of_subsingleton_ker
    {A E K M N Q : Type u} [CommRing A] [CommRing E] [Algebra A E] [Module.Flat A E] [CommRing K]
    [Algebra A K] [Algebra E K] [IsScalarTower A E K] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup Q] [Module A Q] (φ : M →ₗ[A] N) (ψ : N →ₗ[A] Q)
    (hex : Function.Exact φ ψ) (hψ : Function.Surjective ψ) (hQ : Module.Flat E (E ⊗[A] Q))
    (hker : Subsingleton (E ⊗[A] LinearMap.ker φ)) :
    Function.Injective (LinearMap.lTensor K φ) := by
  have hinj : Function.Injective (LinearMap.lTensor E φ) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ :=
      (Module.Flat.lTensor_exact E (LinearMap.exact_subtype_ker_map φ) z).mp hz
    rw [Subsingleton.elim w 0, map_zero]
  refine injective_lTensor_of_injective_lTensor_baseChange (E := E) φ ?_
  exact (flat_tor_zero (N := K) (LinearMap.baseChange E φ) (LinearMap.baseChange E ψ)
    (by rwa [LinearMap.baseChange_eq_lTensor])
    (by
      rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
      exact Module.Flat.lTensor_exact E hex)
    (by rw [LinearMap.baseChange_eq_lTensor]; exact LinearMap.lTensor_surjective E hψ)).1

/-- If `φ` is injective after base change to the fraction field of `A`, each element of its kernel
is annihilated by a nonzero element of `A`. -/
private theorem exists_ne_zero_smul_eq_zero_of_injective_lTensor_fractionRing
    {A M N : Type u} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N)
    (hgen : Function.Injective (LinearMap.lTensor (FractionRing A) φ))
    (x : M) (hx : φ x = 0) : ∃ c : A, c ≠ 0 ∧ c • x = 0 := by
  have h0 : (TensorProduct.mk A (FractionRing A) M 1) x = 0 := by
    refine hgen ?_
    change LinearMap.lTensor (FractionRing A) φ ((1 : FractionRing A) ⊗ₜ x) =
      LinearMap.lTensor (FractionRing A) φ 0
    simp [hx]
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq
    (S := nonZeroDivisors A) (f := TensorProduct.mk A (FractionRing A) M 1)
    (x₁ := x) (x₂ := 0) (by rw [h0, map_zero])
  exact ⟨(c : A), nonZeroDivisors.ne_zero c.2, by simpa [Submonoid.smul_def] using hc⟩

variable {A B M N : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  [Algebra.FiniteType A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

/-- Let `A` be a domain and `M` an `A`-module with `A_f ⊗[A] M` flat over `A_f`, for some `f ≠ 0`.
Then an element of `M` annihilated by a nonzero element of `A` is annihilated by a power of `f`. -/
theorem exists_pow_smul_eq_zero_of_flat_baseChange {A M : Type u} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] {f : A} (hf0 : f ≠ 0)
    (hflat : Module.Flat (Localization.Away f) (Localization.Away f ⊗[A] M))
    {x : M} {c : A} (hc0 : c ≠ 0) (hcx : c • x = 0) :
    ∃ n : ℕ, f ^ n • x = 0 := by
  have := IsLocalization.Away.isDomain (S := Localization.Away f) hf0
  have hinj : Function.Injective (algebraMap A (Localization.Away f)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have hreg : IsSMulRegular (Localization.Away f ⊗[A] M) (algebraMap A (Localization.Away f) c) :=
    Module.IsTorsionFree.isSMulRegular
      (IsRegular.of_ne_zero ((map_ne_zero_iff _ hinj).mpr hc0))
  have hz : TensorProduct.mk A (Localization.Away f) M 1 x = 0 := by
    refine hreg ?_
    simp only [smul_zero, algebraMap_smul]
    rw [← map_smul, hcx, map_zero]
  obtain ⟨⟨_, n, rfl⟩, hs⟩ := IsLocalizedModule.exists_of_eq
    (S := Submonoid.powers f) (f := TensorProduct.mk A (Localization.Away f) M 1)
    (x₁ := x) (x₂ := 0) (by rw [hz, map_zero])
  exact ⟨n, by simpa [Submonoid.smul_def] using hs⟩

variable {A B M N : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  [Algebra.FiniteType A B]
  [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
  [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

/-- Let `φ : M → N` be injective after base change to the fraction field of `A`, and let `M` be flat
over `A` after inverting `f ≠ 0`.  Then the kernel of `φ` vanishes after inverting `f`. -/
private theorem subsingleton_tensorProduct_ker (φ : M →ₗ[A] N)
    (hgen : Function.Injective (LinearMap.lTensor (FractionRing A) φ)) {f : A} (hf : f ≠ 0)
    (hM : Module.Flat (Localization.Away f) (Localization.Away f ⊗[A] M)) :
    Subsingleton (Localization.Away f ⊗[A] LinearMap.ker φ) := by
  refine subsingleton_tensorProduct_of_forall_exists_smul_eq_zero fun x ↦ ?_
  obtain ⟨d, hd0, hdx⟩ :=
    exists_ne_zero_smul_eq_zero_of_injective_lTensor_fractionRing _ hgen (x : M) x.2
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_flat_baseChange hf hM hd0 hdx
  refine ⟨f ^ n, ?_, Subtype.ext hn⟩
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit f).pow n

omit [IsDomain A] [Algebra.FiniteType A B] in
/-- Let `f` be an element of `A` such that the cokernel of `φ` becomes flat, and its kernel zero,
after inverting `f`.  Then `φ` is injective after base change to each `A`-algebra in which `f` is a
unit. -/
private theorem injective_lTensor_of_isUnit (φ : M →ₗ[B] N) {f : A}
    (hQ : Module.Flat (Localization.Away f) (Localization.Away f ⊗[A] (N ⧸ LinearMap.range φ)))
    (hker : Subsingleton (Localization.Away f ⊗[A] LinearMap.ker (φ.restrictScalars A)))
    {K : Type u} [CommRing K] [Algebra A K] (hK : IsUnit (algebraMap A K f)) :
    Function.Injective (LinearMap.lTensor K (φ.restrictScalars A)) := by
  let _ : Algebra (Localization.Away f) K := (IsLocalization.Away.lift f hK).toAlgebra
  have : IsScalarTower A (Localization.Away f) K :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq f hK x).symm
  have : Module.Flat A (Localization.Away f) := IsLocalization.flat _ (Submonoid.powers f)
  exact injective_lTensor_of_flat_quotient_of_subsingleton_ker (E := Localization.Away f)
    (φ.restrictScalars A) ((LinearMap.range φ).mkQ.restrictScalars A)
    (LinearMap.exact_map_mkQ_range φ) (LinearMap.range φ).mkQ_surjective hQ hker

/-- Let `B` be of finite type over a domain `A`, and `φ` a map of finite `B`-modules that is
injective after base change to the fraction field of `A`.  Then there is `f ≠ 0` in `A` such that
`φ` is injective after base change to each `A`-algebra in which `f` is a unit. -/
theorem exists_ne_zero_forall_injective_lTensor
    [Module.Finite B M] [Module.Finite B N] (φ : M →ₗ[B] N)
    (hgen : Function.Injective (LinearMap.lTensor (FractionRing A) (φ.restrictScalars A))) :
    ∃ f : A, f ≠ 0 ∧ ∀ (K : Type u) [CommRing K] [Algebra A K], IsUnit (algebraMap A K f) →
      Function.Injective (LinearMap.lTensor K (φ.restrictScalars A)) := by
  obtain ⟨b, hb0, hb⟩ := Algebra.exists_ne_zero_isFinitePresentationFreeAway
    (R := A) (S := B) (M := N ⧸ LinearMap.range φ)
  obtain ⟨c, hc0, hc⟩ := Algebra.exists_ne_zero_isFinitePresentationFreeAway
    (R := A) (S := B) (M := M)
  have hbc := mul_ne_zero hb0 hc0
  have hQ := flat_baseChange_of_isFinitePresentationFreeAway (b * c) (hb.of_dvd ⟨c, rfl⟩)
  have hM := flat_baseChange_of_isFinitePresentationFreeAway (b * c)
    (hc.of_dvd ⟨b, mul_comm b c⟩)
  exact ⟨b * c, hbc, fun K _ _ hK ↦ injective_lTensor_of_isUnit φ hQ
    (subsingleton_tensorProduct_ker (φ.restrictScalars A) hgen hbc hM) hK⟩

/-- Let `0` be the only element of `Frac A ⊗[A] B` annihilated by all `1 ⊗ g j`.  Then there is `f ≠
0` in `A` such that the same holds in `K ⊗[A] B` for each `A`-algebra `K` in which `f` is a unit. -/
theorem exists_ne_zero_forall_eq_zero_of_forall_mul_eq_zero {m : ℕ} (g : Fin m → B)
    (hgen : ∀ z : FractionRing A ⊗[A] B,
      (∀ j, ((1 : FractionRing A) ⊗ₜ g j) * z = 0) → z = 0) :
    ∃ f : A, f ≠ 0 ∧ ∀ (K : Type u) [CommRing K] [Algebra A K], IsUnit (algebraMap A K f) →
      ∀ z : K ⊗[A] B, (∀ j, ((1 : K) ⊗ₜ g j) * z = 0) → z = 0 := by
  have h : Function.Injective (LinearMap.lTensor (FractionRing A)
      ((Module.smulTuple (N := B) g).restrictScalars A)) :=
    (Module.injective_lTensor_smulTuple_iff (A := A) (N := B) (K := FractionRing A) g).mpr
      ((forall_mul_eq_zero_iff g).mp hgen)
  obtain ⟨f, hf0, hf⟩ := exists_ne_zero_forall_injective_lTensor (A := A) (B := B) (M := B)
    (N := Fin m → B) (Module.smulTuple (N := B) g) h
  exact ⟨f, hf0, fun K _ _ hunit ↦ (forall_mul_eq_zero_iff g).mpr
    ((Module.injective_lTensor_smulTuple_iff (A := A) (N := B) (K := K) g).mp (hf K hunit))⟩

end SpreadOut

/-- Let `T` be of finite type over a domain `D`.  Let `0` be the only element of `Frac D ⊗[D] T`
annihilated by all `1 ⊗ g j`, and let the opens `D(g j)` of `Spec T` have geometrically reduced
fibres.  Then a nonempty basic open of `Spec D` is contained in the locus of the geometrically
reduced fibres of `T`. -/
theorem exists_basicOpen_subset_geometricallyReducedFibreLocus_of_forall_isReduced_away
    {D T : Type u} [CommRing D] [IsDomain D] [CommRing T] [Algebra D T]
    [Algebra.FiniteType D T] {m : ℕ} (g : Fin m → T)
    (hgen : ∀ z : FractionRing D ⊗[D] T,
      (∀ j, ((1 : FractionRing D) ⊗ₜ g j) * z = 0) → z = 0)
    (hgood : ∀ (K : Type u) [Field K] [Algebra D K] (j : Fin m),
      IsReduced (Localization.Away (((1 : K) ⊗ₜ g j : K ⊗[D] T)))) :
    ∃ f : D, f ≠ 0 ∧ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum D)) ⊆
      geometricallyReducedFibreLocus D T := by
  obtain ⟨f, hf0, hf⟩ := exists_ne_zero_forall_eq_zero_of_forall_mul_eq_zero g hgen
  refine ⟨f, hf0, fun p hp K _ _ hker ↦ ?_⟩
  have hfK : IsUnit (algebraMap D K f) := isUnit_iff_ne_zero.mpr fun h0 ↦
    (PrimeSpectrum.mem_basicOpen f p).mp hp (hker ▸ RingHom.mem_ker.mpr h0)
  have hred : IsReduced (K ⊗[D] T) :=
    isReduced_of_forall_isReduced_away (fun j ↦ (1 : K) ⊗ₜ g j) (hf K hfK) (hgood K)
  exact (isReduced_congr (Algebra.TensorProduct.comm D K T).toRingEquiv).mp hred

end Algebra
