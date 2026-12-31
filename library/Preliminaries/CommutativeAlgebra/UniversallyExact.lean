/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/UniversallyExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit

/-!
# Characterizations of universally exact sequences

Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence of modules.

## Main results

* `Function.Exact.universallyExact_tfae`: six equivalent conditions for it to be universally exact.
* `Function.Exact.split_iff_forall_rTensor_injective`: for `M₃` finitely presented, it is
  universally exact if and only if it splits.

## References

* [Stacks Project, Tag 058K](https://stacks.math.columbia.edu/tag/058K)
* [Stacks Project, Tag 058L](https://stacks.math.columbia.edu/tag/058L)
-/

@[expose] public section

universe u v w

namespace DCAG.RingTheory.UniversalExactTFAE

open LinearMap TensorProduct CategoryTheory CategoryTheory.Limits

variable {R : Type u} [CommRing R]

/-! ### Matrices acting on vectors of module elements -/

/-- Multiplication of a vector of elements of an `R`-module `N` by a matrix `a` over `R`:
the map `Nᵏ → Nⁱ` sending `z` to `fun i ↦ ∑ j, a i j • z j`. For `N = R` this is
`Matrix.mulVecLin`. -/
private def mulVecModule {ι κ : Type*} [Fintype κ] (a : ι → κ → R) (N : Type w)
    [AddCommGroup N] [Module R N] : (κ → N) →ₗ[R] (ι → N) :=
  LinearMap.pi fun i ↦ ∑ j, a i j • LinearMap.proj j

private lemma mulVecModule_apply {ι κ : Type*} [Fintype κ] (a : ι → κ → R) (N : Type w)
    [AddCommGroup N] [Module R N] (z : κ → N) (i : ι) :
    mulVecModule a N z i = ∑ j, a i j • z j := by
  simp [mulVecModule]

attribute [local simp] mulVecModule_apply

/-- Multiplication by a matrix commutes with the isomorphism `N ⊗ Rᵏ ≃ Nᵏ`. -/
private lemma piScalarRight_comp_lTensor {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : ι → κ → R) (N : Type w) [AddCommGroup N] [Module R N] :
    (TensorProduct.piScalarRight R R N ι).toLinearMap ∘ₗ lTensor N (mulVecModule a R)
      = mulVecModule a N ∘ₗ (TensorProduct.piScalarRight R R N κ).toLinearMap := by
  refine TensorProduct.ext' fun x v ↦ funext fun i ↦ ?_
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Finset.sum_smul, mul_smul]

/-- The isomorphism `N ⊗ Rⁱ ≃ Nⁱ` is natural in `N`. -/
private lemma piScalarRight_comp_rTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (TensorProduct.piScalarRight R R N ι).toLinearMap ∘ₗ f.rTensor (ι → R)
      = (LinearMap.pi fun i ↦ f ∘ₗ LinearMap.proj i) ∘ₗ
        (TensorProduct.piScalarRight R R M ι).toLinearMap := by
  refine TensorProduct.ext' fun x v ↦ funext fun i ↦ ?_
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]

/-- The image of multiplication by `a` on `Nⁱ` is cut out by the vanishing of the corresponding
class in `N ⊗ Q`, where `Q` is the cokernel of multiplication by `a` on `Rᵏ`. -/
private lemma mem_range_mulVecModule_iff {n m : ℕ} (a : Fin n → Fin m → R) (N : Type w)
    [AddCommGroup N] [Module R N] (x : Fin n → N) :
    x ∈ LinearMap.range (mulVecModule a N) ↔
      lTensor N (LinearMap.range (mulVecModule a R)).mkQ
        ((TensorProduct.piScalarRight R R N (Fin n)).symm x) = 0 := by
  have hsq := piScalarRight_comp_lTensor a N
  have hex : Function.Exact (lTensor N (mulVecModule a R))
      (lTensor N (LinearMap.range (mulVecModule a R)).mkQ) :=
    lTensor_exact N (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  rw [hex ((TensorProduct.piScalarRight R R N (Fin n)).symm x)]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(TensorProduct.piScalarRight R R N (Fin m)).symm z, ?_⟩
    apply (TensorProduct.piScalarRight R R N (Fin n)).injective
    simpa using LinearMap.congr_fun hsq ((TensorProduct.piScalarRight R R N (Fin m)).symm z)
  · rintro ⟨w, hw⟩
    refine ⟨(TensorProduct.piScalarRight R R N (Fin m)) w, ?_⟩
    have := LinearMap.congr_fun hsq w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [← this, hw]
    simp

/-- Injectivity of `f ⊗ id_Q` only depends on the isomorphism class of `Q`. -/
private lemma rTensor_injective_congr {M N Q Q' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
    (f : M →ₗ[R] N) (e : Q ≃ₗ[R] Q') (hf : Function.Injective (f.rTensor Q)) :
    Function.Injective (f.rTensor Q') := by
  set eM := TensorProduct.congr (LinearEquiv.refl R M) e with hEM
  set eN := TensorProduct.congr (LinearEquiv.refl R N) e with hEN
  have key : ∀ t, f.rTensor Q' (eM t) = eN (f.rTensor Q t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul x q => simp [hEM, hEN]
    | add x y hx hy => simp [hx, hy]
  intro s₁ s₂ hs
  obtain ⟨t₁, rfl⟩ := eM.surjective s₁
  obtain ⟨t₂, rfl⟩ := eM.surjective s₂
  rw [key, key] at hs
  exact congrArg eM (hf (eN.injective hs))

/-! ### Presentations by finite free modules -/

/-- Every element of a finitely supported family over a finite type is the sum of its
coordinates against the standard basis. -/
private lemma finsupp_eq_sum_smul_single {k : ℕ} (w : Fin k →₀ R) :
    w = ∑ j, w j • Finsupp.single j (1 : R) := by
  conv_lhs => rw [← Finsupp.univ_sum_single w]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Two maps out of a finite free module agree if they agree on the standard basis. -/
private lemma linearMap_ext_single {k : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    {F G : (Fin k →₀ R) →ₗ[R] N}
    (hFG : ∀ i, F (Finsupp.single i (1 : R)) = G (Finsupp.single i (1 : R))) : F = G := by
  refine LinearMap.ext fun w ↦ ?_
  conv_lhs => rw [finsupp_eq_sum_smul_single w]
  conv_rhs => rw [finsupp_eq_sum_smul_single w]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, hFG i]

/-- The value of `Finsupp.linearCombination` on a finite index type, as a sum over the whole
index type. -/
theorem linearCombination_apply_fin {R : Type*} [CommSemiring R] {k : ℕ} {N : Type*}
    [AddCommMonoid N] [Module R N] (z : Fin k → N) (w : Fin k →₀ R) :
    Finsupp.linearCombination R z w = ∑ j, w j • z j := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  intro j
  simp

/-- A finitely presented module is the cokernel of a map of finite free modules `Rⁿ → Rᵐ`, written
with `Fin n →₀ R`. -/
private lemma exists_fin_presentation (R : Type u) [CommRing R] (P : Type w) [AddCommGroup P]
    [Module R P] [Module.FinitePresentation R P] :
    ∃ (n m : ℕ) (α : (Fin n →₀ R) →ₗ[R] (Fin m →₀ R)) (g : (Fin m →₀ R) →ₗ[R] P),
      Function.Surjective g ∧ Function.Exact α g := by
  classical
  obtain ⟨mm, K, e, hK⟩ := Module.FinitePresentation.exists_fin (R := R) (M := P)
  set fe := Finsupp.linearEquivFunOnFinite R R (Fin mm) with hfe
  set g : (Fin mm →₀ R) →ₗ[R] P := e.symm.toLinearMap ∘ₗ K.mkQ ∘ₗ fe.toLinearMap with hg
  have hgsurj : Function.Surjective g :=
    e.symm.surjective.comp ((Submodule.mkQ_surjective K).comp fe.surjective)
  have hker : LinearMap.ker g = K.comap fe.toLinearMap := by
    ext w
    simp [hg, Submodule.mem_comap, Submodule.Quotient.mk_eq_zero]
  have hkerFG : (LinearMap.ker g).FG := by
    rw [hker, Submodule.comap_equiv_eq_map_symm]
    exact hK.map _
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hkerFG
  refine ⟨k, mm, Finsupp.linearCombination R s, g, hgsurj, ?_⟩
  rw [LinearMap.exact_iff, Finsupp.range_linearCombination, hs]

/-! ### From solvability of linear systems to universal injectivity -/

/-- Tensoring with a map on the left and tensoring with a map on the right commute. -/
private lemma lTensor_rTensor_comm {M N P Q : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (t : M ⊗[R] P) :
    lTensor N g (f.rTensor P t) = f.rTensor Q (lTensor M g t) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

/-- Enlarging a submodule enlarges the image of the map it induces on tensor products. -/
private lemma range_lTensor_subtype_mono (N : Type w) [AddCommGroup N] [Module R N]
    {Q : Type*} [AddCommGroup Q] [Module R Q] {K₁ K₂ : Submodule R Q} (hK : K₁ ≤ K₂) :
    LinearMap.range (lTensor N K₁.subtype) ≤ LinearMap.range (lTensor N K₂.subtype) := by
  rw [← Submodule.subtype_comp_inclusion _ _ hK, LinearMap.lTensor_comp]
  exact LinearMap.range_comp_le_range _ _

/-- An element of `N ⊗ Q` in the image of `N ⊗ K` already comes from `N ⊗ K'` for some finitely
generated submodule `K' ≤ K`, because a tensor is a finite sum of pure tensors. -/
private lemma exists_fg_le_of_mem_range_lTensor (N : Type w) [AddCommGroup N] [Module R N]
    {Q : Type*} [AddCommGroup Q] [Module R Q] (K : Submodule R Q) {ω : N ⊗[R] Q}
    (hω : ω ∈ LinearMap.range (lTensor N K.subtype)) :
    ∃ K' : Submodule R Q, K' ≤ K ∧ K'.FG ∧ ω ∈ LinearMap.range (lTensor N K'.subtype) := by
  obtain ⟨ω, rfl⟩ := hω
  induction ω using TensorProduct.inductionOn with
  | tmul u k =>
      refine ⟨Submodule.span R {(k : Q)}, ?_, Submodule.fg_span_singleton _,
        ⟨u ⊗ₜ ⟨(k : Q), Submodule.mem_span_singleton_self _⟩, by simp⟩⟩
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact k.2
  | add ω₁ ω₂ h₁ h₂ =>
      obtain ⟨K₁, hK₁, hfg₁, hmem₁⟩ := h₁
      obtain ⟨K₂, hK₂, hfg₂, hmem₂⟩ := h₂
      refine ⟨K₁ ⊔ K₂, sup_le hK₁ hK₂, hfg₁.sup hfg₂, ?_⟩
      rw [map_add]
      exact add_mem (range_lTensor_subtype_mono N le_sup_left hmem₁)
        (range_lTensor_subtype_mono N le_sup_right hmem₂)

/-- Naturality of the commutativity isomorphism of the tensor product. -/
private lemma comm_lTensor {N P Q : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P]
    [Module R P] [AddCommGroup Q] [Module R Q] (g : P →ₗ[R] Q) (t : N ⊗[R] P) :
    TensorProduct.comm R N Q (lTensor N g t) = g.rTensor N (TensorProduct.comm R N P t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u p => simp
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

/-- The form of `Submodule.FG.exists_rTensor_fg_inclusion_eq` with the submodule in the right
factor: two elements of `N ⊗ Q₀` with the same image in `N ⊗ Q` already agree in `N ⊗ Q₁` for
some finitely generated `Q₁ ≥ Q₀`. -/
private lemma exists_fg_lTensor_inclusion_eq {N Q : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] {Q₀ : Submodule R Q} (h₀ : Q₀.FG) {x y : N ⊗[R] Q₀}
    (hxy : lTensor N Q₀.subtype x = lTensor N Q₀.subtype y) :
    ∃ Q₁ : Submodule R Q, Q₁.FG ∧ ∃ h : Q₀ ≤ Q₁,
      lTensor N (Submodule.inclusion h) x = lTensor N (Submodule.inclusion h) y := by
  obtain ⟨Q₁, hfg, hle, heq⟩ := h₀.exists_rTensor_fg_inclusion_eq (M := N)
    (x := TensorProduct.comm R N Q₀ x) (y := TensorProduct.comm R N Q₀ y)
    (by rw [← comm_lTensor, ← comm_lTensor, hxy])
  refine ⟨Q₁, hfg, hle, (TensorProduct.comm R N Q₁).injective ?_⟩
  rw [comm_lTensor, comm_lTensor, heq]

/-- `f ⊗ id` read in the coordinates of the isomorphism `N ⊗ Rᶥ ≃ Nᶥ`. -/
private lemma rTensor_piScalarRight_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (x : ι → M) :
    f.rTensor (ι → R) ((TensorProduct.piScalarRight R R M ι).symm x)
      = (TensorProduct.piScalarRight R R N ι).symm fun i ↦ f (x i) := by
  rw [LinearEquiv.eq_symm_apply]
  simpa [funext_iff] using LinearMap.congr_fun (piScalarRight_comp_rTensor (ι := ι) f)
    ((TensorProduct.piScalarRight R R M ι).symm x)

/-- The image of multiplication by the matrix whose columns are a finite family of vectors is the
span of that family. -/
private lemma range_mulVecModule_eq_span {n m : ℕ} (s : Fin m → (Fin n → R)) :
    LinearMap.range (mulVecModule (fun i j ↦ s j i) R) = Submodule.span R (Set.range s) := by
  have h : mulVecModule (fun i j ↦ s j i) R = Fintype.linearCombination R s := by
    refine LinearMap.ext fun z ↦ funext fun i ↦ ?_
    rw [Fintype.linearCombination_apply, mulVecModule_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [h, Fintype.range_linearCombination]

/-- Item (3) makes `f₁ ⊗ Q` injective when `Q` is the quotient of a finite free module by a
finitely generated submodule. -/
private lemma injective_rTensor_quotient_of_fg {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {f₁ : M₁ →ₗ[R] M₂}
    (H3 : ∀ (n m : ℕ) (x : Fin n → M₁) (y : Fin m → M₂) (a : Fin n → Fin m → R),
      (∀ i, f₁ (x i) = ∑ j, a i j • y j) → ∃ z : Fin m → M₁, ∀ i, x i = ∑ j, a i j • z j)
    {n : ℕ} {K : Submodule R (Fin n → R)} (hK : K.FG) :
    Function.Injective (f₁.rTensor ((Fin n → R) ⧸ K)) := by
  classical
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  have hKa : LinearMap.range (mulVecModule (fun (i : Fin n) (j : Fin k) ↦ s j i) R) = K := by
    rw [range_mulVecModule_eq_span, hs]
  rw [← hKa]
  set a : Fin n → Fin k → R := fun i j ↦ s j i with ha
  set K' := LinearMap.range (mulVecModule a R) with hK'
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro ζ hζ
  obtain ⟨η, rfl⟩ := LinearMap.lTensor_surjective M₁ (Submodule.mkQ_surjective K') ζ
  set x := (TensorProduct.piScalarRight R R M₁ (Fin n)) η with hxdef
  have hη : η = (TensorProduct.piScalarRight R R M₁ (Fin n)).symm x := by
    rw [hxdef, LinearEquiv.symm_apply_apply]
  have hy : (fun i ↦ f₁ (x i)) ∈ LinearMap.range (mulVecModule a M₂) := by
    rw [mem_range_mulVecModule_iff, ← rTensor_piScalarRight_symm, ← hη, lTensor_rTensor_comm]
    exact hζ
  obtain ⟨y, hy⟩ := hy
  obtain ⟨z, hz⟩ := H3 n k x y a fun i ↦ by
    have hi := congrFun hy i
    rw [mulVecModule_apply] at hi
    exact hi.symm
  have hx : x ∈ LinearMap.range (mulVecModule a M₁) :=
    ⟨z, funext fun i ↦ by rw [mulVecModule_apply, ← hz i]⟩
  rw [mem_range_mulVecModule_iff, ← hη] at hx
  exact hx

/-- Item (3) makes `f₁ ⊗ Q` injective for every finitely generated `Q`: a single element of
`M₂ ⊗ Rⁿ` involves only finitely many of the relations of `Q`, so `Q` may be replaced by a
finitely presented module. -/
private lemma injective_rTensor_of_finite {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {f₁ : M₁ →ₗ[R] M₂}
    (H3 : ∀ (n m : ℕ) (x : Fin n → M₁) (y : Fin m → M₂) (a : Fin n → Fin m → R),
      (∀ i, f₁ (x i) = ∑ j, a i j • y j) → ∃ z : Fin m → M₁, ∀ i, x i = ∑ j, a i j • z j)
    (Q : Type*) [AddCommGroup Q] [Module R Q] [Module.Finite R Q] :
    Function.Injective (f₁.rTensor Q) := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := Q)
  set p : (Fin n → R) →ₗ[R] Q := Fintype.linearCombination R s with hp
  have hpsurj : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, hp, Fintype.range_linearCombination, hs]
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro ζ hζ
  obtain ⟨η, rfl⟩ := LinearMap.lTensor_surjective M₁ hpsurj ζ
  have hex : Function.Exact (lTensor M₂ (LinearMap.ker p).subtype) (lTensor M₂ p) :=
    lTensor_exact M₂ (LinearMap.exact_subtype_ker_map p) hpsurj
  have hmem : f₁.rTensor (Fin n → R) η ∈
      LinearMap.range (lTensor M₂ (LinearMap.ker p).subtype) := by
    rw [LinearMap.mem_range]
    exact (hex _).mp (by rwa [lTensor_rTensor_comm])
  obtain ⟨K', hK'le, hK'fg, ω, hω⟩ :=
    exists_fg_le_of_mem_range_lTensor M₂ (LinearMap.ker p) hmem
  have hζ' : f₁.rTensor ((Fin n → R) ⧸ K') (lTensor M₁ K'.mkQ η) = 0 := by
    rw [← lTensor_rTensor_comm, ← hω, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show K'.mkQ ∘ₗ K'.subtype = 0 from
        LinearMap.ext fun w ↦ (Submodule.Quotient.mk_eq_zero _).mpr w.2]
    simp
  have hzero : lTensor M₁ K'.mkQ η = 0 :=
    injective_rTensor_quotient_of_fg H3 hK'fg (by rw [hζ', map_zero])
  rw [← Submodule.liftQ_mkQ K' p hK'le, LinearMap.lTensor_comp, LinearMap.comp_apply, hzero,
    map_zero]

/-- If every finite linear system over `M₁` that is solvable in `M₂` is solvable in `M₁`, then
`f₁ ⊗ Q` is injective for every module `Q`. -/
private theorem injective_rTensor_of_solvable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {f₁ : M₁ →ₗ[R] M₂}
    (H3 : ∀ (n m : ℕ) (x : Fin n → M₁) (y : Fin m → M₂) (a : Fin n → Fin m → R),
      (∀ i, f₁ (x i) = ∑ j, a i j • y j) → ∃ z : Fin m → M₁, ∀ i, x i = ∑ j, a i j • z j)
    (Q : Type*) [AddCommGroup Q] [Module R Q] : Function.Injective (f₁.rTensor Q) := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro ζ hζ
  have htop : Function.Surjective ((⊤ : Submodule R Q).subtype) := fun q ↦ ⟨⟨q, trivial⟩, rfl⟩
  obtain ⟨Q₀, -, hQ₀fg, ζ₀, hζ₀⟩ := exists_fg_le_of_mem_range_lTensor M₁ (⊤ : Submodule R Q)
    (LinearMap.mem_range.mpr (LinearMap.lTensor_surjective M₁ htop ζ))
  obtain ⟨Q₁, hQ₁fg, hle, heq⟩ := exists_fg_lTensor_inclusion_eq (N := M₂) hQ₀fg
    (x := f₁.rTensor Q₀ ζ₀) (y := 0) (by rw [map_zero, lTensor_rTensor_comm, hζ₀]; exact hζ)
  have : Module.Finite R Q₁ := Module.Finite.iff_fg.mpr hQ₁fg
  have hζ₁ : lTensor M₁ (Submodule.inclusion hle) ζ₀ = 0 := by
    refine injective_rTensor_of_finite H3 Q₁ ?_
    rw [← lTensor_rTensor_comm, heq, map_zero, map_zero]
  rw [← hζ₀, ← Submodule.subtype_comp_inclusion _ _ hle, LinearMap.lTensor_comp,
    LinearMap.comp_apply, hζ₁, map_zero]

/-! ### Colimits of directed systems of modules -/

/-- A finite set of indices in a directed preorder has an upper bound above any given index. -/
private lemma exists_upperBound {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)]
    (s : Finset J) (j₀ : J) : ∃ k, j₀ ≤ k ∧ ∀ j ∈ s, j ≤ k := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨j₀, le_rfl, by simp⟩
  | insert a s _ ih =>
      obtain ⟨k, hk, hs⟩ := ih
      obtain ⟨k', hk1, hk2⟩ := exists_ge_ge (α := J) a k
      exact ⟨k', hk.trans hk2, fun j hj ↦
        (Finset.mem_insert.mp hj).elim (fun hja ↦ hja ▸ hk1) fun hj ↦ (hs j hj).trans hk2⟩

section DirectedColimit

variable {A : Type u} [CommRing A] {J : Type v} [Preorder J] {D : J ⥤ ModuleCat.{v} A}

/-- The legs of a cocone are compatible with the maps of the system. -/
private lemma cocone_ι_map_apply (c : Cocone D) {i j : J} (hij : i ≤ j) (u : D.obj i) :
    (c.ι.app j).hom ((D.map (homOfLE hij)).hom u) = (c.ι.app i).hom u := by
  rw [← ModuleCat.comp_apply, c.w]

/-- Two consecutive maps of the system compose to the map of the composite. -/
private lemma map_homOfLE_map_homOfLE (D : J ⥤ ModuleCat.{v} A) {i j k : J} (hij : i ≤ j)
    (hjk : j ≤ k) (u : D.obj i) :
    (D.map (homOfLE hjk)).hom ((D.map (homOfLE hij)).hom u)
      = (D.map (homOfLE (hij.trans hjk))).hom u := by
  rw [← ModuleCat.comp_apply, ← D.map_comp, homOfLE_comp]

/-- The values of a functor on a preordered type form a directed system of modules. -/
private lemma directedSystem_functor (D : J ⥤ ModuleCat.{v} A) :
    DirectedSystem (fun j ↦ (D.obj j : Type v))
      (fun _ _ h ↦ ((D.map (homOfLE h)).hom : _ → _)) where
  map_self u := by simp
  map_map {i j k} hij hjk u := map_homOfLE_map_homOfLE D hij hjk u

attribute [local instance] directedSystem_functor

variable [IsDirected J (· ≤ ·)] [Nonempty J]

omit [IsDirected J (· ≤ ·)] [Nonempty J] in
/-- A colimit cocone on a directed system of modules is the direct limit of the system: some
isomorphism from `Module.DirectLimit` onto its point carries the canonical maps to the legs. -/
private lemma exists_linearEquiv_directLimit [DecidableEq J] {c : Cocone D} (hc : IsColimit c) :
    ∃ e : Module.DirectLimit (fun j ↦ (D.obj j : Type v))
        (fun _ _ h ↦ (D.map (homOfLE h)).hom) ≃ₗ[A] c.pt,
      ∀ (j : J) (u : D.obj j),
        e (Module.DirectLimit.of A J _ (fun _ _ h ↦ (D.map (homOfLE h)).hom) j u)
          = (c.ι.app j).hom u := by
  refine ⟨((ModuleCat.directLimitIsColimit (R := A) (fun j ↦ (D.obj j : Type v))
    (fun _ _ h ↦ (D.map (homOfLE h)).hom)).coconePointUniqueUpToIso hc).toLinearEquiv,
    fun j u ↦ ?_⟩
  exact congrFun (congrArg (fun g ↦ (ModuleCat.Hom.hom g : _ → _))
    (IsColimit.comp_coconePointUniqueUpToIso_hom
      (ModuleCat.directLimitIsColimit (R := A) (fun j ↦ (D.obj j : Type v))
        (fun _ _ h ↦ (D.map (homOfLE h)).hom)) hc j)) u

/-- The legs of a colimit cocone on a directed system of modules are jointly surjective. -/
private lemma exists_leg_apply_eq {c : Cocone D} (hc : IsColimit c) (w : c.pt) :
    ∃ (j : J) (u : D.obj j), (c.ι.app j).hom u = w := by
  classical
  obtain ⟨e, he⟩ := exists_linearEquiv_directLimit hc
  obtain ⟨j, u, hu⟩ := Module.DirectLimit.exists_of (e.symm w)
  exact ⟨j, u, by rw [← he, hu, e.apply_symm_apply]⟩

omit [Nonempty J] in
/-- The legs of a colimit cocone on a directed system of modules detect vanishing one stage
later. -/
private lemma exists_map_eq_zero {c : Cocone D} (hc : IsColimit c) {j : J} {u : D.obj j}
    (hu : (c.ι.app j).hom u = 0) :
    ∃ (k : J) (hjk : j ≤ k), (D.map (homOfLE hjk)).hom u = 0 := by
  classical
  obtain ⟨e, he⟩ := exists_linearEquiv_directLimit hc
  exact Module.DirectLimit.of.zero_exact (e.injective (by rw [he, hu, map_zero]))

/-- A finite family of elements of the point of a colimit cocone comes from a single stage. -/
private lemma exists_leg_apply_eq_pi {ι : Type*} [Finite ι] {c : Cocone D} (hc : IsColimit c)
    (y : ι → c.pt) : ∃ (j : J) (u : ι → D.obj j), ∀ l, (c.ι.app j).hom (u l) = y l := by
  classical
  choose js us hus using fun l ↦ exists_leg_apply_eq hc (y l)
  obtain ⟨j, -, hj⟩ := exists_upperBound (Set.finite_range js).toFinset (Classical.arbitrary J)
  have hle : ∀ l, js l ≤ j := fun l ↦
    hj _ ((Set.finite_range js).mem_toFinset.mpr ⟨l, rfl⟩)
  exact ⟨j, fun l ↦ (D.map (homOfLE (hle l))).hom (us l),
    fun l ↦ by rw [cocone_ι_map_apply, hus l]⟩

omit [Nonempty J] in
/-- A finite family of elements of one stage that vanish in the colimit already vanish together
at a later stage. -/
private lemma exists_map_eq_zero_pi {ι : Type*} [Finite ι] {c : Cocone D} (hc : IsColimit c)
    {j : J} (u : ι → D.obj j) (hu : ∀ l, (c.ι.app j).hom (u l) = 0) :
    ∃ (k : J) (hjk : j ≤ k), ∀ l, (D.map (homOfLE hjk)).hom (u l) = 0 := by
  classical
  choose ks hks hks0 using fun l ↦ exists_map_eq_zero hc (hu l)
  obtain ⟨k, hk, hkall⟩ := exists_upperBound (Set.finite_range ks).toFinset j
  refine ⟨k, hk, fun l ↦ ?_⟩
  have hlk : ks l ≤ k := hkall _ ((Set.finite_range ks).mem_toFinset.mpr ⟨l, rfl⟩)
  rw [← map_homOfLE_map_homOfLE D (hks l) hlk, hks0 l, map_zero]

omit [Nonempty J] in
/-- A linear relation over a finite family that holds between the images of elements of a stage
in the colimit already holds, between their images, at some later stage. -/
private lemma exists_map_eq_sum_smul {n m : ℕ} {c : Cocone D} (hc : IsColimit c) {j : J}
    (x : Fin n → D.obj j) (y : Fin m → D.obj j) (a : Fin n → Fin m → A)
    (hxy : ∀ i, (c.ι.app j).hom (x i) = ∑ l, a i l • (c.ι.app j).hom (y l)) :
    ∃ (k : J) (hjk : j ≤ k), ∀ i,
      (D.map (homOfLE hjk)).hom (x i) = ∑ l, a i l • (D.map (homOfLE hjk)).hom (y l) := by
  obtain ⟨k, hjk, hk⟩ := exists_map_eq_zero_pi hc (fun i ↦ x i - ∑ l, a i l • y l) fun i ↦ by
    rw [map_sub, map_sum, sub_eq_zero, hxy i]
    simp
  refine ⟨k, hjk, fun i ↦ ?_⟩
  have hki := hk i
  rw [map_sub, map_sum, sub_eq_zero] at hki
  simpa using hki

/-- A cocone on a directed system of modules whose legs are jointly surjective and which detects
vanishing one stage later is a colimit cocone: the converse of `exists_leg_apply_eq` and
`exists_map_eq_zero`. -/
private noncomputable def isColimitOfJointlySurjective (c : Cocone D)
    (hsurj : ∀ w : c.pt, ∃ (j : J) (u : D.obj j), (c.ι.app j).hom u = w)
    (hzero : ∀ (j : J) (u : D.obj j), (c.ι.app j).hom u = 0 →
      ∃ (k : J) (hjk : j ≤ k), (D.map (homOfLE hjk)).hom u = 0) :
    IsColimit c := by
  classical
  set hL := ModuleCat.directLimitIsColimit (R := A) (fun j ↦ (D.obj j : Type v))
    (fun _ _ h ↦ (D.map (homOfLE h)).hom) with hLdef
  have hfac : ∀ (j : J) (u : D.obj j),
      (hL.desc c).hom (Module.DirectLimit.of A J _ (fun _ _ h ↦ (D.map (homOfLE h)).hom) j u)
        = (c.ι.app j).hom u := fun j u ↦
    congrFun (congrArg (fun g ↦ (ModuleCat.Hom.hom g : _ → _)) (hL.fac c j)) u
  have : IsIso (hL.desc c) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, fun w ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
      obtain ⟨j, u, rfl⟩ := Module.DirectLimit.exists_of z
      rw [hfac] at hz
      obtain ⟨k, hjk, hk⟩ := hzero j u hz
      have hof : (Module.DirectLimit.of A J (fun j ↦ (D.obj j : Type v))
            (fun _ _ h ↦ (D.map (homOfLE h)).hom) k) ((D.map (homOfLE hjk)).hom u)
          = Module.DirectLimit.of A J _ (fun _ _ h ↦ (D.map (homOfLE h)).hom) j u :=
        Module.DirectLimit.of_f
      rw [← hof, hk]
      exact map_zero _
    · obtain ⟨j, u, rfl⟩ := hsurj w
      exact ⟨Module.DirectLimit.of A J _ _ j u, hfac j u⟩
  exact IsColimit.ofPointIso hL

end DirectedColimit

/-! ### A module as a directed colimit of finitely presented modules -/

section Stages

variable (A : Type u) [CommRing A] [Small.{v} A] (N : Type v) [AddCommGroup N] [Module A N]

/-- The free `A`-module on the elements of `N`, with coefficients transported into `Type v`. -/
private abbrev freeOn : Type v := N →₀ Shrink.{v} A

/-- The canonical surjection of the free module on `N` onto `N`. -/
private noncomputable def freeOnProj : freeOn A N →ₗ[A] N :=
  Finsupp.linearCombination A id ∘ₗ
    (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv A A)).toLinearMap

private lemma freeOnProj_single (m : N) (c : Shrink.{v} A) :
    freeOnProj A N (Finsupp.single m c) = Shrink.linearEquiv A A c • m := by
  simp [freeOnProj]

/-- The basis element of `freeOn A N` at an element `m : N`. -/
private noncomputable def freeOnGen (m : N) : freeOn A N :=
  Finsupp.single m ((Shrink.linearEquiv A A).symm 1)

private lemma freeOnProj_freeOnGen (m : N) : freeOnProj A N (freeOnGen A N m) = m := by
  rw [freeOnGen, freeOnProj_single]
  simp

/-- A stage of the system: a finite set of generators together with a finite set of relations. -/
private def Stage : Type v := Finset N × Finset (freeOn A N)

/-- The order on stages: inclusion of generators and of relations. -/
private abbrev stagePreorder : Preorder (Stage A N) :=
  inferInstanceAs (Preorder (Finset N × Finset (freeOn A N)))

attribute [local instance] stagePreorder

/-- The free module on the generators of a stage. -/
private noncomputable abbrev stageFree (p : Stage A N) : Submodule A (freeOn A N) :=
  Finsupp.supported (Shrink.{v} A) A (↑p.1 : Set N)

/-- The submodule of relations imposed at a stage. -/
private noncomputable abbrev stageRel (p : Stage A N) : Submodule A (stageFree A N p) :=
  Submodule.span A
    {w : stageFree A N p | (↑w : freeOn A N) ∈ p.2 ∧ freeOnProj A N (↑w : freeOn A N) = 0}

/-- The finitely presented module at a stage. -/
private abbrev stageModule (p : Stage A N) : Type v := stageFree A N p ⧸ stageRel A N p

omit [AddCommGroup N] [Module A N] in
private lemma stageFree_finitePresentation (p : Stage A N) :
    Module.FinitePresentation A (stageFree A N p) :=
  ((Finsupp.supportedEquivFinsupp (M := Shrink.{v} A) (R := A) (↑p.1 : Set N)).trans
    (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv A A))).finitePresentation_iff.mpr
      inferInstance

private lemma stageRel_fg (p : Stage A N) : (stageRel A N p).FG :=
  Submodule.fg_span (Set.Finite.subset
    (Set.Finite.preimage Subtype.val_injective.injOn p.2.finite_toSet)
    fun _ hw ↦ Finset.mem_coe.mpr hw.1)

private lemma stageModule_finitePresentation (p : Stage A N) :
    Module.FinitePresentation A (stageModule A N p) := by
  have := stageFree_finitePresentation A N p
  exact Module.finitePresentation_of_surjective (stageRel A N p).mkQ
    (Submodule.mkQ_surjective _) (by rw [Submodule.ker_mkQ]; exact stageRel_fg A N p)

/-- The map to `N` from the module at a stage. -/
private noncomputable def stageLeg (p : Stage A N) : stageModule A N p →ₗ[A] N :=
  (stageRel A N p).liftQ (freeOnProj A N ∘ₗ (stageFree A N p).subtype)
    (by
      rw [Submodule.span_le]
      intro w hw
      simpa using hw.2)

omit [AddCommGroup N] [Module A N] in
private lemma stageFree_mono {p q : Stage A N} (hpq : p ≤ q) :
    stageFree A N p ≤ stageFree A N q :=
  Finsupp.supported_mono (Finset.coe_subset.mpr hpq.1)

private lemma stageRel_le {p q : Stage A N} (hpq : p ≤ q) :
    stageRel A N p ≤ (stageRel A N q).comap (Submodule.inclusion (stageFree_mono A N hpq)) := by
  rw [Submodule.span_le]
  intro w hw
  have h1 : Submodule.inclusion (stageFree_mono A N hpq) w ∈ stageRel A N q :=
    Submodule.subset_span ⟨hpq.2 hw.1, hw.2⟩
  exact h1

/-- The transition map of the system. -/
private noncomputable def stageTrans {p q : Stage A N} (hpq : p ≤ q) :
    stageModule A N p →ₗ[A] stageModule A N q :=
  Submodule.mapQ _ _ (Submodule.inclusion (stageFree_mono A N hpq)) (stageRel_le A N hpq)

private lemma stageLeg_stageTrans {p q : Stage A N} (hpq : p ≤ q) (u : stageModule A N p) :
    stageLeg A N q (stageTrans A N hpq u) = stageLeg A N p u := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (stageRel A N p) u
  rfl

private lemma stageTrans_self (p : Stage A N) (u : stageModule A N p) :
    stageTrans A N (le_refl p) u = u := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (stageRel A N p) u
  rfl

private lemma stageTrans_stageTrans {p q r : Stage A N} (hpq : p ≤ q) (hqr : q ≤ r)
    (u : stageModule A N p) :
    stageTrans A N hqr (stageTrans A N hpq u) = stageTrans A N (hpq.trans hqr) u := by
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (stageRel A N p) u
  rfl

private lemma exists_stageLeg_eq (x : N) :
    ∃ (p : Stage A N) (u : stageModule A N p), stageLeg A N p u = x := by
  classical
  refine ⟨({x}, ∅), (stageRel A N ({x}, ∅)).mkQ ⟨freeOnGen A N x, ?_⟩, ?_⟩
  · exact Finsupp.single_mem_supported _ _ (by simp)
  · exact freeOnProj_freeOnGen A N x

private lemma exists_stageTrans_eq_zero {p : Stage A N} (u : stageModule A N p)
    (hu : stageLeg A N p u = 0) :
    ∃ (q : Stage A N) (hpq : p ≤ q), stageTrans A N hpq u = 0 := by
  classical
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (stageRel A N p) u
  have hw : freeOnProj A N (↑w : freeOn A N) = 0 := hu
  refine ⟨(p.1, insert (↑w : freeOn A N) p.2), ⟨le_refl _, Finset.subset_insert _ _⟩, ?_⟩
  refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨?_, ?_⟩)
  · exact Finset.mem_insert_self _ _
  · exact hw

omit [AddCommGroup N] [Module A N] in
private lemma nonempty_stage : Nonempty (Stage A N) :=
  ⟨((∅, ∅) : Finset N × Finset (freeOn A N))⟩

omit [AddCommGroup N] [Module A N] in
private lemma isDirected_stage : IsDirected (Stage A N) (· ≤ ·) := by
  classical
  exact ⟨fun p q ↦ ⟨(p.1 ∪ q.1, p.2 ∪ q.2),
    ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
    ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩⟩

end Stages

attribute [local instance] stagePreorder

/-! ### The system of fibre products -/

section System

variable {A : Type u} [CommRing A] [Small.{v} A] {M₁ M₂ M₃ : Type v} [AddCommGroup M₁]
  [Module A M₁] [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
  (f₁ : M₁ →ₗ[A] M₂) (f₂ : M₂ →ₗ[A] M₃)

/-- The fibre product of `M₂` and the module at a stage over `M₃`. -/
private noncomputable abbrev fibreProduct (p : Stage A M₃) :
    Submodule A (M₂ × stageModule A M₃ p) :=
  LinearMap.ker (f₂ ∘ₗ LinearMap.fst A M₂ (stageModule A M₃ p)
    - stageLeg A M₃ p ∘ₗ LinearMap.snd A M₂ (stageModule A M₃ p))

private lemma mem_fibreProduct {p : Stage A M₃} {z : M₂ × stageModule A M₃ p} :
    z ∈ fibreProduct f₂ p ↔ f₂ z.1 = stageLeg A M₃ p z.2 := by
  simp [LinearMap.mem_ker, sub_eq_zero]

/-- The injection of the fibre product sequence at a stage. -/
private noncomputable def fibreProductF (h : Function.Exact f₁ f₂) (p : Stage A M₃) :
    M₁ →ₗ[A] fibreProduct f₂ p :=
  LinearMap.codRestrict _ (f₁.prod 0) fun x ↦ by
    simp [h.apply_apply_eq_zero]

/-- The surjection of the fibre product sequence at a stage. -/
private noncomputable def fibreProductG (p : Stage A M₃) :
    fibreProduct f₂ p →ₗ[A] stageModule A M₃ p :=
  LinearMap.snd A M₂ (stageModule A M₃ p) ∘ₗ (fibreProduct f₂ p).subtype

/-- The sequence at a stage: the pullback of the given sequence along the map to `M₃` from the
finitely presented module at that stage. -/
private noncomputable def stageComplex (h : Function.Exact f₁ f₂) (p : Stage A M₃) :
    ShortComplex (ModuleCat.{v} A) :=
  ModuleCat.shortComplexOfCompEqZero (fibreProductF f₁ f₂ h p) (fibreProductG f₂ p)
    (LinearMap.ext fun _ ↦ rfl)

/-- The transition map of the system of fibre products. -/
private noncomputable def fibreProductTrans {p q : Stage A M₃} (hpq : p ≤ q) :
    fibreProduct f₂ p →ₗ[A] fibreProduct f₂ q :=
  LinearMap.codRestrict _
    (((LinearMap.fst A M₂ (stageModule A M₃ p)).prod
        (stageTrans A M₃ hpq ∘ₗ LinearMap.snd A M₂ (stageModule A M₃ p))) ∘ₗ
      (fibreProduct f₂ p).subtype)
    fun z ↦ by
      rw [mem_fibreProduct]
      simpa [stageLeg_stageTrans] using (mem_fibreProduct f₂).mp z.2

/-- The directed system of fibre product sequences. -/
private noncomputable def stageFunctor (h : Function.Exact f₁ f₂) :
    Stage A M₃ ⥤ ShortComplex (ModuleCat.{v} A) where
  obj p := stageComplex f₁ f₂ h p
  map {p q} φ :=
    { τ₁ := 𝟙 _
      τ₂ := ModuleCat.ofHom (fibreProductTrans f₂ (leOfHom φ))
      τ₃ := ModuleCat.ofHom (stageTrans A M₃ (leOfHom φ))
      comm₁₂ := by
        ext x
        exact Subtype.ext (Prod.ext rfl (map_zero (stageTrans A M₃ (leOfHom φ))).symm)
      comm₂₃ := by
        ext z
        rfl }
  map_id p := by
    refine ShortComplex.Hom.ext rfl ?_ ?_
    · ext z
      exact Subtype.ext (Prod.ext rfl (stageTrans_self A M₃ p _))
    · ext u
      exact stageTrans_self A M₃ p u
  map_comp {p q r} φ ψ := by
    refine ShortComplex.Hom.ext rfl ?_ ?_
    · ext z
      exact Subtype.ext (Prod.ext rfl
        (stageTrans_stageTrans A M₃ (leOfHom φ) (leOfHom ψ) _).symm)
    · ext u
      exact (stageTrans_stageTrans A M₃ (leOfHom φ) (leOfHom ψ) u).symm

/-- The cocone on the system of fibre products whose point is the given sequence. -/
private noncomputable def stageCocone (h : Function.Exact f₁ f₂) :
    Cocone (stageFunctor f₁ f₂ h) where
  pt := ModuleCat.shortComplexOfCompEqZero f₁ f₂ h.linearMap_comp_eq_zero
  ι :=
    { app := fun p ↦
        { τ₁ := 𝟙 _
          τ₂ := ModuleCat.ofHom
            (LinearMap.fst A M₂ (stageModule A M₃ p) ∘ₗ (fibreProduct f₂ p).subtype)
          τ₃ := ModuleCat.ofHom (stageLeg A M₃ p)
          comm₁₂ := by
            ext x
            rfl
          comm₂₃ := by
            ext z
            exact (mem_fibreProduct f₂).mp z.2 }
      naturality := fun p q φ ↦ by
        refine ShortComplex.Hom.ext ?_ ?_ ?_
        · exact (Category.comp_id _).trans rfl
        · ext z
          rfl
        · ext u
          exact stageLeg_stageTrans A M₃ (leOfHom φ) u }

end System

/-! ### Filtered colimits -/

/-- If every map from a finitely presented module to `M₃` lifts to `M₂`, then the fibre product
sequences split. -/
private theorem nonempty_splitting_stageFunctor {R : Type u}
    [CommRing R] [Small.{v} R] {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃}
    (h : Function.Exact f₁ f₂) (h₁ : Function.Injective f₁)
    (H : ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P],
    Function.Surjective (LinearMap.compRight (M := P) R f₂)) (p : Stage R M₃) :
    Nonempty ((stageFunctor f₁ f₂ h).obj p).Splitting := by
  classical
  have := stageModule_finitePresentation R M₃ p
  obtain ⟨g, hg⟩ := H (stageModule R M₃ p) (stageLeg R M₃ p)
  have hgu : ∀ u, f₂ (g u) = stageLeg R M₃ p u := fun u ↦ LinearMap.congr_fun hg u
  refine ⟨ShortComplex.Splitting.ofExactOfSection _ ?_
    (ModuleCat.ofHom (LinearMap.codRestrict _ (g.prod LinearMap.id)
      (fun u ↦ (mem_fibreProduct f₂).mpr (hgu u)))) ?_ ?_⟩
  · rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨⟨w, u⟩, hwu⟩ hz
    have hu : u = 0 := hz
    obtain ⟨x, hx⟩ := (h w).mp (by rw [(mem_fibreProduct f₂).mp hwu, hu, map_zero])
    exact ⟨x, Subtype.ext (Prod.ext hx hu.symm)⟩
  · ext u
    rfl
  · rw [ModuleCat.mono_iff_injective]
    intro x x' hxx
    exact h₁ (congrArg Prod.fst (Subtype.ext_iff.mp hxx))

/-- (5) ⇒ (6) of Stacks 058K: if every map from a finitely presented module to `M₃` lifts to `M₂`,
then the sequence is the colimit of a directed system of split exact sequences with finitely
presented cokernels. -/
private theorem exists_directed_split_colimit_of_surjective_compRight
    {R : Type u} [CommRing R] [Small.{v} R] {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃] {f₁ : M₁ →ₗ[R] M₂}
    {f₂ : M₂ →ₗ[R] M₃} (h : Function.Exact f₁ f₂) (h₁ : Function.Injective f₁)
    (_h₂ : Function.Surjective f₂)
    (H : ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P],
      Function.Surjective (LinearMap.compRight (M := P) R f₂)) :
    ∃ (J : Type v) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
        (F : J ⥤ ShortComplex (ModuleCat.{v} R)) (c : Cocone F)
        (_ : IsColimit c)
        (_ : c.pt ≅ ModuleCat.shortComplexOfCompEqZero f₁ f₂ h.linearMap_comp_eq_zero),
      ∀ j, Nonempty (F.obj j).Splitting ∧ Module.FinitePresentation R (F.obj j).X₃ ∧
        IsIso ((c.ι.app j).τ₁) := by
  classical
  have hdir := isDirected_stage R M₃
  have hne := nonempty_stage R M₃
  refine ⟨Stage R M₃, inferInstance, hdir, hne, stageFunctor f₁ f₂ h, stageCocone f₁ f₂ h,
    ?_, Iso.refl _, fun p ↦ ⟨?_, stageModule_finitePresentation R M₃ p, ?_⟩⟩
  · refine ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_
    · exact isColimitOfJointlySurjective _ (fun w ↦ ⟨Classical.arbitrary _, w, rfl⟩)
        (fun p u hu ↦ ⟨p, le_refl p, hu⟩)
    · refine isColimitOfJointlySurjective _ (fun w ↦ ?_) ?_
      · obtain ⟨q, u, hu⟩ := exists_stageLeg_eq R M₃ (f₂ w)
        exact ⟨q, ⟨(w, u), (mem_fibreProduct f₂).mpr hu.symm⟩, rfl⟩
      · rintro p ⟨⟨w, u⟩, hwu⟩ hz
        have hw : w = 0 := hz
        obtain ⟨q, hpq, hq⟩ := exists_stageTrans_eq_zero R M₃ u
          (by rw [← (mem_fibreProduct f₂).mp hwu, hw, map_zero])
        exact ⟨q, hpq, Subtype.ext (Prod.ext hw hq)⟩
    · exact isColimitOfJointlySurjective _ (fun x ↦ exists_stageLeg_eq R M₃ x)
        (fun _ u hu ↦ exists_stageTrans_eq_zero R M₃ u hu)
  · exact nonempty_splitting_stageFunctor h h₁ H p
  · change IsIso (𝟙 (ModuleCat.of R M₁))
    infer_instance

/-- A morphism of short complexes of modules commutes with their injections, on elements. -/
private lemma τ₁_comm_apply {R : Type u} [CommRing R] {S₁ S₂ : ShortComplex (ModuleCat.{v} R)}
    (φ : S₁ ⟶ S₂) (w : S₁.X₁) : S₂.f.hom (φ.τ₁.hom w) = φ.τ₂.hom (S₁.f.hom w) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, φ.comm₁₂]

/-- The retraction of a splitting solves in `X₁` a linear system that the injection solves in
`X₂`: this is what makes item (6) imply item (3). -/
private lemma eq_sum_smul_splitting_r {R : Type u} [CommRing R]
    {S : ShortComplex (ModuleCat.{v} R)} (sp : S.Splitting) {n m : ℕ} (x : Fin n → S.X₁)
    (y : Fin m → S.X₂) (a : Fin n → Fin m → R)
    (hxy : ∀ i, S.f.hom (x i) = ∑ l, a i l • y l) (i : Fin n) :
    x i = ∑ l, a i l • sp.r.hom (y l) := by
  have hr : sp.r.hom (S.f.hom (x i)) = x i :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom sp.f_r) (x i)
  rw [← hr, hxy i, map_sum]
  simp

/-- Let a short exact sequence be the colimit of a directed system of split exact sequences whose
left-hand maps to the first term are isomorphisms. A linear system in the first term with a solution
in the middle term has a solution in the first term: it can be solved at a stage of the system,
where the retraction of the splitting solves it. -/
private theorem exists_eq_sum_smul_of_isColimit {R : Type u} [CommRing R] {J : Type v} [Preorder J]
    [IsDirected J (· ≤ ·)] [Nonempty J] {F : J ⥤ ShortComplex (ModuleCat.{v} R)} {c : Cocone F}
    (hc : IsColimit (ShortComplex.π₂.mapCocone c)) (hs : ∀ j, Nonempty (F.obj j).Splitting)
    (hiso : ∀ j, IsIso (c.ι.app j).τ₁) {n m : ℕ} (x : Fin n → c.pt.X₁) (y : Fin m → c.pt.X₂)
    (a : Fin n → Fin m → R) (hxy : ∀ i, c.pt.f.hom (x i) = ∑ j, a i j • y j) :
    ∃ z : Fin m → c.pt.X₁, ∀ i, x i = ∑ j, a i j • z j := by
  -- lift `y` and `x` to a stage `j`
  obtain ⟨j, y', hy'⟩ : ∃ (j : J) (u : Fin m → (F.obj j).X₂),
      ∀ l, (c.ι.app j).τ₂.hom (u l) = y l := exists_leg_apply_eq_pi hc y
  have := hiso j
  have hx' (i) : (c.ι.app j).τ₁.hom ((inv (c.ι.app j).τ₁).hom (x i)) = x i := by simp
  -- the relation holds at some later stage `k`
  obtain ⟨k, hk, hk₀⟩ := exists_map_eq_sum_smul hc
    (fun i ↦ (F.obj j).f.hom ((inv (c.ι.app j).τ₁).hom (x i))) y' a fun i ↦ by
      refine (τ₁_comm_apply (c.ι.app j) _).symm.trans
        ((congrArg c.pt.f.hom (hx' i)).trans ((hxy i).trans ?_))
      exact Finset.sum_congr rfl fun l _ ↦ congrArg (a i l • ·) (hy' l).symm
  have hkey (i) : (F.obj k).f.hom ((F.map (homOfLE hk)).τ₁.hom ((inv (c.ι.app j).τ₁).hom (x i))) =
      ∑ l, a i l • (F.map (homOfLE hk)).τ₂.hom (y' l) :=
    (τ₁_comm_apply (F.map (homOfLE hk)) _).trans (hk₀ i)
  -- where the sequence splits
  obtain ⟨s⟩ := hs k
  refine ⟨fun l ↦ (c.ι.app k).τ₁.hom (s.r.hom ((F.map (homOfLE hk)).τ₂.hom (y' l))), fun i ↦ ?_⟩
  have hleg := cocone_ι_map_apply (ShortComplex.π₁.mapCocone c) hk ((inv (c.ι.app j).τ₁).hom (x i))
  refine (hleg.trans (hx' i)).symm.trans ((congrArg (c.ι.app k).τ₁.hom
    (eq_sum_smul_splitting_r s _ _ a hkey i)).trans ?_)
  simp

/-! ### The theorem -/

/-- (2) ⇒ (3) of Stacks 058K: if `f₁ ⊗ Q` is injective for every finitely presented `Q`, then a
linear system in `M₁` with a solution in `M₂` has a solution in `M₁`. -/
private theorem exists_eq_sum_smul_of_injective_rTensor {R : Type u} [CommRing R] [Small.{v} R]
    {M₁ M₂ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {f₁ : M₁ →ₗ[R] M₂}
    (H : ∀ (Q : Type v) [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q],
      Function.Injective (f₁.rTensor Q)) {n m : ℕ} (x : Fin n → M₁) (y : Fin m → M₂)
    (a : Fin n → Fin m → R) (hxy : ∀ i, f₁ (x i) = ∑ j, a i j • y j) :
    ∃ z : Fin m → M₁, ∀ i, x i = ∑ j, a i j • z j := by
  let K := LinearMap.range (mulVecModule a R)
  have : Small.{v} ((Fin n → R) ⧸ K) := small_of_surjective K.mkQ_surjective
  have : Module.FinitePresentation R ((Fin n → R) ⧸ K) :=
    Module.finitePresentation_of_surjective K.mkQ K.mkQ_surjective
      (by rw [Submodule.ker_mkQ]; exact Submodule.fg_range _)
  let e := Shrink.linearEquiv.{v} R ((Fin n → R) ⧸ K)
  have : Module.FinitePresentation R (Shrink.{v} ((Fin n → R) ⧸ K)) :=
    e.finitePresentation_iff.mpr inferInstance
  -- the image of `x` in `M₂ⁿ` comes from `M₂ᵐ`, so its class in `M₂ ⊗ Q` vanishes
  have hy : (fun i ↦ f₁ (x i)) ∈ LinearMap.range (mulVecModule a M₂) :=
    ⟨y, funext fun i ↦ by rw [mulVecModule_apply, hxy i]⟩
  rw [mem_range_mulVecModule_iff] at hy
  -- and so does the class of `x` in `M₁ ⊗ Q`
  have hx : lTensor M₁ K.mkQ ((TensorProduct.piScalarRight R R M₁ (Fin n)).symm x) = 0 := by
    apply rTensor_injective_congr f₁ e (H _)
    rwa [map_zero, ← lTensor_rTensor_comm, rTensor_piScalarRight_symm]
  obtain ⟨z, hz⟩ := (mem_range_mulVecModule_iff a M₁ x).2 hx
  exact ⟨z, fun i ↦ by rw [← hz, mulVecModule_apply]⟩

/-- (4) ⇒ (5) of Stacks 058K: a map from a finitely presented module to `M₃` lifts to `M₂` if maps
`Rⁿ → M₁` extend along `α : Rⁿ → Rᵐ` whenever they do so in `M₂`. -/
private theorem surjective_compRight_of_forall_exists_comp_eq {R : Type u} [CommRing R]
    {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃}
    (h : Function.Exact f₁ f₂) (h₂ : Function.Surjective f₂)
    (H : ∀ (n m : ℕ) (α : (Fin n →₀ R) →ₗ[R] (Fin m →₀ R)) (β : (Fin n →₀ R) →ₗ[R] M₁)
      (γ : (Fin m →₀ R) →ₗ[R] M₂), f₁ ∘ₗ β = γ ∘ₗ α → ∃ δ : (Fin m →₀ R) →ₗ[R] M₁, δ ∘ₗ α = β)
    (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P] :
    Function.Surjective (LinearMap.compRight (M := P) R f₂) := by
  intro φ
  obtain ⟨n, m, α, g, hg, hαg⟩ := exists_fin_presentation R P
  -- lift `φ ∘ g` to `γ : Rᵐ → M₂`, and `γ ∘ α` to `β : Rⁿ → M₁`
  obtain ⟨γ, hγ⟩ := Module.projective_lifting_property f₂ (φ ∘ₗ g) h₂
  have hγ' (w) : f₂ (γ w) = φ (g w) := LinearMap.congr_fun hγ w
  obtain ⟨β, hβ⟩ := Module.projective_lifting_property f₁.rangeRestrict
    ((γ ∘ₗ α).codRestrict (LinearMap.range f₁) fun v ↦ (h _).mp
      (by rw [LinearMap.comp_apply, hγ', hαg.apply_apply_eq_zero, map_zero]))
    f₁.surjective_rangeRestrict
  obtain ⟨δ, hδ⟩ := H n m α β γ
    (LinearMap.ext fun v ↦ congrArg Subtype.val (LinearMap.congr_fun hβ v))
  -- the lift `γ - f₁ ∘ δ` kills the relations, hence descends to `P`
  have hker : LinearMap.ker g ≤ LinearMap.ker (γ - f₁ ∘ₗ δ) := fun w hw ↦ by
    obtain ⟨v, rfl⟩ := (hαg w).mp hw
    have hv : f₁ (β v) = γ (α v) := congrArg Subtype.val (LinearMap.congr_fun hβ v)
    have hv' : δ (α v) = β v := LinearMap.congr_fun hδ v
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, hv', hv, sub_self]
  refine ⟨(LinearMap.ker g).liftQ _ hker ∘ₗ (g.quotKerEquivOfSurjective hg).symm.toLinearMap,
    LinearMap.ext fun p ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hg p
  simp [LinearMap.quotKerEquivOfSurjective_symm_apply, h.apply_apply_eq_zero, hγ']

/-- For an exact sequence `0 → M₁ →[f₁] M₂ →[f₂] M₃ → 0` of `R`-modules the following are
equivalent:

1. it is universally exact: `f₁ ⊗ Q` is injective for every module `Q`;
2. `0 → M₁ ⊗ Q → M₂ ⊗ Q → M₃ ⊗ Q → 0` is exact for every finitely presented `Q`;
3. if `f₁ (x i) = ∑ j, a i j • y j` for finitely many `x i ∈ M₁`, then `x i = ∑ j, a i j • z j` for
   some `z j ∈ M₁`;
4. for `α : Rⁿ → Rᵐ`, `β : Rⁿ → M₁` and `γ : Rᵐ → M₂` with `f₁ ∘ β = γ ∘ α` there is `δ : Rᵐ → M₁`
   with `δ ∘ α = β`;
5. `Hom_R(P, M₂) → Hom_R(P, M₃)` is surjective for every finitely presented `P`;
6. the sequence is a directed colimit of split exact sequences `0 → M₁ → M_{2,j} → M_{3,j} → 0` with
   `M_{3,j}` finitely presented. -/
@[stacks 058K]
theorem _root_.Function.Exact.universallyExact_tfae {R : Type u} [CommRing R] [Small.{v} R]
    {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃}
    (h : Function.Exact f₁ f₂) (h₁ : Function.Injective f₁) (h₂ : Function.Surjective f₂) :
    List.TFAE
      [ ∀ (Q : Type v) [AddCommGroup Q] [Module R Q], Function.Injective (f₁.rTensor Q),
        ∀ (Q : Type v) [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q],
          Function.Injective (f₁.rTensor Q) ∧ Function.Exact (f₁.rTensor Q) (f₂.rTensor Q) ∧
            Function.Surjective (f₂.rTensor Q),
        ∀ (n m : ℕ) (x : Fin n → M₁) (y : Fin m → M₂) (a : Fin n → Fin m → R),
          (∀ i, f₁ (x i) = ∑ j, a i j • y j) → ∃ z : Fin m → M₁, ∀ i, x i = ∑ j, a i j • z j,
        ∀ (n m : ℕ) (α : (Fin n →₀ R) →ₗ[R] (Fin m →₀ R)) (β : (Fin n →₀ R) →ₗ[R] M₁)
          (γ : (Fin m →₀ R) →ₗ[R] M₂), f₁ ∘ₗ β = γ ∘ₗ α →
            ∃ δ : (Fin m →₀ R) →ₗ[R] M₁, δ ∘ₗ α = β,
        ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P],
          Function.Surjective (LinearMap.compRight (M := P) R f₂),
        ∃ (J : Type v) (_ : Preorder J) (_ : IsDirected J (· ≤ ·)) (_ : Nonempty J)
            (F : J ⥤ ShortComplex (ModuleCat.{v} R)) (c : Cocone F) (_ : IsColimit c)
            (_ : c.pt ≅ ModuleCat.shortComplexOfCompEqZero f₁ f₂ h.linearMap_comp_eq_zero),
          ∀ j, Nonempty (F.obj j).Splitting ∧ Module.FinitePresentation R (F.obj j).X₃ ∧
            IsIso ((c.ι.app j).τ₁) ] := by
  tfae_have 1 → 2 := fun H Q _ _ _ ↦
    ⟨H Q, rTensor_exact Q h h₂, LinearMap.rTensor_surjective Q h₂⟩
  tfae_have 2 → 3 := fun H _ _ ↦ exists_eq_sum_smul_of_injective_rTensor fun Q _ _ _ ↦ (H Q).1
  tfae_have 3 → 4 := by
    intro H n m α β γ hsq
    obtain ⟨z, hz⟩ := H n m (fun i ↦ β (Finsupp.single i 1)) (fun j ↦ γ (Finsupp.single j 1))
      (fun i j ↦ α (Finsupp.single i 1) j) fun i ↦ by
        refine (LinearMap.congr_fun hsq (Finsupp.single i 1)).trans ?_
        conv_lhs => rw [LinearMap.comp_apply, finsupp_eq_sum_smul_single (α _), map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_smul γ _ _
    refine ⟨Finsupp.linearCombination R z, linearMap_ext_single fun i ↦ ?_⟩
    rw [LinearMap.comp_apply, linearCombination_apply_fin, hz i]
  tfae_have 4 → 5 := surjective_compRight_of_forall_exists_comp_eq h h₂
  tfae_have 5 → 6 := exists_directed_split_colimit_of_surjective_compRight h h₁ h₂
  tfae_have 3 → 1 := fun H Q _ _ ↦ injective_rTensor_of_solvable H Q
  tfae_have 6 → 3 := by
    rintro ⟨J, _, _, _, F, c, hc, e, hst⟩ n m x y a hxy
    refine exists_eq_sum_smul_of_isColimit (c := c.extend e.hom)
      (isColimitOfPreserves ShortComplex.π₂ (hc.extendIso e.hom)) (fun j ↦ (hst j).1) (fun j ↦ ?_)
      x y a hxy
    have := (hst j).2.2
    exact IsIso.comp_isIso' this (inferInstanceAs (IsIso (ShortComplex.π₁.map e.hom)))
  tfae_finish

end DCAG.RingTheory.UniversalExactTFAE

open CategoryTheory CategoryTheory.Limits

namespace DCAG.RingTheory.UniversalExactSplit

/-- A linear map admitting a retraction is injective after tensoring with any module: the tensored
retraction is a left inverse of the tensored map. See also [SGA, 3 I 4.6.6]. -/
private lemma rTensor_injective_of_comp_eq_id {R : Type*} [CommSemiring R] {M N : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N} {r : N →ₗ[R] M}
    (hr : r ∘ₗ f = LinearMap.id) (Q : Type*) [AddCommMonoid Q] [Module R Q] :
    Function.Injective (f.rTensor Q) := by
  intro a b hab
  simpa [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hr] using congrArg (r.rTensor Q) hab

/-- An exact sequence `0 → M₁ →[f₁] M₂ → M₃ → 0` with `M₃` of finite presentation splits if and only
if `f₁ ⊗ Q` is injective for every module `Q`. -/
@[stacks 058L]
theorem _root_.Function.Exact.split_iff_forall_rTensor_injective {R : Type u} [CommRing R]
    [Small.{v} R] {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃] [Module.FinitePresentation R M₃]
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} (h : Function.Exact f₁ f₂)
    (h₁ : Function.Injective f₁) (h₂ : Function.Surjective f₂) :
    (∃ l : M₃ →ₗ[R] M₂, f₂ ∘ₗ l = LinearMap.id) ↔
      ∀ (Q : Type v) [AddCommGroup Q] [Module R Q],
        Function.Injective (f₁.rTensor Q) := by
  constructor
  · rintro hsec Q _ _
    have key := h.split_tfae'.out 1 2
    obtain ⟨-, r, hr⟩ := key.mp ⟨h₁, hsec⟩
    exact rTensor_injective_of_comp_eq_id hr Q
  · intro huniv
    have key := (h.universallyExact_tfae h₁ h₂).out 1 5
    obtain ⟨l, hl⟩ := key.mp huniv M₃ LinearMap.id
    exact ⟨l, by simpa using hl⟩

end DCAG.RingTheory.UniversalExactSplit
