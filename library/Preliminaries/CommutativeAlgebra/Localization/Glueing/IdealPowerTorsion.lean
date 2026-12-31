/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/IdealPowerTorsion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.IPowerTorsion

/-!
# Flat base change of `I`-power torsion modules

Let `S` be a flat `R`-algebra and `I` an ideal of `R`.

## Main definitions

* `IPowerTorsion.unitMap`: the map `M → M ⊗[R] S`, `m ↦ m ⊗ₜ 1`.

## Main results

* `IPowerTorsion.baseChange_bijective_iff_quotientMap_bijective`: the map `M → M ⊗[R] S` is
  bijective for every `I`-power torsion module `M` if and only if `R ⧸ I → S ⧸ IS` is bijective.
* `IPowerTorsion.baseChange_equiv_of_quotientMap_bijective`: if `R ⧸ I → S ⧸ IS` is bijective and
  `I` is finitely generated, then base change is an equivalence between the categories of `I`-power
  torsion modules.
-/

@[expose] public section

open CategoryTheory
open scoped ChangeOfRings

namespace IPowerTorsion

universe u v w v₁ v₂ v₃

/-! ### Base change along a flat map that is an isomorphism modulo `I` -/

/-- The unit of the base-change adjunction: the `R`-linear map `M → M ⊗[R] S`, `m ↦ m ⊗ₜ 1`. -/
abbrev unitMap (R : Type u) (S : Type v) (M : Type w)
    [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] :
    M →ₗ[R] TensorProduct R M S :=
  (TensorProduct.mk R M S).flip 1

/-- The unit is natural in `M`. -/
private lemma rTensor_unitMap {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    {M : Type*} {N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (x : M) : f.rTensor S (unitMap R S M x) = unitMap R S N (f x) := by
  simp

private lemma bijective_unitMap_congr {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] {M : Type*} {N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) :
    Function.Bijective (unitMap R S M) ↔ Function.Bijective (unitMap R S N) := by
  rw [← Function.Bijective.of_comp_iff' (e.rTensor S).bijective,
    ← Function.Bijective.of_comp_iff (unitMap R S N) e.bijective]
  exact iff_of_eq (congrArg _ (funext fun x ↦ rTensor_unitMap e.toLinearMap x))

/-- If the unit is bijective on a submodule and on the quotient by it, then it is bijective on the
module. -/
private lemma bijective_unitMap_of_extension {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] {M : Type w} [AddCommGroup M] [Module R M]
    {N : Submodule R M} (hN : Function.Bijective (unitMap R S N))
    (hQ : Function.Bijective (unitMap R S (M ⧸ N))) : Function.Bijective (unitMap R S M) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun z ↦ ?_⟩
  · have hxN : x ∈ N := (Submodule.Quotient.mk_eq_zero N).1 (hQ.1 (by
      rw [← N.mkQ_apply, ← rTensor_unitMap, hx, map_zero, map_zero]))
    have h0 : unitMap R S N ⟨x, hxN⟩ = 0 :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := S) N.subtype N.injective_subtype
        (by rw [rTensor_unitMap, map_zero]; exact hx)
    exact congrArg Subtype.val (hN.1 (h0.trans (map_zero _).symm))
  · obtain ⟨q, hq⟩ := hQ.2 (N.mkQ.rTensor S z)
    obtain ⟨m, rfl⟩ := N.mkQ_surjective q
    obtain ⟨n, hn⟩ := (Module.Flat.rTensor_exact S (LinearMap.exact_subtype_mkQ N)
      (z - unitMap R S M m)).1 (by rw [map_sub, rTensor_unitMap, hq, sub_self])
    obtain ⟨n, rfl⟩ := hN.2 n
    exact ⟨n + m, by rw [map_add, ← eq_sub_iff_add_eq, ← hn, rTensor_unitMap]; rfl⟩

/-- The unit is bijective on `R ⧸ I` if and only if `R ⧸ I → S ⧸ IS` is bijective. -/
private lemma bijective_unitMap_quotient_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) :
    Function.Bijective (unitMap R S (R ⧸ I)) ↔ Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I
  rw [← Function.Bijective.of_comp_iff' e.bijective]
  refine iff_of_eq (congrArg _ (funext fun x ↦ ?_))
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Function.comp_apply, Ideal.quotientMap_mk]
  refine .trans ?_ (Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk ..).symm
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def]
  exact congr($((mul_one _).symm) ⊗ₜ[R] _)

/-- If `R ⧸ I → S ⧸ IS` is bijective, then the unit is bijective on every module annihilated by
`I`. -/
private lemma bijective_unitMap_of_annihilator {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] {I : Ideal R} (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    {M : Type w} [AddCommGroup M] [Module R M] (hM : I ≤ Module.annihilator R M) :
    Function.Bijective (unitMap R S M) := by
  have ht : Module.IsTorsionBySet R M I := fun x a ↦ Module.mem_annihilator.1 (hM a.2) x
  let _ : Module (R ⧸ I) M := ht.module
  have : IsScalarTower R (R ⧸ I) M := ht.isScalarTower
  let e : (R ⧸ I) ≃ₗ[R ⧸ I] TensorProduct R (R ⧸ I) S :=
    .ofBijective (Algebra.linearMap (R ⧸ I) _) ((bijective_unitMap_quotient_iff I).2 hq)
  let e' := (TensorProduct.rid (R ⧸ I) M).symm.trans ((e.lTensor M).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ I) (R ⧸ I) M S))
  have he1 : e 1 = 1 ⊗ₜ 1 := map_one (algebraMap (R ⧸ I) (TensorProduct R (R ⧸ I) S))
  have he (x : M) : unitMap R S M x = e' x := by simp [e', he1]
  exact (funext he : ⇑(unitMap R S M) = e') ▸ e'.bijective

/-- If `R ⧸ I → S ⧸ IS` is bijective, then the unit is bijective on every module annihilated by a
power of `I`. -/
private lemma bijective_unitMap_of_pow_annihilator {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] {I : Ideal R} (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (n : ℕ) {M : Type w} [AddCommGroup M] [Module R M] (hM : I ^ n ≤ Module.annihilator R M) :
    Function.Bijective (unitMap R S M) := by
  induction n generalizing M with
  | zero =>
    have : Subsingleton M := Module.annihilator_eq_top_iff.1 (top_le_iff.1 (by simpa using hM))
    exact ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    refine bijective_unitMap_of_extension (N := I ^ n • ⊤)
      (bijective_unitMap_of_annihilator hq fun a ha ↦ Module.mem_annihilator.2 fun x ↦ ?_)
      (ih fun a ha ↦ Module.mem_annihilator.2 fun x ↦ ?_)
    · refine Subtype.ext (Submodule.smul_induction_on (p := fun z : M ↦ a • z = 0) x.2
        (fun b hb y _ ↦ ?_) fun x y hx hy ↦ by rw [smul_add, hx, hy, add_zero])
      rw [smul_smul]
      exact Module.mem_annihilator.1 (hM (pow_succ' I n ▸ Ideal.mul_mem_mul ha hb)) y
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha Submodule.mem_top)

/-- An element of an `I`-power torsion module generates a submodule annihilated by a power of
`I`. -/
private lemma exists_pow_le_annihilator_span_singleton {R : Type u} [CommRing R] {I : Ideal R}
    {M : Type w} [AddCommGroup M] [Module R M] (hM : Module.IsIPowerTorsion R M I) (m : M) :
    ∃ n : ℕ, I ^ n ≤ Module.annihilator R (R ∙ m) := by
  obtain ⟨n, _, hn⟩ := hM m
  refine ⟨n, fun a ha ↦ Module.mem_annihilator.2 fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact (smul_comm a r m).trans (by rw [hn a ha, smul_zero]; rfl)

/-- Suppose that `S` is flat over `R`. The canonical map from every `I`-power torsion `R`-module to
its base change to `S` is an isomorphism if and only if the canonical map `R ⧸ I → S ⧸ IS` is an
isomorphism. -/
theorem baseChange_bijective_iff_quotientMap_bijective
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)
    (hflat : Module.Flat R S) :
    ((∀ (M : Type (max u v w)) [AddCommGroup M] [Module R M],
        Module.IsIPowerTorsion R M I →
          Function.Bijective ((TensorProduct.mk R M S).flip 1)) ↔
      Function.Bijective
        (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map)) := by
  refine ⟨fun h ↦ ?_, fun hq M _ _ hM ↦ ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun z ↦ ?_⟩⟩
  · rw [← bijective_unitMap_quotient_iff,
      ← bijective_unitMap_congr (ULift.moduleEquiv.{u, u, max u v w} (R := R) (M := R ⧸ I))]
    refine h _ fun ⟨x⟩ ↦ ⟨1, one_pos, fun a ha ↦ ULift.ext ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right r (by simpa using ha))
  · obtain ⟨n, hn⟩ := exists_pow_le_annihilator_span_singleton hM x
    have h0 : unitMap R S (R ∙ x) ⟨x, Submodule.mem_span_singleton_self x⟩ = 0 :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := S) (R ∙ x).subtype
        (R ∙ x).injective_subtype (by rw [rTensor_unitMap, map_zero]; exact hx)
    exact congrArg Subtype.val
      ((bijective_unitMap_of_pow_annihilator hq n hn).1 (h0.trans (map_zero _).symm))
  · induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩
    | tmul m s =>
      obtain ⟨n, hn⟩ := exists_pow_le_annihilator_span_singleton hM m
      obtain ⟨x, hx⟩ := (bijective_unitMap_of_pow_annihilator hq n hn).2
        (⟨m, Submodule.mem_span_singleton_self m⟩ ⊗ₜ[R] s)
      exact ⟨x, (rTensor_unitMap (R ∙ m).subtype x).symm.trans (by rw [hx]; rfl)⟩

/-! ### Primary components, quotients and extensions -/

/-- For a finitely generated `I`, an element whose multiples by `I` all lie in the `I`-primary
component lies in the `I`-primary component itself. -/
private theorem mem_primaryComponent_of_smul_mem
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG)
    {M : Type*} [AddCommGroup M] [Module R M] (x : M)
    (hx : ∀ a ∈ I, a • x ∈ Ideal.primaryComponent M I) :
    x ∈ Ideal.primaryComponent M I := by
  have hrad : I ≤ (Ideal.torsionOf R M x).radical := by
    intro a ha
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem M I (a • x)).mp (hx a ha)
    refine (Ideal.mem_radical_iff.mpr ⟨n + 1, ?_⟩)
    rw [Ideal.mem_torsionOf_iff, pow_succ, mul_smul]
    exact (Submodule.mem_torsionBySet_iff _ _).mp hn
      ⟨a ^ n, Ideal.pow_mem_pow ha n⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hI
  exact (Ideal.primaryComponent_mem M I x).mpr ⟨n,
    (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨a, ha⟩ ↦
      (Ideal.mem_torsionOf_iff x a).mp (hn ha)⟩

/-- For a finitely generated `I`, no nonzero element of `M ⧸ M[I^∞]` is annihilated by `I`. -/
private theorem torsionBySet_quotient_primaryComponent_eq_bot
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] :
    Submodule.torsionBySet R (M ⧸ (Ideal.primaryComponent M I)) (I : Set R) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := (Ideal.primaryComponent M I).mkQ_surjective q
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply mem_primaryComponent_of_smul_mem I hI x
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change a • (Ideal.primaryComponent M I).mkQ x = 0
  exact (Submodule.mem_torsionBySet_iff _ _).mp hq ⟨a, ha⟩

/-- If no nonzero element of `M` is annihilated by `I`, the same holds for every positive power
of `I`. -/
private theorem torsionBySet_pow_eq_bot
    {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type*} [AddCommGroup M] [Module R M]
    (h : Submodule.torsionBySet R M (I : Set R) = ⊥) :
    ∀ n : ℕ, 1 ≤ n →
      Submodule.torsionBySet R M ((I ^ n : Ideal R) : Set R) = ⊥ := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using h
  | succ k ih =>
      rw [Submodule.eq_bot_iff]
      intro m hm
      have hmI : m ∈ Submodule.torsionBySet R M (I : Set R) := by
        rw [Submodule.mem_torsionBySet_iff]
        rintro ⟨a, ha⟩
        have ham : a • m ∈
            Submodule.torsionBySet R M ((I ^ (1 + k) : Ideal R) : Set R) := by
          rw [Submodule.mem_torsionBySet_iff]
          rintro ⟨b, hb⟩
          rw [smul_smul]
          rw [Submodule.mem_torsionBySet_iff] at hm
          apply hm ⟨b * a, ?_⟩
          rw [show 1 + (k + 1) = (1 + k) + 1 by lia, pow_succ]
          exact Ideal.mul_mem_mul hb ha
        rwa [ih (by lia)] at ham
      rwa [h] at hmI

/-- Having no nonzero element annihilated by a finitely generated ideal is detected by
injectivity of the multiplication map `m ↦ (f i • m)ᵢ` attached to a finite generating family. -/
private lemma torsionBySet_eq_bot_iff_toPiSMul_injective
    {A : Type u} [CommRing A] (J : Ideal A)
    {Q : Type w} [AddCommGroup Q] [Module A Q]
    (t : ℕ) (f : Fin t → A) (hf : J = Ideal.span (Set.range f)) :
    Submodule.torsionBySet A Q (J : Set A) = ⊥ ↔
      Function.Injective (toPiSMul (M := Q) t f) := by
  rw [toPiSMul_injective_iff]
  constructor
  · intro h m hm
    have hm' : m ∈ Submodule.torsionBySet A Q (Set.range f) := by
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨_, i, rfl⟩
      exact hm i
    rwa [Submodule.torsionBySet_eq_torsionBySet_span, ← hf, h] at hm'
  · intro h
    rw [Submodule.eq_bot_iff]
    intro m hm
    apply h m
    intro i
    rw [Submodule.mem_torsionBySet_iff] at hm
    exact hm ⟨f i, hf.symm ▸ Ideal.subset_span (Set.mem_range_self i)⟩

/-- Injectivity of the multiplication map is preserved by flat base change. -/
lemma toPiSMul_baseChange_injective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    {Q : Type w} [AddCommGroup Q] [Module R Q] [Module.Flat R S]
    (t : ℕ) (f : Fin t → R) (h : Function.Injective (toPiSMul (M := Q) t f)) :
    Function.Injective (toPiSMul (M := TensorProduct R S Q) t (algebraMap R S ∘ f)) := by
  let a := (toPiSMul (M := Q) t f).lTensor S
  let e := TensorProduct.piRight R S S (fun _ : Fin t ↦ Q)
  have ha : Function.Injective a :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ h
  have he : Function.Injective e := e.injective
  have heq (z : TensorProduct R S Q) :
      e (a z) = toPiSMul t (algebraMap R S ∘ f) z := by
    induction z using TensorProduct.inductionOn with
    | tmul s q => ext i; simp [a, e, toPiSMul, Algebra.smul_def]
    | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
  intro x y hxy
  apply ha
  apply he
  simpa only [heq] using hxy

/-- Having no nonzero element annihilated by a finitely generated `I` is preserved by flat base
change. -/
lemma torsionBySet_baseChange_eq_bot
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (hI : I.FG) {Q : Type w} [AddCommGroup Q] [Module R Q]
    [Module.Flat R S] (hQ : Submodule.torsionBySet R Q (I : Set R) = ⊥) :
    Submodule.torsionBySet S (TensorProduct R S Q)
      (I.map (algebraMap R S) : Set S) = ⊥ := by
  obtain ⟨A, hA⟩ := hI
  obtain ⟨t, f, hf⟩ := A.finite_toSet.fin_embedding
  have hgen : I = Ideal.span (Set.range f) := by
    rw [hf]
    exact hA.symm
  have hgenS : I.map (algebraMap R S) =
      Ideal.span (Set.range (algebraMap R S ∘ f)) := by
    rw [hgen, Ideal.map_span]
    congr 1
    ext s
    simp [Function.comp_def]
  apply (torsionBySet_eq_bot_iff_toPiSMul_injective
    (I.map (algebraMap R S)) t (algebraMap R S ∘ f) hgenS).2
  apply toPiSMul_baseChange_injective
  exact (torsionBySet_eq_bot_iff_toPiSMul_injective I t f hgen).1 hQ

/-- The `I`-primary component of a module is `I`-power torsion. -/
lemma primaryComponent_isIPowerTorsion
    {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type w} [AddCommGroup M] [Module R M] :
    Module.IsIPowerTorsion R (Ideal.primaryComponent M I) I := by
  rintro ⟨m, hm⟩
  rw [Ideal.primaryComponent_mem] at hm
  obtain ⟨n, hn⟩ := hm
  rw [Submodule.mem_torsionBySet_iff] at hn
  exact ⟨n + 1, n.succ_pos, fun a ha ↦ Subtype.ext (hn ⟨a, Ideal.pow_le_pow_right n.le_succ ha⟩)⟩

/-- The unit sends the `I`-primary component into the `IS`-primary component of the base
change. -/
lemma one_tmul_mem_primaryComponent
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) {M : Type w} [AddCommGroup M] [Module R M]
    (x : Ideal.primaryComponent M I) :
    (1 : S) ⊗ₜ[R] x.1 ∈
      Ideal.primaryComponent (TensorProduct R S M) (I.map (algebraMap R S)) := by
  have hx := x.property
  rw [Ideal.primaryComponent_mem] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff] at hn ⊢
  rintro ⟨b, hb⟩
  rw [← Ideal.map_pow] at hb
  let J : Ideal S := {
    carrier := {c | c • ((1 : S) ⊗ₜ[R] x.1) = 0}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      change (a + b) • ((1 : S) ⊗ₜ[R] x.1) = 0
      rw [add_smul, ha, hb, add_zero]
    smul_mem' := by intro a b hb; simpa [smul_smul, mul_comm] using congrArg (a • ·) hb }
  have hle : (I ^ n).map (algebraMap R S) ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change algebraMap R S a • ((1 : S) ⊗ₜ[R] x.1) = 0
    change (algebraMap R S a * 1) ⊗ₜ[R] x.1 = 0
    rw [mul_one, show algebraMap R S a = a • (1 : S) by simp [Algebra.smul_def],
      TensorProduct.smul_tmul,
      hn ⟨a, ha⟩, TensorProduct.tmul_zero]
  exact hle hb

/-- An `S`-module which is `IS`-power torsion is `I`-power torsion for the restricted
`R`-structure. -/
lemma isIPowerTorsion_restrictScalars
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) {M : Type w} [AddCommGroup M] [Module S M]
    (hM : Module.IsIPowerTorsion S M (I.map (algebraMap R S))) :
    letI : Module R M := Module.compHom M (algebraMap R S)
    Module.IsIPowerTorsion R M I := by
  let : Module R M := Module.compHom M (algebraMap R S)
  intro m
  obtain ⟨n, hn, hnm⟩ := hM m
  refine ⟨n, hn, fun a ha ↦ ?_⟩
  change algebraMap R S a • m = 0
  apply hnm
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ ha

/-- Let `S` be flat over `R`. An element of the `IS`-primary component of `S ⊗[R] M` comes from
`S ⊗[R] P`, where `P` is the `I`-primary component of `M`. -/
private lemma mem_range_lTensor_primaryComponent
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {I : Ideal R} (hI : I.FG) {M : Type (max u v w)} [AddCommGroup M] [Module R M]
    {y : TensorProduct R S M}
    (hy : y ∈ Ideal.primaryComponent (TensorProduct R S M) (I.map (algebraMap R S))) :
    y ∈ LinearMap.range ((Ideal.primaryComponent M I).subtype.lTensor S) := by
  have hz := Ideal.primaryComponent_map_mem _
    (LinearMap.baseChange S (Ideal.primaryComponent M I).mkQ) ⟨y, hy⟩
  obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).1 hz
  have h0 : Submodule.torsionBySet S (TensorProduct R S (M ⧸ (Ideal.primaryComponent M I)))
      (((I.map (algebraMap R S)) ^ n : Ideal S) : Set S) = ⊥ := by
    rcases n with _ | n
    · simp
    · exact torsionBySet_pow_eq_bot _ (torsionBySet_baseChange_eq_bot I hI
        (torsionBySet_quotient_primaryComponent_eq_bot I hI M)) (n + 1) (by lia)
  rw [h0] at hn
  rw [← (Module.Flat.lTensor_exact S
    (LinearMap.exact_subtype_mkQ (Ideal.primaryComponent M I))).linearMap_ker_eq]
  exact hn

/-- Flat base change which is an isomorphism modulo a finitely generated `I` identifies the
`I`-primary component of `M` with the `IS`-primary component of `S ⊗[R] M`. -/
lemma primaryComponent_baseChange_equiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (hI : I.FG) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (M : Type (max u v w)) [AddCommGroup M] [Module R M] :
    ∃ e : Ideal.primaryComponent M I ≃ₗ[R]
        Ideal.primaryComponent (TensorProduct R S M) (I.map (algebraMap R S)),
      ∀ x, (e x : TensorProduct R S M) = (1 : S) ⊗ₜ[R] x.1 := by
  let P := Ideal.primaryComponent M I
  let e : P →ₗ[R] Ideal.primaryComponent (TensorProduct R S M) (I.map (algebraMap R S)) := {
    toFun x := ⟨1 ⊗ₜ x.1, one_tmul_mem_primaryComponent I x⟩
    map_add' x y := Subtype.ext (TensorProduct.tmul_add _ x.1 y.1)
    map_smul' r x := Subtype.ext (TensorProduct.tmul_smul r (1 : S) x.1) }
  have hP := (baseChange_bijective_iff_quotientMap_bijective R S I hflat).2 hq P
    (primaryComponent_isIPowerTorsion I)
  refine ⟨.ofBijective e ⟨fun x y hxy ↦ hP.1 ?_, fun ⟨y, hy⟩ ↦ ?_⟩, fun _ ↦ rfl⟩
  · apply Module.Flat.rTensor_preserves_injective_linearMap P.subtype Subtype.val_injective
    simpa [e] using congrArg (TensorProduct.comm R S M) (congrArg Subtype.val hxy)
  · obtain ⟨z, rfl⟩ := mem_range_lTensor_primaryComponent hI hy
    obtain ⟨x, hx⟩ := hP.2 (TensorProduct.comm R S P z)
    refine ⟨x, Subtype.ext ((TensorProduct.comm R S M).injective ?_)⟩
    rw [← LinearMap.rTensor_comm]
    exact congrArg (P.subtype.rTensor S) hx

/-- Every element of an `I`-power torsion module lies in the `I`-primary component. -/
lemma mem_primaryComponent_of_isIPowerTorsion
    {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type w} [AddCommGroup M] [Module R M]
    (hM : Module.IsIPowerTorsion R M I) (m : M) :
    m ∈ Ideal.primaryComponent M I := by
  obtain ⟨n, _, hn⟩ := hM m
  exact (Ideal.primaryComponent_mem M I m).mpr
    ⟨n, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ hn a.1 a.2⟩

/-- A module all of whose elements lie in the `I`-primary component is `I`-power torsion. -/
lemma isIPowerTorsion_of_mem_primaryComponent
    {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type w} [AddCommGroup M] [Module R M]
    (hM : ∀ m : M, m ∈ Ideal.primaryComponent M I) :
    Module.IsIPowerTorsion R M I := by
  intro m
  have hm := hM m
  rw [Ideal.primaryComponent_mem] at hm
  obtain ⟨n, hn⟩ := hm
  rw [Submodule.mem_torsionBySet_iff] at hn
  exact ⟨n + 1, n.succ_pos, fun a ha ↦ hn ⟨a, Ideal.pow_le_pow_right n.le_succ ha⟩⟩

/-- Bijectivity of `m ↦ m ⊗ₜ 1` transfers to bijectivity of `m ↦ 1 ⊗ₜ m`. -/
lemma one_tmul_bijective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    {M : Type w} [AddCommGroup M] [Module R M]
    (h : Function.Bijective ((TensorProduct.mk R M S).flip 1)) :
    Function.Bijective (TensorProduct.mk R S M 1) := by
  constructor
  · intro x y hxy
    apply h.1
    simpa using congrArg (TensorProduct.comm R S M) hxy
  · intro z
    obtain ⟨m, hm⟩ := h.2 ((TensorProduct.comm R S M) z)
    refine ⟨m, ?_⟩
    apply (TensorProduct.comm R S M).injective
    simpa using hm

/-- The base change of an `I`-power torsion module is `IS`-power torsion, as soon as the unit is
bijective on it. -/
lemma extension_isIPowerTorsion
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) {M : Type w} [AddCommGroup M] [Module R M]
    (hM : Module.IsIPowerTorsion R M I)
    (hunit : Function.Bijective ((TensorProduct.mk R M S).flip 1)) :
    Module.IsIPowerTorsion S (TensorProduct R S M)
      (I.map (algebraMap R S)) := by
  apply isIPowerTorsion_of_mem_primaryComponent
  intro z
  obtain ⟨m, hm⟩ := (one_tmul_bijective hunit).2 z
  rw [← hm]
  exact one_tmul_mem_primaryComponent I
    ⟨m, mem_primaryComponent_of_isIPowerTorsion I hM m⟩

/-- If `M` or `N` is `I`-power torsion, homomorphisms `M → N` have values in the `I`-primary
component of `N`. -/
private lemma apply_mem_primaryComponent {R : Type u} [CommRing R] {I : Ideal R} {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hMN : Module.IsIPowerTorsion R M I ∨ Module.IsIPowerTorsion R N I) (f : M →ₗ[R] N) (m : M) :
    f m ∈ Ideal.primaryComponent N I :=
  hMN.elim
    (fun hM ↦ Ideal.primaryComponent_map_mem I f
      ⟨m, mem_primaryComponent_of_isIPowerTorsion I hM m⟩)
    (fun hN ↦ mem_primaryComponent_of_isIPowerTorsion I hN (f m))

/-- Base change is bijective on `Hom`-modules as soon as one of the two modules is `I`-power
torsion. -/
lemma hom_baseChange_bijective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (hI : I.FG) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (M N : Type (max u v w)) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hMN : Module.IsIPowerTorsion R M I ∨ Module.IsIPowerTorsion R N I) :
    Function.Bijective (fun f : M →ₗ[R] N ↦ LinearMap.baseChange S f) := by
  have hunit := (baseChange_bijective_iff_quotientMap_bijective R S I hflat).2 hq
  have hMN' := hMN.imp (fun h ↦ extension_isIPowerTorsion I h (hunit M h))
    (fun h ↦ extension_isIPowerTorsion I h (hunit N h))
  obtain ⟨e, he⟩ := primaryComponent_baseChange_equiv I hI hflat hq N
  refine ⟨fun f g hfg ↦ LinearMap.ext fun m ↦ ?_, fun g ↦ ?_⟩
  · have h : (1 : S) ⊗ₜ[R] f m = (1 : S) ⊗ₜ[R] g m := DFunLike.congr_fun hfg ((1 : S) ⊗ₜ[R] m)
    have : (⟨f m, apply_mem_primaryComponent hMN f m⟩ : Ideal.primaryComponent N I) =
        ⟨g m, apply_mem_primaryComponent hMN g m⟩ :=
      e.injective (Subtype.ext (by simpa [he] using h))
    exact congrArg Subtype.val this
  · let g' := g.restrictScalars R ∘ₗ TensorProduct.mk R S M 1
    let z : M →ₗ[R] Ideal.primaryComponent (TensorProduct R S N) (I.map (algebraMap R S)) := {
      toFun m := ⟨g' m, apply_mem_primaryComponent hMN' g _⟩
      map_add' m m' := Subtype.ext (g'.map_add m m')
      map_smul' r m := Subtype.ext (g'.map_smul r m) }
    refine ⟨(Ideal.primaryComponent N I).subtype ∘ₗ e.symm.toLinearMap ∘ₗ z, ?_⟩
    ext m
    change (1 : S) ⊗ₜ[R] (e.symm (z m)).1 = (z m).1
    rw [← he, LinearEquiv.apply_symm_apply]

/-- The counit of the extension/restriction adjunction is bijective on every `IS`-power torsion
`S`-module. -/
theorem extendRestrictScalarsAdj_counit_app_bijective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (M : ModuleCat.{max u v w} S)
    (hM : Module.IsIPowerTorsion S M (I.map (algebraMap R S))) :
    Function.Bijective
      ((ModuleCat.extendRestrictScalarsAdj.{max u w, u, v} (algebraMap R S)).counit.app M) := by
  let N := (ModuleCat.restrictScalars (algebraMap R S)).obj M
  have hr : Module.IsIPowerTorsion R N I := isIPowerTorsion_restrictScalars I hM
  have hunit :=
    (baseChange_bijective_iff_quotientMap_bijective R S I hflat).2 hq N hr
  have hu : Function.Bijective (TensorProduct.mk R S N 1) :=
    one_tmul_bijective hunit
  let S' := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  let eS : S ≃ₗ[R] S' := {
    toFun := id
    invFun := id
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := by
      intro r s
      change r • s = algebraMap R S r * s
      exact Algebra.smul_def r s }
  let eT : TensorProduct R S N ≃ₗ[R] TensorProduct R S' N :=
    TensorProduct.congr eS (LinearEquiv.refl R N)
  have hcat : Function.Bijective (fun m : N ↦ (eS (1 : S)) ⊗ₜ[R] m) :=
    eT.bijective.comp hu
  let c := (ModuleCat.extendRestrictScalarsAdj.{max u w, u, v} (algebraMap R S)).counit.app M
  have hc (m : M) : c ((1 : S) ⊗ₜ[R] m) = m :=
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul.{u, v, max u w}
      (algebraMap R S) M m
  refine (Function.Bijective.of_comp_iff c hcat).mp ?_
  exact (funext hc : (c ∘ fun m : N ↦ (eS (1 : S)) ⊗ₜ[R] m) = id) ▸ Function.bijective_id

/-- Extension of scalars on `ModuleCat` is the tensor product `S ⊗[R] M`. -/
noncomputable def tensorModuleCatEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (M : ModuleCat.{max u v w} R) :
    TensorProduct R S M ≃ₗ[S]
      (ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)).obj M := by
  let S' := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  let eS : S ≃ₗ[S] S' := {
    toFun := id
    invFun := id
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  let : IsScalarTower R S S' := ⟨by
    intro r s x
    rw [Algebra.smul_def]
    have hs : r • (s • x) = algebraMap R S r • (s • x) :=
      ModuleCat.restrictScalars.smul_def (algebraMap R S) r (s • x)
    rw [hs, mul_smul]⟩
  exact TensorProduct.AlgebraTensorModule.congr eS (LinearEquiv.refl R M)

/-- `tensorModuleCatEquiv` sends a pure tensor `s ⊗ₜ m` to the pure tensor `s ⊗ₜ m` of the
extension of scalars. -/
lemma tensorModuleCatEquiv_tmul
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (M : ModuleCat.{max u v w} R) (s : S) (m : M) :
    tensorModuleCatEquiv (S := S) M (s ⊗ₜ[R] m) =
      s ⊗ₜ[R, algebraMap R S] m := by
  rfl

/-- Morphisms between extensions of scalars are `S`-linear maps between the tensor products. -/
noncomputable def tensorModuleCatHomEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (M N : ModuleCat.{max u v w} R) :
    ((ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)).obj M ⟶
      (ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)).obj N) ≃
      (TensorProduct R S M →ₗ[S] TensorProduct R S N) := by
  let eM := tensorModuleCatEquiv (S := S) M
  let eN := tensorModuleCatEquiv (S := S) N
  exact {
    toFun g := eN.symm.toLinearMap.comp (g.hom.comp eM.toLinearMap)
    invFun f := ModuleCat.ofHom
      (X := (ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)).obj M)
      (Y := (ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)).obj N)
      (eN.toLinearMap.comp (f.comp eM.symm.toLinearMap))
    left_inv g := by
      apply ModuleCat.homEquiv.injective
      apply LinearMap.ext
      intro x
      change eN (eN.symm (g (eM (eM.symm x)))) = g x
      simp
    right_inv f := by
      apply LinearMap.ext
      intro x
      change eN.symm (eN (f (eM.symm (eM x)))) = f x
      simp }

/-- Under `tensorModuleCatHomEquiv`, the extension of scalars of an `R`-linear map `f` is its
base change `LinearMap.baseChange S f`. -/
lemma tensorModuleCatHomEquiv_map
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (M N : ModuleCat.{max u v w} R) (f : M →ₗ[R] N) :
    tensorModuleCatHomEquiv (S := S) M N
      ((ModuleCat.extendScalars (algebraMap R S)).map (ModuleCat.ofHom f)) =
      LinearMap.baseChange S f := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s m
  change (tensorModuleCatEquiv N).symm
    ((ModuleCat.extendScalars (algebraMap R S)).map (ModuleCat.ofHom f)
      (tensorModuleCatEquiv M (s ⊗ₜ[R] m))) = s ⊗ₜ[R] f m
  rw [tensorModuleCatEquiv_tmul]
  change (tensorModuleCatEquiv N).symm
    (s ⊗ₜ[R, algebraMap R S] f m) = s ⊗ₜ[R] f m
  rw [← tensorModuleCatEquiv_tmul]
  exact (tensorModuleCatEquiv N).symm_apply_apply _

/-- The `ModuleCat` form of `hom_baseChange_bijective`. -/
lemma moduleCatHom_baseChange_bijective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (hI : I.FG) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (M N : ModuleCat.{max u v w} R)
    (hMN : Module.IsIPowerTorsion R M I ∨ Module.IsIPowerTorsion R N I) :
    Function.Bijective (fun f : M →ₗ[R] N ↦
      (ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)).map
        (ModuleCat.ofHom f)) := by
  let E := tensorModuleCatHomEquiv.{u, v, w} (S := S) M N
  have h := hom_baseChange_bijective I hI hflat hq M N hMN
  constructor
  · intro f g hfg
    apply h.1
    change LinearMap.baseChange S f = LinearMap.baseChange S g
    calc
      _ = E ((ModuleCat.extendScalars (algebraMap R S)).map (ModuleCat.ofHom f)) :=
        (tensorModuleCatHomEquiv_map.{u, v, w} M N f).symm
      _ = E ((ModuleCat.extendScalars (algebraMap R S)).map (ModuleCat.ofHom g)) :=
        congrArg E hfg
      _ = LinearMap.baseChange S g :=
        tensorModuleCatHomEquiv_map.{u, v, w} M N g
  · intro g
    obtain ⟨f, hf⟩ := h.2 (E g)
    refine ⟨f, E.injective ?_⟩
    rw [tensorModuleCatHomEquiv_map.{u, v, w} M N f]
    exact hf

/-- The extension of scalars of an `I`-power torsion module is `IS`-power torsion. -/
private lemma extendScalars_isIPowerTorsion
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal R}
    (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    {M : ModuleCat.{max u v w} R} (hM : Module.IsIPowerTorsion R M I) :
    Module.IsIPowerTorsion S ((ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)).obj M)
      (I.map (algebraMap R S)) := by
  intro z
  obtain ⟨n, hn, h⟩ := extension_isIPowerTorsion I hM
    ((baseChange_bijective_iff_quotientMap_bijective R S I hflat).2 hq M hM)
    ((tensorModuleCatEquiv (S := S) M).symm z)
  refine ⟨n, hn, fun a ha ↦ ?_⟩
  have h' := congrArg (tensorModuleCatEquiv (S := S) M) (h a ha)
  rwa [map_smul, map_zero, LinearEquiv.apply_symm_apply] at h'

/-- Extension of scalars is an equivalence between the categories of `I`-power torsion modules. -/
private lemma exists_equivalence_extendScalars
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (hI : I.FG) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map)) :
    ∃ e : ObjectProperty.FullSubcategory (fun M : ModuleCat.{max u v w} R ↦
          Module.IsIPowerTorsion R M I) ≌
        ObjectProperty.FullSubcategory (fun M : ModuleCat.{max u v w} S ↦
          Module.IsIPowerTorsion S M (I.map (algebraMap R S))),
      Nonempty (e.functor ⋙ ObjectProperty.ι _ ≅
        ObjectProperty.ι _ ⋙ ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)) := by
  let P : ObjectProperty (ModuleCat.{max u v w} R) := fun M ↦ Module.IsIPowerTorsion R M I
  let Q : ObjectProperty (ModuleCat.{max u v w} S) :=
    fun M ↦ Module.IsIPowerTorsion S M (I.map (algebraMap R S))
  let B := ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)
  let F := Q.lift (P.ι ⋙ B) fun X ↦ extendScalars_isIPowerTorsion hflat hq X.2
  have h (X Y : P.FullSubcategory) :=
    moduleCatHom_baseChange_bijective I hI hflat hq X.obj Y.obj (Or.inl X.2)
  have : F.Faithful := ⟨fun {X Y} f g hfg ↦ ObjectProperty.hom_ext _ <|
    ModuleCat.homEquiv.injective <| (h X Y).1 (congrArg (fun z : F.obj X ⟶ F.obj Y ↦ z.hom) hfg)⟩
  have : F.Full := ⟨fun {X Y} g ↦ by
    obtain ⟨f, hf⟩ := (h X Y).2 g.hom
    exact ⟨ObjectProperty.homMk (ModuleCat.ofHom f), ObjectProperty.hom_ext _ hf⟩⟩
  have : F.EssSurj := ⟨fun Y ↦ by
    let X : P.FullSubcategory := ⟨(ModuleCat.restrictScalars (algebraMap R S)).obj Y.obj,
      isIPowerTorsion_restrictScalars I Y.2⟩
    have : IsIso ((ModuleCat.extendRestrictScalarsAdj.{max u w, u, v}
        (algebraMap R S)).counit.app Y.obj) := (ConcreteCategory.isIso_iff_bijective _).2
      (extendRestrictScalarsAdj_counit_app_bijective I hflat hq Y.obj Y.2)
    exact ⟨X, ⟨ObjectProperty.isoMk Q (asIso
      ((ModuleCat.extendRestrictScalarsAdj.{max u w, u, v} (algebraMap R S)).counit.app Y.obj))⟩⟩⟩
  have : F.IsEquivalence := { }
  exact ⟨F.asEquivalence, ⟨Q.liftCompιIso (P.ι ⋙ B) _⟩⟩

/-- Let `S` be flat over `R` and `I` a finitely generated ideal with `R ⧸ I ≃ S ⧸ IS`. Then base
change to `S` is bijective on the submodules of `I`-power torsion, bijective on homomorphisms if one
of the two modules is `I`-power torsion, and an equivalence between the categories of `I`-power
torsion modules. -/
theorem baseChange_equiv_of_quotientMap_bijective
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) (hI : I.FG) (hflat : Module.Flat R S)
    (hq : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map)) :
    (∀ (M : Type (max u v w)) [AddCommGroup M] [Module R M],
      ∃ e : Ideal.primaryComponent M I ≃ₗ[R]
          (Ideal.primaryComponent (TensorProduct R S M) (I.map (algebraMap R S))),
        ∀ x, (e x : TensorProduct R S M) = (1 : S) ⊗ₜ[R] x.1) ∧
    (∀ (M N : Type (max u v w)) [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N],
      (Module.IsIPowerTorsion R M I ∨ Module.IsIPowerTorsion R N I) →
        Function.Bijective (fun f : M →ₗ[R] N ↦
          (ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)).map
            (ModuleCat.ofHom f))) ∧
    (∃ e :
        (ObjectProperty.FullSubcategory (fun M : ModuleCat.{max u v w} R ↦
          Module.IsIPowerTorsion R M I)) ≌
        (ObjectProperty.FullSubcategory (fun M : ModuleCat.{max u v w} S ↦
          Module.IsIPowerTorsion S M (I.map (algebraMap R S)))),
      Nonempty (e.functor ⋙ ObjectProperty.ι _ ≅
        ObjectProperty.ι _ ⋙
          ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S))) :=
  ⟨fun M _ _ ↦ primaryComponent_baseChange_equiv I hI hflat hq M,
    fun M N _ _ _ _ hMN ↦ moduleCatHom_baseChange_bijective I hI hflat hq
      (ModuleCat.of R M) (ModuleCat.of R N) hMN,
    exists_equivalence_extendScalars R S I hI hflat hq⟩

/-! ### Resolutions by direct sums of `R ⧸ I ^ n` -/

open scoped DirectSum

end IPowerTorsion
