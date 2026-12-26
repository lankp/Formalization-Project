/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Smooth
import FourierMukai.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
import FourierMukai.BaseChange.BoundedCoherent.PrimeSkyscraperSum
import FourierMukai.BaseChange.Properness.PerfectnessCoincide
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.Duality.RepresentedCoherent
import FourierMukai.Examples.EllipticFibration.Coherence
import FourierMukai.Openness.IsoTransport
import FourierMukai.Perfectness.FieldFlatDimension
import FourierMukai.Statements.NonVacuity
import FourierMukai.WeakApproximability.GluedNormalization
import Mathlib.NumberTheory.PrimeCounting
import StacksFrontier.AlgebraicGeometry.Spaces.ClopenLiftOverHenselianPair

/-!
# Relative perfectness is not detected on the fibres of unbounded complexes

Example 6.17 of [GL26] (`ex:relative_perf_counterexample`): on `S = Y₁ = Y₂ = Spec ℤ`, with
`f₁` and `f₂` the identity, the complex

`K = 𝒪 ⊕ ⨁_{n ≥ 1} (t_n)_*𝒪[n] ∈ D^-_coh(S)`

(`FourierMukai.BaseChange.primeSkyscraperSum`) has all its derived fibres `Lt^*K`, over the
morphisms `t : Spec k ⟶ S` from fields, in `D^b_coh(Spec k)`, hence relatively perfect over both
factors; but `K` is not bounded below, hence relatively perfect over neither factor.  So the
boundedness of the kernel cannot be dropped in Proposition 6.15 (2), (3) and Theorem 6.16.

The kernel lives on `Y₁ ×_S Y₂ = S ×_S S`; it is the pullback of `K` along the first projection,
which is an isomorphism.

## Main definitions

* `FourierMukai.BaseChange.primeSkyscraperKernel`: `K` as a kernel on `S ×_S S`.

## Main results

* `FourierMukai.BaseChange.dminusCoh_primeSkyscraperSum`: `K ∈ D^-_coh(S)`.
* `FourierMukai.BaseChange.dbCoh_pull_primeSkyscraperSum`: `Lt^*K ∈ D^b_coh(Spec k)`.
* `FourierMukai.BaseChange.isRelPerfOver_baseChangeKernel_and_not_isRelPerfOver`: Example 6.17.
* `FourierMukai.BaseChange.fibres_and_not_isRelPerfOver`,
  `FourierMukai.BaseChange.closedFibres_and_not_isRelPerfOver` and
  `FourierMukai.BaseChange.not_isRelPerfOver_iff_fibres`: this kernel satisfies every
  hypothesis of Proposition 6.15 (2), (3) and of Theorem 6.16 except boundedness, and is not
  relatively perfect.

## References

* [GL26] Example 6.17.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.Examples.Elliptic FourierMukai.IntegralTransform
  FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} (hZ : B.Contains (⊤_ Scheme.{u}))

/-! ### `Spec ℤ` and its identity -/

/-- `Spec ℤ` is a Noetherian algebraic space. -/
theorem isNoetherianSpace_specIntSpace : IsNoetherianSpace hZ (specIntSpace hZ) :=
  isNoetherianSpace_baseSpace B _ hZ hZ

/-- The closed immersion `Spec 𝔽_p ⟶ Spec ℤ` is proper. -/
theorem isProperHom_primeFieldHom (p : ℕ) [Fact p.Prime] : IsProperHom (primeFieldHom hZ p) := by
  have h : (BigFppfOver.toScheme B _ hZ).map (primeFieldObjectHom hZ p) = terminal.from _ :=
    terminal.hom_ext _ _
  have : AlgebraicGeometry.IsProper (terminal.from (Spec (.of (PrimeField.{u} p)))) := inferInstance
  exact (Space.isProper_yoneda_map_iff B _ hZ (primeFieldObjectHom hZ p)).2 (h ▸ this)

/-! ### `K` is coherent, and so are its fibres -/

section Sum

variable (p : ℕ+ → ℕ) [∀ n, Fact (p n).Prime]

/-- The summands `(t_n)_*𝒪[n]` of `K` lie in `D^b_coh(Spec ℤ)`. -/
theorem dbCoh_primeSkyscraperSummand (n : ℕ+) :
    DbCoh (specIntSpace hZ) (primeSkyscraperSummand hZ p n) :=
  dbCoh_shift (dbCoh_push_of_isProper hZ (primeFieldHom hZ (p n))
    (isNoetherianSpace_specIntSpace hZ) (isProperHom_primeFieldHom hZ (p n))
    (dbCoh_structureObj _)) n

/-- **`K ∈ D^-_coh(Spec ℤ)`.** -/
theorem dminusCoh_primeSkyscraperSum : DminusCoh (specIntSpace hZ) (primeSkyscraperSum hZ p) := by
  have hN := isNoetherianSpace_specIntSpace hZ
  have h₀ := dbCoh_structureObj (specIntSpace hZ)
  have h₁ := dminusCoh_of_isPseudoCoherent hZ hN h₀.1.2 h₀.2
  refine ⟨⟨0, isZero_homology_primeSkyscraperSum hZ p⟩, fun j ↦ ?_⟩
  by_cases h : ∃ n : ℕ+, j = -n
  · obtain ⟨n, rfl⟩ := h
    obtain ⟨i⟩ := nonempty_homology_primeSkyscraperSum_iso hZ p n
    have h₂ := dbCoh_primeSkyscraperSummand hZ p n
    exact FourierMukai.Duality.coh_of_iso i.symm
      ((dminusCoh_of_isPseudoCoherent hZ hN h₂.1.2 h₂.2).2 _)
  · obtain ⟨i⟩ := nonempty_homology_primeSkyscraperSum_iso_of_forall_ne hZ p j (not_exists.1 h)
    exact FourierMukai.Duality.coh_of_iso i.symm (h₁.2 j)

variable (x : Representative (specIntSpace hZ))

/-- **`Lt^*K ∈ D^b_coh(Spec k)`** for every morphism `t : Spec k ⟶ Spec ℤ` from a field, if the
prime numbers `p n` are pairwise distinct. -/
theorem dbCoh_pull_primeSkyscraperSum (hp : Function.Injective p) :
    DbCoh x.space ((pull x.hom).obj (primeSkyscraperSum hZ p)) := by
  have := isTriangulated_dbCoh x.space
  have := isClosedUnderIsomorphisms_dbCoh x.space
  have h₀ : DbCoh x.space (structureDerived x.space) := dbCoh_structureObj x.space
  by_cases h : ∃ n, x.Represents (primeFieldPoint hZ (p n))
  · obtain ⟨n, hn⟩ := h
    obtain ⟨i⟩ := nonempty_pull_primeSkyscraperSum_iso hZ p x hp n hn
    have h₁ := FourierMukai.WeakApproximability.prop_biprod_of_isTriangulated (DbCoh x.space)
      (dbCoh_shift h₀ n) (dbCoh_shift h₀ (n + 1))
    exact (DbCoh x.space).prop_of_iso i.symm
      (FourierMukai.WeakApproximability.prop_biprod_of_isTriangulated _ h₀ h₁)
  · obtain ⟨i⟩ := nonempty_pull_primeSkyscraperSum_iso_of_forall_ne hZ p x (not_exists.1 h)
    exact (DbCoh x.space).prop_of_iso i.symm h₀

end Sum

/-! ### The kernel on `S ×_S S` -/

/-- There is an infinite sequence of prime numbers `p₁ < p₂ < ⋯`, as in Example 6.17. -/
theorem exists_strictMono_prime : ∃ p : ℕ+ → ℕ, StrictMono p ∧ ∀ n, (p n).Prime :=
  ⟨fun n ↦ Nat.nth Nat.Prime n, fun _ _ h ↦ Nat.nth_strictMono Nat.infinite_setOfPred_prime h,
    fun n ↦ Nat.prime_nth_prime n⟩

section Kernel

variable (p : ℕ+ → ℕ) [∀ n, Fact (p n).Prime]

/-- The complex `K` as a kernel on `Y₁ ×_S Y₂`, for `Y₁ = Y₂ = S = Spec ℤ` and `f₁`, `f₂` the
identity: its pullback along the first projection `S ×_S S ⟶ S`, which is an isomorphism. -/
def primeSkyscraperKernel :
    D B _ hZ (pullback (𝟙 (specIntSpace hZ)) (𝟙 (specIntSpace hZ))) :=
  (pull (pullback.fst (𝟙 (specIntSpace hZ)) (𝟙 (specIntSpace hZ)))).obj (primeSkyscraperSum hZ p)

/-- `S ×_S S` is a Noetherian algebraic space. -/
theorem isNoetherianSpace_pullback_id_id :
    IsNoetherianSpace hZ (pullback (𝟙 (specIntSpace hZ)) (𝟙 (specIntSpace hZ))) :=
  isNoetherianSpace_of_isProperHom hZ (pullback.fst _ _) (isNoetherianSpace_specIntSpace hZ)
    (isProperHom_fst (isProperHom_id _))

/-- The kernel lies in `D^-_coh(S ×_S S)`. -/
theorem dminusCoh_primeSkyscraperKernel : DminusCoh _ (primeSkyscraperKernel hZ p) := by
  have h := dminusCoh_primeSkyscraperSum hZ p
  exact dminusCoh_of_isPseudoCoherent hZ (isNoetherianSpace_pullback_id_id hZ)
    (Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B _ hZ _ _ (dqc_of_dminusCoh h))
    (Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ _
      (isPseudoCoherent_of_dminusCoh hZ (isNoetherianSpace_specIntSpace hZ) h))

/-- The kernel is not bounded. -/
theorem not_dbqc_primeSkyscraperKernel : ¬ Dbqc _ (primeSkyscraperKernel hZ p) := by
  let q := asIso (pullback.fst (𝟙 (specIntSpace hZ)) (𝟙 (specIntSpace hZ)))
  intro h
  refine not_dbqc_primeSkyscraperSum hZ p (Perfectness.dbqc_of_iso
    (Openness.pullInvPullIso q (primeSkyscraperSum hZ p)) ?_)
  exact RelativelyPerfect.dbqc_pull_of_isFlat q.inv (Openness.isFlatHom_of_iso q.symm) h

variable (x : Representative (specIntSpace hZ))

/-- The base change of the kernel to `Spec k` is the pullback of `Lt^*K` along the isomorphism
`(S ×_S Spec k) ×_{Spec k} (S ×_S Spec k) ⟶ Spec k`. -/
def baseChangeKernelPrimeSkyscraperKernelIso :
    IntegralTransform.baseChangeKernel (𝟙 (specIntSpace hZ)) (𝟙 _) x.hom
      (primeSkyscraperKernel hZ p) ≅
      (pull (pullback.fst (pullback.snd (𝟙 (specIntSpace hZ)) x.hom)
        (pullback.snd (𝟙 (specIntSpace hZ)) x.hom) ≫ pullback.snd _ x.hom)).obj
          ((pull x.hom).obj (primeSkyscraperSum hZ p)) :=
  ((pullComp B _ hZ _ _).app _).symm ≪≫
    eqToIso (by rw [cubeMap_fst, Category.assoc, ← pullback.condition, Category.comp_id]) ≪≫
    (pullComp B _ hZ _ x.hom).app _

/-- The base change of the kernel to `Spec k` is relatively perfect over both factors. -/
theorem isRelPerfOver_baseChangeKernel_primeSkyscraperKernel (hp : Function.Injective p) :
    IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
        (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p)) ∧
      IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
        (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p)) := by
  have h := (Perfectness.hasFiniteFlatDimension_of_dbCoh_space hZ x
    (dbCoh_pull_primeSkyscraperSum hZ p x hp)).pull_iso
      (asIso (pullback.fst (pullback.snd (𝟙 (specIntSpace hZ)) x.hom)
        (pullback.snd (𝟙 (specIntSpace hZ)) x.hom) ≫ pullback.snd _ x.hom))
  have h' := h.of_iso (baseChangeKernelPrimeSkyscraperKernelIso hZ p x).symm
  exact ⟨h'.isRelativelyPerfect _ (Openness.isFlatHom_of_iso (asIso (pullback.fst _ _))),
    h'.isRelativelyPerfect _ (Openness.isFlatHom_of_iso (asIso (pullback.snd _ _)))⟩

/-- The kernel is relatively perfect over neither factor. -/
theorem not_isRelPerfOver_primeSkyscraperKernel :
    ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) ∧
      ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) :=
  ⟨fun h ↦ not_dbqc_primeSkyscraperKernel hZ p (RelativelyPerfect.dbqc_of_isRelativelyPerfect _ h),
    fun h ↦ not_dbqc_primeSkyscraperKernel hZ p (RelativelyPerfect.dbqc_of_isRelativelyPerfect _ h)⟩

variable {p}

/-- **Example 6.17** (`ex:relative_perf_counterexample`).  Let `S = Y₁ = Y₂ = Spec ℤ`, with `f₁`
and `f₂` the identity, let `p₁ < p₂ < ⋯` be prime numbers and `t_n : Spec 𝔽_{p_n} ⟶ S` the closed
immersions.  Consider `K = 𝒪 ⊕ ⨁_{n ≥ 1} (t_n)_*𝒪[n]` on `S` (`primeSkyscraperSum`), and `K` as
a kernel on `Y₁ ×_S Y₂` (`primeSkyscraperKernel`).  Then:

* `K ∈ D^-_coh(S)`;
* for a representative `t : Spec k ⟶ S` of a point of `|S|` other than the `p_n`, `Lt^*K ≅ 𝒪`;
* for a representative `t : Spec k ⟶ S` of `p_n`, `Lt^*K ≅ 𝒪 ⊕ 𝒪[n] ⊕ 𝒪[n+1]`;
* in either case `Lt^*K ∈ D^b_coh(Spec k)`, and the base change of `K` to `Spec k` is relatively
  perfect over both factors;
* the cohomology of `K` in degree `-n` is nonzero for every `n ≥ 1`, so that `K` is not bounded
  below, and `K` is relatively perfect over neither factor `S`.

`Spec ℤ` is the terminal scheme.  The last sentence of the example is
`fibres_and_not_isRelPerfOver`, `closedFibres_and_not_isRelPerfOver` and
`not_isRelPerfOver_iff_fibres`.

Source statement: "Set $S=\operatorname{Spec}(\mathbb{Z})$. Let $Y_1=Y_2=S$ with $f_1$ and $f_2$
the identity. Choose an infinite sequence of prime numbers $p_1 < p_2 < \cdots$. For each
$n\geq 1$, denote by $t_n\colon \operatorname{Spec}(\mathbb{F}_{p_n}) \to S$ the associated closed
immersion. Consider $K := \mathcal{O}_S \oplus \bigoplus_{n\geq 1} (t_n)_\ast
\mathcal{O}_{\operatorname{Spec}(\mathbb{F}_{p_n})} [n] \in D^-_{\operatorname{coh}}(S)$. Let
$t\colon \operatorname{Spec}(k)\to S$ be a representative of a point $p\in |S|$. If $p\not\in
\{p_1,p_2,\dots\}$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)}$. If
$p=p_n$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)} \oplus
\mathcal{O}_{\operatorname{Spec}(k)}[n] \oplus \mathcal{O}_{\operatorname{Spec}(k)}[n+1]$. In
either case, $\mathbf{L}t^\ast K \in D^b_{\operatorname{coh}}(\operatorname{Spec}(k))$, and so
$\mathbf{L}t^\ast K$ is relatively perfect over each factor $\operatorname{Spec}(k)$. However, $K$
is not bounded below, and so it is not relatively perfect over either factor $S$ (take $A =
\mathcal{O}_S$ in \Cref{def:relative_perf_stacks}). Thus, the boundedness hypothesis in
\Cref{prop:reflecting_bounded_pseudocoherence_perfectness}
\eqref{prop:reflecting_bounded_pseudocoherence_perfectness2},
\eqref{prop:reflecting_bounded_pseudocoherence_perfectness3} and
\Cref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine} cannot be dropped." -/
@[paper GL26 "ex:relative_perf_counterexample"]
theorem isRelPerfOver_baseChangeKernel_and_not_isRelPerfOver (hp : StrictMono p) :
    DminusCoh (specIntSpace hZ) (primeSkyscraperSum hZ p) ∧
      (∀ x : Representative (specIntSpace hZ),
        ((∀ n, ¬ x.Represents (primeFieldPoint hZ (p n))) →
          Nonempty ((pull x.hom).obj (primeSkyscraperSum hZ p) ≅ structureDerived x.space)) ∧
        (∀ n, x.Represents (primeFieldPoint hZ (p n)) →
          Nonempty ((pull x.hom).obj (primeSkyscraperSum hZ p) ≅ structureDerived x.space ⊞
            ((structureDerived x.space)⟦(n : ℤ)⟧ ⊞
              (structureDerived x.space)⟦(n + 1 : ℤ)⟧))) ∧
        DbCoh x.space ((pull x.hom).obj (primeSkyscraperSum hZ p)) ∧
        IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p)) ∧
        IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p))) ∧
      (∀ n : ℕ+, ¬ IsZero ((DerivedCategory.homologyFunctor _ (-n : ℤ)).obj
        (primeSkyscraperSum hZ p))) ∧
      ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) ∧
      ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) :=
  ⟨dminusCoh_primeSkyscraperSum hZ p,
    fun x ↦ ⟨nonempty_pull_primeSkyscraperSum_iso_of_forall_ne hZ p x,
      nonempty_pull_primeSkyscraperSum_iso hZ p x hp.injective,
      dbCoh_pull_primeSkyscraperSum hZ p x hp.injective,
      isRelPerfOver_baseChangeKernel_primeSkyscraperKernel hZ p x hp.injective⟩,
    not_isZero_homology_primeSkyscraperSum hZ p, not_isRelPerfOver_primeSkyscraperKernel hZ p⟩

/-! ### The boundedness hypotheses of Proposition 6.15 and Theorem 6.16 -/

/-- **The boundedness hypothesis of [GL26, Proposition 6.15 (2)] cannot be dropped.**  The space
`S = Spec ℤ` is Noetherian, `f₁ = f₂ = 𝟙 S` is proper and flat, the kernel lies in
`D^-_coh(Y₁ ×_S Y₂)`, and its base change along every morphism `Spec k ⟶ S` from a field is
relatively perfect over both factors; but the kernel is relatively perfect over neither `Y₁` nor
`Y₂`.  Compare `BaseChange.isRelPerfOverFst_of_fibres`, whose kernel lies in
`D^b_coh`. -/
theorem fibres_and_not_isRelPerfOver (hp : StrictMono p) :
    (IsNoetherianSpace hZ (specIntSpace hZ) ∧ IsProperHom (𝟙 (specIntSpace hZ)) ∧
      IsFlatHom (𝟙 (specIntSpace hZ)) ∧ DminusCoh _ (primeSkyscraperKernel hZ p) ∧
      ∀ x : Representative (specIntSpace hZ),
        IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p)) ∧
        IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p))) ∧
      ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) ∧
      ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) :=
  ⟨⟨isNoetherianSpace_specIntSpace hZ, isProperHom_id _, FourierMukai.AlgebraicSpace.isFlatHom_id _,
      dminusCoh_primeSkyscraperKernel hZ p,
      fun x ↦ isRelPerfOver_baseChangeKernel_primeSkyscraperKernel hZ p x hp.injective⟩,
    not_isRelPerfOver_primeSkyscraperKernel hZ p⟩

/-- **The boundedness hypothesis of [GL26, Proposition 6.15 (3)] cannot be dropped.**  The space
`S = Spec ℤ` is Noetherian, `f₁ = f₂ = 𝟙 S` is proper and flat, the kernel lies in
`D^-_coh(Y₁ ×_S Y₂)`, and every closed point of `|S|` has a representative along which its base
change is relatively perfect over both factors; but the kernel is relatively perfect over neither
`Y₁` nor `Y₂`.  Compare `isRelPerfOverFst_of_closedFibres`, whose kernel lies in `D^b_coh`. -/
theorem closedFibres_and_not_isRelPerfOver (hp : StrictMono p) :
    (IsNoetherianSpace hZ (specIntSpace hZ) ∧ IsProperHom (𝟙 (specIntSpace hZ)) ∧
      IsFlatHom (𝟙 (specIntSpace hZ)) ∧ DminusCoh _ (primeSkyscraperKernel hZ p) ∧
      ∀ q : Pts (specIntSpace hZ), IsClosedPt q → ∃ x : Representative (specIntSpace hZ),
        x.Represents q ∧
        IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p)) ∧
        IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p))) ∧
      ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) ∧
      ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) :=
  have ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩ := fibres_and_not_isRelPerfOver hZ hp
  ⟨⟨h₁, h₂, h₃, h₄, fun q _ ↦
    (Representative.exists_represents q).imp fun x hx ↦ ⟨hx, h₅ x⟩⟩, h₆⟩

/-- **The boundedness hypothesis of [GL26, Theorem 6.16] cannot be dropped.**  The space
`S = Spec ℤ` is Noetherian, `f₁ = f₂ = 𝟙 S` is proper and flat, and the kernel lies in
`D^-_coh(Y₁ ×_S Y₂)`; but condition (3) of the theorem, relative perfectness of the base changes
along all morphisms from spectra of fields, holds and condition (1), relative perfectness of the
kernel, does not, over `Y₁` as over `Y₂`.  Compare
`isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`, whose kernel lies in `D^b_coh`. -/
theorem not_isRelPerfOver_iff_fibres (hp : StrictMono p) :
    (IsNoetherianSpace hZ (specIntSpace hZ) ∧ IsProperHom (𝟙 (specIntSpace hZ)) ∧
      IsFlatHom (𝟙 (specIntSpace hZ)) ∧ DminusCoh _ (primeSkyscraperKernel hZ p)) ∧
      ¬ (IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) ↔
        ∀ x : Representative (specIntSpace hZ),
          IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
            (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p))) ∧
      ¬ (IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel hZ p) ↔
        ∀ x : Representative (specIntSpace hZ),
          IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
            (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel hZ p))) :=
  have ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆, h₇⟩ := fibres_and_not_isRelPerfOver hZ hp
  ⟨⟨h₁, h₂, h₃, h₄⟩, fun h ↦ h₆ (h.2 fun x ↦ (h₅ x).1), fun h ↦ h₇ (h.2 fun x ↦ (h₅ x).2)⟩

end Kernel

end FourierMukai.BaseChange
