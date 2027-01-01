/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperYoneda
public import Mathlib.NumberTheory.PrimeCounting
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.PrimeSkyscraperSum
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
public import TopicsForDerivedCategoriesInGeometry.Duality.RepresentedCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.Perfectness.FieldFlatDimension
public import TriangulatedCategories.WeakApproximability.GluedNormalization

/-!
# Relative perfectness is not detected on the fibres of unbounded complexes

Example 6.17 of [GL26] (`ex:relative_perf_counterexample`): on `S = Y₁ = Y₂ = Spec ℤ`, with
`f₁` and `f₂` the identity, the complex

`K = 𝒪 ⊕ ⨁_{n ≥ 1} (t_n)_*𝒪[n] ∈ D^-_coh(S)`

(`DCAG.BaseChange.primeSkyscraperSum`) has all its derived fibres `Lt^*K`, over the
morphisms `t : Spec k ⟶ S` from fields, in `D^b_coh(Spec k)`, hence relatively perfect over both
factors; but `K` is not bounded below, hence relatively perfect over neither factor.  So the
criteria that detect relative perfectness of a kernel in `D^b_coh` on the fibres
(`BaseChange.isRelPerfOverFst_of_fibres`, `isRelPerfOverFst_of_closedFibres`,
`isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`; Proposition 6.15 (2), (3) and Theorem 6.16)
fail for kernels in `D^-_coh`.

The kernel lives on `Y₁ ×_S Y₂ = S ×_S S`; it is the pullback of `K` along the first projection,
which is an isomorphism.

## Main definitions

* `DCAG.BaseChange.primeSkyscraperKernel`: `K` as a kernel on `S ×_S S`.

## Main results

* `DCAG.BaseChange.dminusCoh_primeSkyscraperSum`: `K ∈ D^-_coh(S)`.
* `DCAG.BaseChange.dbCoh_pull_primeSkyscraperSum`: `Lt^*K ∈ D^b_coh(Spec k)`.
* `DCAG.BaseChange.isRelPerfOver_baseChangeKernel_and_not_isRelPerfOver`: a kernel in `D^-_coh`, not
  bounded below, whose base changes to all points are relatively perfect, but which is not (Example
  6.17).
* `DCAG.BaseChange.fibres_and_not_isRelPerfOver`,
  `DCAG.BaseChange.closedFibres_and_not_isRelPerfOver` and
  `DCAG.BaseChange.not_isRelPerfOver_iff_fibres`: this kernel satisfies every
  hypothesis of these criteria except boundedness, and is not relatively perfect.

## References

* [GL26] Example 6.17.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u})

/-! ### `Spec ℤ` and its identity -/

/-- `Spec ℤ` is a Noetherian algebraic space. -/
theorem isNoetherianSpace_specIntSpace : IsNoetherianSpace (specIntSpace B) :=
  isNoetherianSpace_baseSpace B _ B.contains_terminal

/-- The closed immersion `Spec 𝔽_p ⟶ Spec ℤ` is proper. -/
theorem isProperHom_primeFieldHom (p : ℕ) [Fact p.Prime] : IsProperHom (primeFieldHom B p) := by
  have h : (BigFppfOver.toScheme B _ B.contains_terminal).map (primeFieldObjectHom B p) =
    terminal.from _ :=
    terminal.hom_ext _ _
  have : AlgebraicGeometry.IsProper (terminal.from (Spec (.of (PrimeField.{u} p)))) := inferInstance
  exact (Space.isProper_yoneda_map_iff B _ B.contains_terminal (primeFieldObjectHom B p)).2
    (h ▸ this)

/-! ### `K` is coherent, and so are its fibres -/

section Sum

variable (p : ℕ+ → ℕ) [∀ n, Fact (p n).Prime]

/-- The summands `(t_n)_*𝒪[n]` of `K` lie in `D^b_coh(Spec ℤ)`. -/
theorem dbCoh_primeSkyscraperSummand (n : ℕ+) :
    DbCoh (specIntSpace B) (primeSkyscraperSummand B p n) :=
  dbCoh_shift (dbCoh_push_of_isProper (primeFieldHom B (p n))
    (isNoetherianSpace_specIntSpace B) (isProperHom_primeFieldHom B (p n))
    (dbCoh_structureObj _)) n

/-- **`K ∈ D^-_coh(Spec ℤ)`.** -/
theorem dminusCoh_primeSkyscraperSum : DminusCoh (specIntSpace B) (primeSkyscraperSum B p) := by
  have hN := isNoetherianSpace_specIntSpace B
  have h₀ := dbCoh_structureObj (specIntSpace B)
  have h₁ := dminusCoh_of_isPseudoCoherent hN h₀.1.2 h₀.2
  refine ⟨⟨0, isZero_homology_primeSkyscraperSum B p⟩, fun j ↦ ?_⟩
  by_cases h : ∃ n : ℕ+, j = -n
  · obtain ⟨n, rfl⟩ := h
    obtain ⟨i⟩ := nonempty_homology_primeSkyscraperSum_iso B p n
    have h₂ := dbCoh_primeSkyscraperSummand B p n
    exact DCAG.Duality.coh_of_iso i.symm
      ((dminusCoh_of_isPseudoCoherent hN h₂.1.2 h₂.2).2 _)
  · obtain ⟨i⟩ := nonempty_homology_primeSkyscraperSum_iso_of_forall_ne B p j (not_exists.1 h)
    exact DCAG.Duality.coh_of_iso i.symm (h₁.2 j)

variable (x : Representative (specIntSpace B))

/-- **`Lt^*K ∈ D^b_coh(Spec k)`** for every morphism `t : Spec k ⟶ Spec ℤ` from a field, if the
prime numbers `p n` are pairwise distinct. -/
theorem dbCoh_pull_primeSkyscraperSum (hp : Function.Injective p) :
    DbCoh x.space ((pull x.hom).obj (primeSkyscraperSum B p)) := by
  have := isTriangulated_dbCoh x.space
  have := instIsClosedUnderIsomorphismsDbCoh x.space
  have h₀ : DbCoh x.space (structureDerived x.space) := dbCoh_structureObj x.space
  by_cases h : ∃ n, x.Represents (primeFieldPoint B (p n))
  · obtain ⟨n, hn⟩ := h
    obtain ⟨i⟩ := nonempty_pull_primeSkyscraperSum_iso B p x hp n hn
    have h₁ := DCAG.WeakApproximability.prop_biprod_of_isTriangulated (DbCoh x.space)
      (dbCoh_shift h₀ n) (dbCoh_shift h₀ (n + 1))
    exact (DbCoh x.space).prop_of_iso i.symm
      (DCAG.WeakApproximability.prop_biprod_of_isTriangulated _ h₀ h₁)
  · obtain ⟨i⟩ := nonempty_pull_primeSkyscraperSum_iso_of_forall_ne B p x (not_exists.1 h)
    exact (DbCoh x.space).prop_of_iso i.symm h₀

end Sum

/-! ### The kernel on `S ×_S S` -/

/-- There is an infinite sequence of prime numbers `p₁ < p₂ < ⋯`. -/
theorem exists_strictMono_prime : ∃ p : ℕ+ → ℕ, StrictMono p ∧ ∀ n, (p n).Prime :=
  ⟨fun n ↦ Nat.nth Nat.Prime n, fun _ _ h ↦ Nat.nth_strictMono Nat.infinite_setOfPred_prime h,
    fun n ↦ Nat.prime_nth_prime n⟩

section Kernel

variable (p : ℕ+ → ℕ) [∀ n, Fact (p n).Prime]

/-- The complex `K` as a kernel on `Y₁ ×_S Y₂`, for `Y₁ = Y₂ = S = Spec ℤ` and `f₁`, `f₂` the
identity: its pullback along the first projection `S ×_S S ⟶ S`, which is an isomorphism. -/
def primeSkyscraperKernel :
    D B _ B.contains_terminal (pullback (𝟙 (specIntSpace B)) (𝟙 (specIntSpace B))) :=
  (pull (pullback.fst (𝟙 (specIntSpace B)) (𝟙 (specIntSpace B)))).obj (primeSkyscraperSum B p)

/-- `S ×_S S` is a Noetherian algebraic space. -/
theorem isNoetherianSpace_pullback_id_id :
    IsNoetherianSpace (pullback (𝟙 (specIntSpace B)) (𝟙 (specIntSpace B))) :=
  isNoetherianSpace_of_isProperHom (pullback.fst _ _) (isNoetherianSpace_specIntSpace B)
    (isProperHom_fst (isProperHom_id _))

/-- The kernel lies in `D^-_coh(S ×_S S)`. -/
theorem dminusCoh_primeSkyscraperKernel : DminusCoh _ (primeSkyscraperKernel B p) := by
  have h := dminusCoh_primeSkyscraperSum B p
  exact dminusCoh_of_isPseudoCoherent (isNoetherianSpace_pullback_id_id B)
    (Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B _ B.contains_terminal _ _
      (dqc_of_dminusCoh h))
    (Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ _
      (isPseudoCoherent_of_dminusCoh (isNoetherianSpace_specIntSpace B) h))

/-- The kernel is not bounded. -/
theorem not_dbqc_primeSkyscraperKernel : ¬ Dbqc _ (primeSkyscraperKernel B p) := by
  let q := asIso (pullback.fst (𝟙 (specIntSpace B)) (𝟙 (specIntSpace B)))
  intro h
  refine not_dbqc_primeSkyscraperSum B p (Perfectness.dbqc_of_iso
    (Openness.pullInvPullIso q (primeSkyscraperSum B p)) ?_)
  exact RelativelyPerfect.dbqc_pull_of_isFlat q.inv (Openness.isFlatHom_of_iso q.symm) h

variable (x : Representative (specIntSpace B))

/-- The base change of the kernel to `Spec k` is the pullback of `Lt^*K` along the isomorphism
`(S ×_S Spec k) ×_{Spec k} (S ×_S Spec k) ⟶ Spec k`. -/
def baseChangeKernelPrimeSkyscraperKernelIso :
    IntegralTransform.baseChangeKernel (𝟙 (specIntSpace B)) (𝟙 _) x.hom
      (primeSkyscraperKernel B p) ≅
      (pull (pullback.fst (pullback.snd (𝟙 (specIntSpace B)) x.hom)
        (pullback.snd (𝟙 (specIntSpace B)) x.hom) ≫ pullback.snd _ x.hom)).obj
          ((pull x.hom).obj (primeSkyscraperSum B p)) :=
  ((pullComp B _ B.contains_terminal _ _).app _).symm ≪≫
    eqToIso (by rw [cubeMap_fst, Category.assoc, ← pullback.condition, Category.comp_id]) ≪≫
    (pullComp B _ B.contains_terminal _ x.hom).app _

/-- The base change of the kernel to `Spec k` is relatively perfect over both factors. -/
theorem isRelPerfOver_baseChangeKernel_primeSkyscraperKernel (hp : Function.Injective p) :
    IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
        (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p)) ∧
      IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
        (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p)) := by
  have h := (Perfectness.hasFiniteFlatDimension_of_dbCoh_space x
    (dbCoh_pull_primeSkyscraperSum B p x hp)).pull_iso
      (asIso (pullback.fst (pullback.snd (𝟙 (specIntSpace B)) x.hom)
        (pullback.snd (𝟙 (specIntSpace B)) x.hom) ≫ pullback.snd _ x.hom))
  have h' := h.of_iso (baseChangeKernelPrimeSkyscraperKernelIso B p x).symm
  exact ⟨h'.isRelativelyPerfect _ (Openness.isFlatHom_of_iso (asIso (pullback.fst _ _))),
    h'.isRelativelyPerfect _ (Openness.isFlatHom_of_iso (asIso (pullback.snd _ _)))⟩

/-- The kernel is relatively perfect over neither factor. -/
theorem not_isRelPerfOver_primeSkyscraperKernel :
    ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) ∧
      ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) :=
  ⟨fun h ↦ not_dbqc_primeSkyscraperKernel B p (RelativelyPerfect.dbqc_of_isRelativelyPerfect _ h),
    fun h ↦ not_dbqc_primeSkyscraperKernel B p (RelativelyPerfect.dbqc_of_isRelativelyPerfect _ h)⟩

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
    DminusCoh (specIntSpace B) (primeSkyscraperSum B p) ∧
      (∀ x : Representative (specIntSpace B),
        ((∀ n, ¬ x.Represents (primeFieldPoint B (p n))) →
          Nonempty ((pull x.hom).obj (primeSkyscraperSum B p) ≅ structureDerived x.space)) ∧
        (∀ n, x.Represents (primeFieldPoint B (p n)) →
          Nonempty ((pull x.hom).obj (primeSkyscraperSum B p) ≅ structureDerived x.space ⊞
            ((structureDerived x.space)⟦(n : ℤ)⟧ ⊞
              (structureDerived x.space)⟦(n + 1 : ℤ)⟧))) ∧
        DbCoh x.space ((pull x.hom).obj (primeSkyscraperSum B p)) ∧
        IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p)) ∧
        IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p))) ∧
      (∀ n : ℕ+, ¬ IsZero ((DerivedCategory.homologyFunctor _ (-n : ℤ)).obj
        (primeSkyscraperSum B p))) ∧
      ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) ∧
      ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) :=
  ⟨dminusCoh_primeSkyscraperSum B p,
    fun x ↦ ⟨nonempty_pull_primeSkyscraperSum_iso_of_forall_ne B p x,
      nonempty_pull_primeSkyscraperSum_iso B p x hp.injective,
      dbCoh_pull_primeSkyscraperSum B p x hp.injective,
      isRelPerfOver_baseChangeKernel_primeSkyscraperKernel B p x hp.injective⟩,
    not_isZero_homology_primeSkyscraperSum B p, not_isRelPerfOver_primeSkyscraperKernel B p⟩

/-! ### The fibre criteria fail for unbounded kernels -/

/-- **Relative perfectness on all fibres does not imply relative perfectness of an unbounded
kernel** (the boundedness in [GL26, Proposition 6.15 (2)] cannot be dropped).  The space
`S = Spec ℤ` is Noetherian, `f₁ = f₂ = 𝟙 S` is proper and flat, the kernel lies in
`D^-_coh(Y₁ ×_S Y₂)`, and its base change along every morphism `Spec k ⟶ S` from a field is
relatively perfect over both factors; but the kernel is relatively perfect over neither `Y₁` nor
`Y₂`.  Compare `BaseChange.isRelPerfOverFst_of_fibres`, whose kernel lies in
`D^b_coh`. -/
theorem fibres_and_not_isRelPerfOver (hp : StrictMono p) :
    (IsNoetherianSpace (specIntSpace B) ∧ IsProperHom (𝟙 (specIntSpace B)) ∧
      IsFlatHom (𝟙 (specIntSpace B)) ∧ DminusCoh _ (primeSkyscraperKernel B p) ∧
      ∀ x : Representative (specIntSpace B),
        IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p)) ∧
        IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p))) ∧
      ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) ∧
      ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) :=
  ⟨⟨isNoetherianSpace_specIntSpace B, isProperHom_id _, DCAG.AlgebraicSpace.isFlatHom_id _,
      dminusCoh_primeSkyscraperKernel B p,
      fun x ↦ isRelPerfOver_baseChangeKernel_primeSkyscraperKernel B p x hp.injective⟩,
    not_isRelPerfOver_primeSkyscraperKernel B p⟩

/-- **Relative perfectness on the fibres at closed points does not imply relative perfectness of an
unbounded kernel** (the boundedness in [GL26, Proposition 6.15 (3)] cannot be dropped).  The space
`S = Spec ℤ` is Noetherian, `f₁ = f₂ = 𝟙 S` is proper and flat, the kernel lies in
`D^-_coh(Y₁ ×_S Y₂)`, and every closed point of `|S|` has a representative along which its base
change is relatively perfect over both factors; but the kernel is relatively perfect over neither
`Y₁` nor `Y₂`.  Compare `isRelPerfOverFst_of_closedFibres`, whose kernel lies in `D^b_coh`. -/
theorem closedFibres_and_not_isRelPerfOver (hp : StrictMono p) :
    (IsNoetherianSpace (specIntSpace B) ∧ IsProperHom (𝟙 (specIntSpace B)) ∧
      IsFlatHom (𝟙 (specIntSpace B)) ∧ DminusCoh _ (primeSkyscraperKernel B p) ∧
      ∀ q : Pts (specIntSpace B), IsClosedPt q → ∃ x : Representative (specIntSpace B),
        x.Represents q ∧
        IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p)) ∧
        IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p))) ∧
      ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) ∧
      ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) :=
  have ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆⟩ := fibres_and_not_isRelPerfOver B hp
  ⟨⟨h₁, h₂, h₃, h₄, fun q _ ↦
    (Representative.exists_represents q).imp fun x hx ↦ ⟨hx, h₅ x⟩⟩, h₆⟩

/-- **For an unbounded kernel, relative perfectness and relative perfectness on all fibres are not
equivalent** (the boundedness in [GL26, Theorem 6.16] cannot be dropped).  The space
`S = Spec ℤ` is Noetherian, `f₁ = f₂ = 𝟙 S` is proper and flat, and the kernel lies in
`D^-_coh(Y₁ ×_S Y₂)`; its base changes along all morphisms from spectra of fields are relatively
perfect, but the kernel is not, over `Y₁` as over `Y₂`.  Compare
`isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`, whose kernel lies in `D^b_coh`. -/
theorem not_isRelPerfOver_iff_fibres (hp : StrictMono p) :
    (IsNoetherianSpace (specIntSpace B) ∧ IsProperHom (𝟙 (specIntSpace B)) ∧
      IsFlatHom (𝟙 (specIntSpace B)) ∧ DminusCoh _ (primeSkyscraperKernel B p)) ∧
      ¬ (IsRelPerfOverFst (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) ↔
        ∀ x : Representative (specIntSpace B),
          IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
            (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p))) ∧
      ¬ (IsRelPerfOverSnd (𝟙 _) (𝟙 _) (primeSkyscraperKernel B p) ↔
        ∀ x : Representative (specIntSpace B),
          IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
            (IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p))) :=
  have ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆, h₇⟩ := fibres_and_not_isRelPerfOver B hp
  ⟨⟨h₁, h₂, h₃, h₄⟩, fun h ↦ h₆ (h.2 fun x ↦ (h₅ x).1), fun h ↦ h₇ (h.2 fun x ↦ (h₅ x).2)⟩

end Kernel

end DCAG.BaseChange
