/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.BoundedCoherent.TorIndependent

/-!
# GL26 Lemma 6.13: fibres away from the image of the support of the kernel

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`): let
`f₁ : Y₁ ⟶ S` and `f₂ : Y₂ ⟶ S` be morphisms of algebraic spaces and `K ∈ D_qc(Y₁ ×_S Y₂)`.  For
`p ∉ (f₁ ∘ p₁)(Supp(K))` and any representative `t : Spec(k) ⟶ S` of `p`, with the cube
(`diag:fm_cube_pullback`) obtained by base change along `t`, `L(t')^*K` is relatively perfect over
`Y₁ ×_S Spec(k)` (resp. `Y₂ ×_S Spec(k)`).  Moreover `L(t')^*K ≅ 0`; in particular
`Φ_{L(t')^*K}(E) ≅ 0` for all `E ∈ D_qc(Y₁ ×_S Spec(k))`.  Here `p₁ = pullback.fst f₁ f₂`.

## Main results

* `ptsMap_hom_eq`: a representative `x : Spec(k) ⟶ X` of a point sends every point of `Spec(k)` to
  `[x] ∈ |X|` (a field-valued point of `Spec(k)` composed with `x` dominates `x`; Stacks 03BT).
* `isZero_baseChangeKernel`: the claim "`L(t')^*K ≅ 0`": the image of `|t'|` is disjoint from
  `Supp(K)`, since `f₁ ∘ p₁ ∘ t'` factors through `t`, whose image is `{p}`; then Stacks 08GF and
  04K5 (AxiomMath's `AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint`).
* `isRelPerfOver_and_isZero_fibreTransform_of_notMem`: the relative perfectness over both factors
  and the vanishing of `Φ_{L(t')^*K}`.

## Implementation notes

`K` is any object of `D(𝒪)`, and `Φ_{L(t')^*K}(E) ≅ 0` is proved for every `E ∈ D(𝒪)`.  The
statement as printed is its corollary
`BaseChange.baseChangeKernel_trivial_of_not_mem_image_supp`.

## References

* [GL26] Lemma 6.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BT, 04K5, 08GF.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Points -/

/-- `|g ∘ f| = |g| ∘ |f|` (AxiomMath's `pointsMap_comp`). -/
theorem ptsMap_comp_apply {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) (q : Pts X) :
    ptsMap (f ≫ g) q = ptsMap g (ptsMap f q) :=
  congrFun (pointsMap_comp B S hS X.1 f.hom g.hom) q

/-- **A representative `x : Spec(k) ⟶ X` sends every point of `Spec(k)` to `[x]`** (Stacks 03BT):
a field-valued point `y : Spec(ℓ) ⟶ Spec(k)` composed with `x` is dominated by `x` through `y`,
so it has the same class. -/
theorem ptsMap_hom_eq {X : AlgebraicSpaces B S hS} (x : Representative X) (q : Pts x.space) :
    ptsMap x.hom q = x.point := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep q
  refine Quot.sound ⟨_, FieldValuedPoint.dominates_refl B S hS X.1 _, ⟨y.value, ?_⟩⟩
  exact (yonedaEquiv_symm_app_apply x.value _ y.value).symm

/-! ### Lemma 6.13 -/

section Cube

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **`L(t')^*K ≅ 0`** for a representative `t = x.hom` of a point `p ∉ (f₁ ∘ p₁)(Supp(K))`:
the second sentence of Lemma 6.13
(`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`). -/
theorem isZero_baseChangeKernel
    (K : D B S hS (pullback f₁ f₂)) (x : Representative S')
    (hx : x.point ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) :
    IsZero (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) := by
  refine AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint (cubeMap f₁ f₂
    x.hom) (supp _ K) K
    ((AlgebraicSpace.cohomologySupportedOn_iff_supp_subset _ _ K).2 subset_rfl)
    (Set.disjoint_left.2 ?_)
  rintro _ ⟨q, rfl⟩ hq
  refine hx ⟨_, hq, ?_⟩
  have e : cubeMap f₁ f₂ x.hom ≫ pullback.fst f₁ f₂ ≫ f₁ =
      (pullback.fst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom) ≫
        pullback.snd f₁ x.hom) ≫ x.hom := by
    rw [cubeMap_fst_assoc, pullback.condition, Category.assoc]
  have h := ptsMap_comp_apply (cubeMap f₁ f₂ x.hom) (pullback.fst f₁ f₂ ≫ f₁) q
  rw [e, ptsMap_comp_apply, ptsMap_hom_eq] at h
  exact h.symm

/-- **Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`).  Let
`f₁`, `f₂` be morphisms, `K ∈ D(Y₁ ×_{S'} Y₂)`, `p ∉ (f₁ ∘ p₁)(Supp(K))` (`p₁ = pullback.fst f₁ f₂`)
and `x` a representative of `p`, `t = x.hom`.  Then `L(t')^*K` is relatively perfect over
`Y₁ ×_{S'} Spec(k)` and over `Y₂ ×_{S'} Spec(k)`, and `Φ_{L(t')^*K}(E) ≅ 0` for every
`E ∈ D(Y₁ ×_{S'} Spec(k))`.  The vanishing `L(t')^*K ≅ 0` is `isZero_baseChangeKernel`.

`K` and `E` range over `D(𝒪)`; the case of `D_qc` is the printed statement (module docstring,
"Implementation notes").  The proof uses
`AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint` (Stacks 08GF, 04K5). -/
@[paper GL26 "lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case" "for K in D(𝒪)"]
theorem isRelPerfOver_and_isZero_fibreTransform_of_notMem
    (K : D B S hS (pullback f₁ f₂)) (p : Pts S')
    (hp : p ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) (x : Representative S')
    (hx : x.Represents p) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      ∀ E : D B S hS (pullback f₁ x.hom),
        IsZero ((IntegralTransform.fibreTransform f₁ f₂ x.hom K).obj E) := by
  have hz := isZero_baseChangeKernel f₁ f₂ K x (hx ▸ hp)
  exact ⟨isRelativelyPerfect_of_isZero _ hz, isRelativelyPerfect_of_isZero _ hz,
    fun E ↦ isZero_spanTransform_obj _ _ hz E⟩

end Cube

end FourierMukai.BaseChange

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`),
as stated: let `f₁ : Y₁ ⟶ S'`, `f₂ : Y₂ ⟶ S'` be morphisms of algebraic spaces and
`K ∈ D_qc(Y₁ ×_{S'} Y₂)`.  For `p ∉ (f₁ ∘ p₁)(Supp(K))` and a representative `t` of `p`,
`L(t')^*K` is relatively perfect over `Y₁ ×_{S'} Spec k` and over `Y₂ ×_{S'} Spec k`;
moreover `L(t')^*K ≅ 0`, and `Φ_{L(t')^*K}(E) ≅ 0` for every `E ∈ D_qc(Y₁ ×_{S'} Spec k)`.  A
corollary of `BaseChange.isRelPerfOver_and_isZero_fibreTransform_of_notMem`, which holds for
every `K` and `E` in `D(𝒪)`.

Source statement: Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces, with relative perfectness defined as in \Cref{def:relative_perf_stacks}. Let $K\in
D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$. For any $p\not \in (f_1 \circ
p_1)(\operatorname{Supp}(K))$, and for any representative $t\colon \operatorname{Spec}(k)\to S$ of
$p$, with the commutative diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$,
one has that $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1 \times_{S}
\operatorname{Spec}(k)$ (resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$). Moreover,
$\mathbf{L}(t^\prime)^\ast K\cong 0$; in particular, $\Phi_{\mathbf{L}(t^\prime)^\ast K}(E)\cong 0$
for all $E\in D_{\operatorname{qc}}(Y_1\times_S \operatorname{Spec}(k))$. -/
@[paper GL26 "lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case"]
theorem baseChangeKernel_trivial_of_not_mem_image_supp {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (K : D B S hS (pullback f₁ f₂)) (_hK : AlgebraicSpace.Dqc _ K)
    (p : Pts S') (hp : p ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) (x : Representative S')
    (hx : x.Represents p) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      IsZero (IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      ∀ E : D B S hS (pullback f₁ x.hom), AlgebraicSpace.Dqc _ E →
        IsZero ((IntegralTransform.fibreTransform f₁ f₂ x.hom K).obj E) := by
  obtain ⟨h₁, h₂, h₃⟩ := FourierMukai.BaseChange.isRelPerfOver_and_isZero_fibreTransform_of_notMem
    f₁ f₂ K p
      hp x hx
  exact ⟨h₁, h₂, isZero_baseChangeKernel f₁ f₂ K x (hx ▸ hp),
    fun E _ ↦ h₃ E⟩

end FourierMukai.BaseChange
