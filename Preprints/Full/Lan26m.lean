/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Birational.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.AlgebraicSpace.EtaleLocalRing.Defs
import FourierMukai.AlgebraicSpace.Localization.Defs
import FourierMukai.AlgebraicSpace.OverRat.Defs
import FourierMukai.DirectImageLocalization.Defs
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.FormalFunctionsGeometricStalk
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTopDegree
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSingleCounit
import StacksFrontier.RingTheory.Henselian.HenselizationCompletion
import StacksFrontier.RingTheory.Henselian.StrictHenselization.OfHenselization

/-!
# The numbered results of [Lan26m] proved in the third tier

Each numbered result of [Lan26m] whose tagged declaration needs the modules of `FourierMukaiFull`,
stated against the vocabulary of the `Defs.lean` files it imports and proved by `sorry`: the
challenge of Lake's comparator `comparator/Full/Lan26m.json`, whose solution is
`FourierMukaiTest/Comparator/Full/Lan26m.lean`.  A theorem is named after the label of its result.
The results not stated are listed, with the reason, in `Preprints/Lan26m.todo`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.DirectImageLocalization
open FourierMukai.IntegralTransform FourierMukai.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Definition 2.7** (`def:unit-condition`), second form: the unit `𝒪_X ⟶ Rf_*𝒪_Y` is an
isomorphism if and only if `𝒪_X ⟶ f_*𝒪_Y` is an isomorphism and `R^i f_*𝒪_Y = 0` for `i > 0`. -/
theorem def_unit_condition (f : Y ⟶ X) : IsStructureUnitIso f ↔
    IsIso (structureMap f) ∧ ∀ i : ℕ, 0 < i →
      IsZero (moduleHigherPushforward B S hS f (SheafOfModules.unit _) i) := by
  sorry

/-- **Remark 2.8**: if there is an isomorphism `𝒪_X ≅ Rf_*𝒪_Y`, then the unit is an isomorphism.

Source statement: Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  If
there exists an isomorphism $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ in $D(X)$, then it
need not be the unit of the adjunction between $\mathbf{L}f^\ast$ and $\mathbf{R}f_\ast$.
Nevertheless, the unit is then an isomorphism.

It holds for every morphism of algebraic spaces. -/
theorem remark_2_8 (f : Y ⟶ X) (e : structureObj X ≅ (push f).obj (structureObj Y)) :
    IsStructureUnitIso f := by
  sorry

/-- **Lemma 2.9 (1)** (`lem:basic-r`): for a proper morphism `f : Y ⟶ X` to a Noetherian algebraic
space there is `r ≥ 0` such that `Rf_*` maps the objects of `D_qc(Y)` in degrees `≤ m` to objects of
`D_qc(X)` in degrees `≤ m + r`, for every `m`.

Source statement: There exists an integer $r \geq 0$ such that $\mathbf{R}f_\ast$ maps
$D^{\leq 0}_{\operatorname{qc}}(Y)$ into $D^{\leq r}_{\operatorname{qc}}(X)$.

The printed statement is the case `m = 0`; the others follow by shifting. -/
theorem lem_basic_r (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    ∃ r : ℕ, ∀ E : D B S hS Y, Dqc Y E → ∀ m : ℤ, E.IsLE m →
      Dqc X ((push f).obj E) ∧ ((push f).obj E).IsLE (m + r) := by
  sorry

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), first claim: for a proper morphism `f : Y ⟶ X` to a
Noetherian algebraic space, `Rf_*` maps `D^-_coh(Y)` into `D^-_coh(X)`.  The objects of `D^-_coh`
are the pseudo-coherent ones (Stacks 08IK), and `Rf_*` preserves these by
`FourierMukai.Openness.isPseudoCoherent_push_of_isProper`.

Source statement: The functor $\mathbf{R}f_\ast$ maps $D^-_{\operatorname{coh}}(Y)$ into
$D^-_{\operatorname{coh}}(X)$. -/
theorem lem_basic_coh_bounded_above (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DminusCoh Y ≤ (DminusCoh X).inverseImage (push f) := by
  sorry

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), second claim: for a proper morphism `f : Y ⟶ X` to a
Noetherian algebraic space, `Rf_*` maps `D^b_coh(Y)` into `D^b_coh(X)`.

Source statement: The functor $\mathbf{R}f_\ast$ maps [...] $D^b_{\operatorname{coh}}(Y)$ into
$D^b_{\operatorname{coh}}(X)$. -/
theorem lem_basic_coh_bounded (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DbCoh Y ≤ (DbCoh X).inverseImage (push f) := by
  sorry

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), third claim: `Rf_*` maps objects supported in `|f|⁻¹(T)` to
objects supported in the closed subset `T`.  It holds for every morphism of algebraic spaces.

Source statement: It maps objects supported in $|f|^{-1}(T)$ to objects supported in $T$. -/
theorem lem_basic_coh_supports (f : Y ⟶ X) {T : Set (Pts X)} (hT : IsClosed T) {E : D B S hS Y}
    (hs : supp Y E ⊆ ptsMap f ⁻¹' T) : supp X ((push f).obj E) ⊆ T := by
  sorry

/-- **Lemma 2.9 (2)** (`lem:basic-coh`), last claim: `Rf_*` maps `D^b_{coh,|f|⁻¹(T)}(Y)` into
`D^b_{coh,T}(X)`.

Source statement: In particular, $D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ is mapped into
$D^b_{\operatorname{coh},T}(X)$. -/
theorem lem_basic_coh_bounded_with_supports (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {T : Set (Pts X)} (hT : IsClosed T) :
    DbCohSupported Y (ptsMap f ⁻¹' T) ≤ (DbCohSupported X T).inverseImage (push f) := by
  sorry

/-- **Lemma 2.9 (3)** (`lem:basic-pullback`), first claim: `Lf^*` maps `D^-_coh(X)` into
`D^-_coh(Y)`, for every morphism `f : Y ⟶ X` of Noetherian algebraic spaces.

Source statement: The functor $\mathbf{L}f^\ast$ maps $D^-_{\operatorname{coh}}(X)$ into
$D^-_{\operatorname{coh}}(Y)$. -/
theorem lem_basic_pullback_bounded_above (f : Y ⟶ X) (hY : IsNoetherianSpace Y)
    (hX : IsNoetherianSpace X) :
    DminusCoh X ≤ (DminusCoh Y).inverseImage (pull f) := by
  sorry

/-- **Lemma 2.9 (3)** (`lem:basic-pullback`), second claim: `Lf^*` maps objects supported in `T` to
objects supported in `|f|⁻¹(T)`.  It holds for every morphism of algebraic spaces and every subset
`T`.

Source statement: The functor $\mathbf{L}f^\ast$ maps [...] objects supported in $T$ to objects
supported in $|f|^{-1}(T)$. -/
theorem lem_basic_pullback_supports (f : Y ⟶ X) {T : Set (Pts X)} {E : D B S hS X}
    (hs : supp X E ⊆ T) :
    supp Y ((pull f).obj E) ⊆ ptsMap f ⁻¹' T := by
  sorry

/-- **Lemma 2.9 (4)** (`lem:basic-projection`), the projection formula: for a proper morphism
`f : Y ⟶ X`, `F ∈ D_qc(Y)` and `E ∈ D_qc(X)`, the projection morphism
`Rf_*F ⊗^L E ⟶ Rf_*(F ⊗^L Lf^*E)` is an isomorphism.

Source statement: For $F \in D_{\operatorname{qc}}(Y)$ and $E \in D_{\operatorname{qc}}(X)$, the
projection morphism $\mathbf{R}f_\ast F \otimes^{\mathbf{L}} E \to
\mathbf{R}f_\ast(F \otimes^{\mathbf{L}} \mathbf{L}f^\ast E)$ is an isomorphism. -/
theorem lem_basic_projection (f : Y ⟶ X) (hf : IsProperHom f) {F : D B S hS Y} (hF : Dqc Y F)
    {E : D B S hS X} (hE : Dqc X E) : IsIso (smallEtaleProjectionFormulaMap B S hS f F E) := by
  sorry

/-- **Lemma 2.9 (5)** (`lem:basic-unit`), first claim: let `f : Y ⟶ X` be a proper morphism that
satisfies `𝒪_X ≅ Rf_*𝒪_Y`.  Then the unit `E ⟶ Rf_*Lf^*E` is an isomorphism for every
`E ∈ D_qc(X)`.

Source statement: Suppose that $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.
Then the unit $\eta_E\colon E \to \mathbf{R}f_\ast\mathbf{L}f^\ast E$ is an isomorphism for every
$E \in D_{\operatorname{qc}}(X)$. -/
theorem lem_basic_unit {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f)
    {E : D B S hS X} (hE : Dqc X E) : IsIso ((pullPushAdj f).unit.app E) := by
  sorry

/-- **Lemma 2.9 (5)** (`lem:basic-unit`), second claim: a proper morphism `f : Y ⟶ X` that satisfies
`𝒪_X ≅ Rf_*𝒪_Y` is surjective.

Source statement: Moreover, $f$ is surjective. -/
theorem lem_basic_unit_surjectivity {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f) :
    Function.Surjective (ptsMap f) := by
  sorry

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), first claim: let `f : Y ⟶ X` be a proper morphism to a
Noetherian algebraic space that satisfies `𝒪_X ≅ Rf_*𝒪_Y`, let `E ∈ D^-_coh(Y)`, and let `C` be a
cone of the counit `Lf^*Rf_*E ⟶ E`.  Then `C ∈ D^-_coh(Y)` and `Rf_*C = 0`.

Source statement: Suppose that $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.
Let $B \in D^-_{\operatorname{coh}}(Y)$. Consider a distinguished triangle
$\mathbf{L}f^\ast\mathbf{R}f_\ast B \xrightarrow{\epsilon_B} B \to C_B \to
\mathbf{L}f^\ast\mathbf{R}f_\ast B[1]$. Then $C_B \in D^-_{\operatorname{coh}}(Y)$ and
$\mathbf{R}f_\ast C_B = 0$. -/
theorem lem_basic_factor {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧} (h : IsStructureUnitIso f)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hE : DminusCoh Y E)
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _) :
    DminusCoh Y C ∧ IsZero ((push f).obj C) := by
  sorry

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), supports: if `E` is supported in `|f|⁻¹(T)` for a closed
subset `T ⊆ |X|`, then so is every cone of the counit `Lf^*Rf_*E ⟶ E`.  It holds for every morphism
`f` of algebraic spaces and every `E ∈ D(Y)`.

Source statement: Moreover, if $B$ is supported in $|f|^{-1}(T)$, then so is $C_B$. -/
theorem lem_basic_factor_supports {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _)
    {T : Set (Pts X)} (hT : IsClosed T) (hs : supp Y E ⊆ ptsMap f ⁻¹' T) :
    supp Y C ⊆ ptsMap f ⁻¹' T := by
  sorry

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), last claim: a morphism `α : E ⟶ E'` in `D(Y)` with
`Rf_*α = 0` factors through every cone `E ⟶ C` of the counit `Lf^*Rf_*E ⟶ E`.  It holds for every
morphism `f` of algebraic spaces and every `E ∈ D(Y)`.

Source statement: Furthermore, every morphism $\alpha\colon B \to D$ in $D(Y)$ with
$\mathbf{R}f_\ast(\alpha) = 0$ factors through $B \to C_B$. -/
theorem lem_basic_factor_factorization {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _) {E' : D B S hS Y}
    (α : E ⟶ E') (hα : (push f).map α = 0) : ∃ β : C ⟶ E', p ≫ β = α := by
  sorry

/-- **Lemma A.2** (`lem:appendix-generation-amplitude`), first claim: let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces whose fibres have dimension at most `e`.  Then
`R^j f_* G = 0` for every coherent `𝒪_Y`-module `G` and `j > e`.

Source statement: Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
Suppose that $e \geq 0$ is an integer such that the fiber
$Y \times_X \operatorname{Spec}(\kappa(x))$ is empty or of dimension at most $e$ for every
$x \in |X|$.  Then
$\mathbf{R}^jf_\ast\mathcal{G} = 0$ for every coherent $\mathcal{O}_Y$-module $\mathcal{G}$ and
$j > e$. -/
theorem lem_appendix_generation_amplitude {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {e : ℕ} (he : FibreDimensionLE f hX.2.1 e)
    {G : Space.Modules.{u, u} B S hS Y.1 Y.2} (hG : coh Y G)
    {j : ℕ} (hj : e < j) : IsZero (moduleHigherPushforward B S hS f G j) := by
  sorry

/-- **Lemma A.2** (`lem:appendix-generation-amplitude`), second claim: let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces whose fibres have dimension at most `e`.  Then `Rf_* E` lies
in degrees `≤ m + e` for every `E ∈ D^-_coh(Y)` in degrees `≤ m`.

Source statement: Moreover, $\mathbf{R}f_\ast E \in D^{\leq m+e}(X)$ for every integer $m$ and
$E \in D^-_{\operatorname{coh}}(Y) \cap D^{\leq m}(Y)$. -/
theorem lem_appendix_generation_amplitude_complexes {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {e : ℕ} (he : FibreDimensionLE f hX.2.1 e)
    {E : D B S hS Y} (hE : DminusCoh Y E) {m : ℤ}
    (hm : E.IsLE m) : ((push f).obj E).IsLE (m + e) := by
  sorry

/-! ### Birational morphisms -/

section

variable {f : Y ⟶ X} {V : AlgebraicSpaces B S hS} {a : V ⟶ Y}

/-- **Lemma 8.4 (1), first claim** (`lem:birational-basic-restrict`).  A proper birational morphism
is surjective.

Source statement: Let $h \colon \widetilde{X} \to X$ be a proper birational morphism of Noetherian
algebraic spaces. [...] The morphism $h$ is surjective.

The spaces need not be Noetherian. -/
theorem lem_birational_basic_restrict_surjectivity (h : IsBirationalHom f) (hf : IsProperHom f) :
    Function.Surjective (ptsMap f) := by
  sorry

/-- **Lemma 8.4 (1), second claim** (`lem:birational-basic-restrict`).  The restriction of a proper
birational morphism to an open subspace is proper and birational.

Source statement: For every open subspace $X' \subseteq X$, the restriction
$\widetilde{X} \times_X X' \to X'$ of $h$ is proper and birational. -/
theorem lem_birational_basic_restrict_open_subspaces {X' : AlgebraicSpaces B S hS}
    (h : IsBirationalHom f) (hf : IsProperHom f) (hX : IsNoetherianSpace X) (c : X' ⟶ X)
    (hc : IsOpenImmersion B S hS c.hom) :
    IsProperHom (pullback.snd f c) ∧ IsBirationalHom (pullback.snd f c) := by
  sorry

/-- **Lemma 8.4 (2), first claim** (`lem:birational-basic-integral`).  Let $Y \to X$ be a proper
birational morphism of Noetherian algebraic spaces.  If $X$ is integral and $Y$ is reduced, then $Y$
is integral.

Source statement: Suppose that $X$ is integral and $\widetilde{X}$ is reduced.  Then
$\widetilde{X}$ is integral. -/
theorem lem_birational_basic_integral (h : IsBirationalHom f) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hXi : IsIntegralSpace B S hS X.1)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsReduced T)) :
    IsIntegralSpace B S hS Y.1 := by
  sorry

/-- **Lemma 8.4 (2), second and third claims** (`lem:birational-basic-integral`).  Let $f \colon Y
\to X$ be a birational morphism to a Noetherian algebraic space, let $x$ be a generic point of $|X|$
and $y_0$ one of $|Y|$.  Then $y_0$ is the only point of $|Y|$ which maps to $x$.

Source statement: Suppose that $X$ is integral and $\widetilde{X}$ is reduced. Then [...] $|h|$
maps the generic point of $|\widetilde{X}|$ to the generic point of $|X|$. Moreover, no other
point of $|\widetilde{X}|$ maps to the generic point of $|X|$.

Here $|Y|$ has a generic point because it is irreducible (`irreducibleSpace_pts`) and sober. -/
theorem lem_birational_basic_integral_generic_points (h : IsBirationalHom f)
    (hX : IsNoetherianSpace X) {x : Pts X}
    (hx : IsGenericPoint x Set.univ) {y₀ : Pts Y} (hy₀ : IsGenericPoint y₀ Set.univ) (y : Pts Y) :
    ptsMap f y = x ↔ y = y₀ := by
  sorry

/-- **Lemma 8.4 (3), first claim** (`lem:birational-basic-composite`).  The composite of two
birational morphisms is birational.

Source statement: If $a \colon V \to \widetilde{X}$ is a proper birational morphism of
Noetherian algebraic spaces, then $h \circ a$ is birational.

The morphisms need not be proper, and the spaces need not be Noetherian. -/
theorem lem_birational_basic_composite (ha : IsBirationalHom a)
    (h : IsBirationalHom f) : IsBirationalHom (a ≫ f) := by
  sorry

/-- **Lemma 8.4 (3), second claim** (`lem:birational-basic-composite`).  Let $a \colon V \to Y$ and
$f \colon Y \to X$ be morphisms such that $f$ and $f \circ a$ are birational.  Then $a$ is
birational.

Source statement: [...] if $a_2 \colon V \to X_2$ and $h_2 \colon X_2 \to X$ are proper morphisms
of Noetherian algebraic spaces such that $h_2$ and $h_2 \circ a_2$ are birational, then $a_2$ is
birational.

The morphisms need not be proper, and the spaces need not be Noetherian. -/
theorem lem_birational_basic_composite_cancellation (h : IsBirationalHom f) (hc : IsBirationalHom
    (a ≫ f)) : IsBirationalHom a := by
  sorry

/-- **Lemma 8.4 (4)** (`lem:birational-basic-flat`).  The base change of a proper birational
morphism of Noetherian algebraic spaces along a flat morphism is proper and birational.

Source statement: Let $c \colon X' \to X$ be a flat morphism of Noetherian algebraic spaces.  Then
the projection $\widetilde{X} \times_X X' \to X'$ is proper and birational.

The space $X'$ need not be Noetherian. -/
theorem lem_birational_basic_flat {X' : AlgebraicSpaces B S hS} (h : IsBirationalHom f)
    (hf : IsProperHom f) (hX : IsNoetherianSpace X) (c : X' ⟶ X) (hc : IsFlatHom c) :
    IsProperHom (pullback.snd f c) ∧ IsBirationalHom (pullback.snd f c) := by
  sorry

/-- **Remark 8.3** (`rem:birational-schemes`): a proper morphism of Noetherian schemes is birational
as a morphism of algebraic spaces if and only if it is birational as a morphism of schemes.

Source statement: Let $h\colon \widetilde{X} \to X$ be a proper morphism of Noetherian schemes.
Then $h$ is birational in the sense of \Cref{def:birational-morphism} if, and only if, it is
birational in the sense of
\cite[\href{https://stacks.math.columbia.edu/tag/01RO}{Tag 01RO}]{StacksProject}. -/
theorem rem_birational_schemes {V T : BigFppfOver B S hS} (h : V ⟶ T)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)] :
    IsBirationalHom (schemeSpaceMap h) ↔
      _root_.AlgebraicGeometry.IsBirational ((BigFppfOver.toScheme B S hS).map h) := by
  sorry

end

/-! ### Birational morphisms at the local rings of a scheme -/

section

variable {T : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ Space.yonedaSpace B S hS T) (p : (BigFppfOver.toScheme B S hS).obj T)

/-- **Lemma 8.4 (1), third claim** (`lem:birational-basic-restrict`).  The base change of a proper
birational morphism to a Noetherian scheme along the spectrum of a local ring is proper and
birational.

Source statement: If $X$ is a scheme and $x \in X$, then the projection $\widetilde{X}
\times_X \operatorname{Spec}(\mathcal{O}_{X,x}) \to \operatorname{Spec}(\mathcal{O}_{X,x})$ is
proper and birational. -/
theorem lem_birational_basic_restrict_local_rings {T : BigFppfOver B S hS}
    {Y : AlgebraicSpaces B S hS}
    {f : Y ⟶ Space.yonedaSpace B S hS T} (h : IsBirationalHom f) (hf : IsProperHom f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsProperHom (pullback.snd f (stalkHom T p)) ∧
      IsBirationalHom (pullback.snd f (stalkHom T p)) := by
  sorry

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), reduced algebraic spaces.

Source statement: [...] if $\widetilde{X}$ is reduced [...], then so is $\widetilde{X} \times_X
\operatorname{Spec}(\mathcal{O}_{X,x})$.

The hypotheses that the spaces are Noetherian are not needed. -/
theorem lem_birational_basic_restrict_reduced
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V)) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ IsReduced V) := by
  sorry

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), normal algebraic spaces.

Source statement: [...] if $\widetilde{X}$ is [...] normal [...], then so is $\widetilde{X}
\times_X \operatorname{Spec}(\mathcal{O}_{X,x})$.

The hypotheses that the spaces are Noetherian are not needed. -/
theorem lem_birational_basic_restrict_normal
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsNormal V)) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ IsNormal V) := by
  sorry

/-- **Lemma 8.4 (1), fourth claim** (`lem:birational-basic-restrict`), regular algebraic spaces.

Source statement: [...] if $\widetilde{X}$ is [...] regular[...], then so is $\widetilde{X}
\times_X \operatorname{Spec}(\mathcal{O}_{X,x})$.

The algebraic space $\widetilde{X}$ is locally Noetherian because it is regular; no hypothesis on
$X$ is needed. -/
theorem lem_birational_basic_restrict_regular (h : IsRegularSpace Y) :
    IsRegularSpace (pullback f (stalkHom T p)) := by
  sorry

/-- **Lemma 8.4 (1), fifth claim** (`lem:birational-basic-restrict`).  Let $V \to T$ be a morphism
of schemes and $p$ a point of $T$.  Then $V \times_T \operatorname{Spec}(\mathcal{O}_{T,p})$ is a
scheme and each of its local rings is isomorphic to a local ring of $V$.

Source statement: [...] if $\widetilde{X}$ is a scheme, then every local ring of $\widetilde{X}
\times_X \operatorname{Spec}(\mathcal{O}_{X,x})$ is isomorphic to a local ring of
$\widetilde{X}$. -/
theorem lem_birational_basic_restrict_schemes {V : BigFppfOver B S hS}
    (f : Space.yonedaSpace B S hS V ⟶ Space.yonedaSpace B S hS T) :
    ∃ W : BigFppfOver B S hS, Nonempty (pullback f (stalkHom T p) ≅ Space.yonedaSpace B S hS W) ∧
      ∀ w : (BigFppfOver.toScheme B S hS).obj W, ∃ v : (BigFppfOver.toScheme B S hS).obj V,
        Nonempty (((BigFppfOver.toScheme B S hS).obj W).presheaf.stalk w ≅
          ((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) := by
  sorry

end

/-! ### Morphisms with fibres of dimension at most two -/

section

variable {f : Y ⟶ X}

/-- **Lemma A.3 (1)** (`lem:appendix-generation-acyclic-pullback`): let `f : Y ⟶ X` be a proper
morphism to a Noetherian algebraic space that satisfies `𝒪_X ≅ Rf_*𝒪_Y` and whose fibres have
dimension at most `2`.  Then `R^j f_*(f^*N) = 0` for every coherent `𝒪_X`-module `N` and `j > 0`.

Source statement: Suppose that $\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every
$x \in |X|$. [...] For every coherent $\mathcal{O}_X$-module $\mathcal{N}$, we have
$\mathbf{R}^jf_\ast(f^\ast\mathcal{N}) = 0$ for all $j > 0$. -/
theorem lem_appendix_generation_acyclic_pullback (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    (N : Space.Modules.{u, u} B S hS X.1 X.2) (hN : coh X N) {j : ℕ} (hj : 0 < j) :
    IsZero (moduleHigherPushforward B S hS f ((modulePullback B S hS f).obj N) j) := by
  sorry

/-- **Lemma A.3 (2)** (`lem:appendix-generation-acyclic-cover`): under the same hypotheses, every
coherent `𝒪_Y`-module `F` has a morphism `c : G ⟶ F` from a coherent module `G` with
`R^j f_*G = 0` for `j > 0` such that `f_*(c)` is an isomorphism; and `G` is supported in
`|f|⁻¹(Z)` for every closed subset `Z ⊆ |X|` for which `F` is.

Source statement: Let $\mathcal{F}$ be a coherent $\mathcal{O}_Y$-module.  Then there exist a
coherent $\mathcal{O}_Y$-module $\mathcal{G}$ and a morphism $c\colon \mathcal{G} \to \mathcal{F}$
such that $\mathbf{R}^jf_\ast\mathcal{G} = 0$ for all $j > 0$ and
$f_\ast(c)\colon f_\ast\mathcal{G} \to f_\ast\mathcal{F}$ is an isomorphism.  If $\mathcal{F}$ is
supported in $|f|^{-1}(Z)$ for a closed subset $Z \subseteq |X|$, then so is $\mathcal{G}$.

One module `G` serves all closed subsets `Z`. -/
theorem lem_appendix_generation_acyclic_cover (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    (F : Space.Modules.{u, u} B S hS Y.1 Y.2) (hF : coh Y F) :
    ∃ (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (c : G ⟶ F), coh Y G ∧
      (∀ j : ℕ, 0 < j → IsZero (moduleHigherPushforward B S hS f G j)) ∧
      IsIso ((modulePushforward B S hS f).map c) ∧
      ∀ Z : Set (Pts X), IsClosed Z → supp Y ((singleFunctor _ 0).obj F) ⊆ ptsMap f ⁻¹' Z →
        supp Y ((singleFunctor _ 0).obj G) ⊆ ptsMap f ⁻¹' Z := by
  sorry

/-- **Lemma A.4** (`lem:cd2-surjective`): under the same hypotheses, let `Z ⊆ |X|` be closed,
`M ∈ D^b_{coh,Z}(X)` and `n ∈ ℤ`.  Then there is a morphism `q : Lf^*M ⟶ Q` with
`Q ∈ D^b_{coh,|f|⁻¹(Z)}(Y)` such that `Rf_*(q)` is an isomorphism and the cone of `q` lies in
degrees `≤ n`.

Source statement: Let $Z \subseteq |X|$ be a closed subset.  Pick
$M \in D^b_{\operatorname{coh},Z}(X)$ and an integer $n$.  Then there exist an object
$Q \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$ and a morphism $q\colon \mathbf{L}f^\ast M \to Q$
such that $\mathbf{R}f_\ast(q)$ is an isomorphism and
$\operatorname{cone}(q) \in D^{\leq n}(Y)$. -/
theorem lem_cd2_surjective (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)}
    (hZ : IsClosed Z) {M : D B S hS X} (hM : DbCohSupported X Z M) (n : ℤ) :
    ∃ (Q C : D B S hS Y) (q : (pull f).obj M ⟶ Q) (p : Q ⟶ C)
      (d : C ⟶ ((pull f).obj M)⟦(1 : ℤ)⟧), DbCohSupported Y (ptsMap f ⁻¹' Z) Q ∧
        IsIso ((push f).map q) ∧ Triangle.mk q p d ∈ distTriang _ ∧ C.IsLE n := by
  sorry

/-- **Lemma A.4** (`lem:cd2-surjective`), last claim: under the same hypotheses, every object of
`D^b_{coh,Z}(X)` is isomorphic to `Rf_*Q` for some `Q ∈ D^b_{coh,|f|⁻¹(Z)}(Y)`.

Source statement: In particular, $M \cong \mathbf{R}f_\ast Q$. -/
theorem lem_cd2_surjective_in_particular (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)}
    (hZ : IsClosed Z) {M : D B S hS X} (hM : DbCohSupported X Z M) :
    ∃ Q : D B S hS Y, DbCohSupported Y (ptsMap f ⁻¹' Z) Q ∧ Nonempty (M ≅ (push f).obj Q) := by
  sorry

end

/-! ### The dimension of the fibres -/

section

variable {f : Y ⟶ X}

/-- **Lemma A.6** (`lem:appendix-generation-dimension`): a point of a fibre whose closure has the
largest possible dimension.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  Pick
$x \in |f|(|Y|)$.  Then there exists a point $y \in |Y|$ with $|f|(y) = x$ and
$\dim \overline{\{y\}} = \dim (Y \times_X \operatorname{Spec}(\kappa(x))) +
\dim \overline{\{x\}}$."

The space $Y$ is Noetherian because $f$ is proper and $X$ is Noetherian; the morphism
$\operatorname{Spec}(\kappa(x)) \to X$ is `Openness.residueRepresentative`. -/
theorem lem_appendix_generation_dimension (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : x ∈ Set.range (ptsMap f)) :
    ∃ y : Pts Y, ptsMap f y = x ∧ topologicalKrullDim (closure ({y} : Set (Pts Y))) =
      dimension B S hS (pullback f (Openness.residueRepresentative hX.2.1 x).hom).1
        (pullback f (Openness.residueRepresentative hX.2.1 x).hom).2 +
      topologicalKrullDim (closure ({x} : Set (Pts X))) := by
  sorry

/-- **Corollary A.7** (`cor:appendix-generation-threefold`).  The fibres of a proper birational
morphism of integral Noetherian algebraic spaces have dimension at most $2$ if the source has
dimension at most $3$.

Source statement: Let $f \colon Y \to X$ be a proper birational morphism of integral Noetherian
algebraic spaces.  Suppose that $\dim Y \leq 3$.  Then
$\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$. -/
theorem cor_appendix_generation_threefold (h : IsBirationalHom f) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hXi : IsIntegralSpace B S hS X.1) (hYi : IsIntegralSpace B S hS Y.1)
    (hd : dimension B S hS Y.1 Y.2 ≤ 3) :
    FibreDimensionLE f hX.2.1 2 := by
  sorry

end

/-! ### Verdier quotients and exact functors -/

section

open Functor

variable {C D C' E : Type*} [Category* C] [Category* D] [Category* C'] [Category* E]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Lemma 2.1 (1)** (`lem:preliminaries-verdier-morphism`): a morphism is zero in the Verdier
quotient by a triangulated subcategory `A` if and only if it factors through an object of `A`.

Source statement: A morphism $\varphi$ of $\mathcal{D}$ satisfies $Q(\varphi) = 0$ if, and only
if, $\varphi$ factors through an object of $\mathcal{K}$. -/
theorem lem_preliminaries_verdier_morphism [CategoryTheory.IsTriangulated C] (A : ObjectProperty C)
    [A.IsTriangulated] {M N : C} (φ : M ⟶ N) :
    A.trW.Q.map φ = 0 ↔ ∃ (K : C) (_ : A K) (a : M ⟶ K) (b : K ⟶ N), a ≫ b = φ := by
  sorry

/-- **Lemma 2.1 (2)** (`lem:preliminaries-verdier-object`): an object is zero in the Verdier
quotient by a triangulated subcategory `A` closed under direct summands if and only if it lies in
`A`.

Source statement: Suppose that $\mathcal{K}$ is thick.  Then an object $B \in \mathcal{D}$
satisfies $Q(B) \cong 0$ if, and only if, $B \in \mathcal{K}$. -/
theorem lem_preliminaries_verdier_object [CategoryTheory.IsTriangulated C] (A : ObjectProperty C)
    [A.IsTriangulated] [A.IsStableUnderRetracts] (M : C) : IsZero (A.trW.Q.obj M) ↔ A M := by
  sorry

/-- **Lemma 2.1 (3)** (`lem:preliminaries-verdier-universal`): an exact functor `F` which sends
the objects of `A` to zero factors through the Verdier quotient by `A` by exactly one functor.

Source statement: Let $\Psi\colon \mathcal{D} \to \mathcal{C}$ be an exact functor of triangulated
categories with $\Psi(K) \cong 0$ for all $K \in \mathcal{K}$.  Then $\Psi$ factors uniquely as
$\Psi = \Psi^\prime \circ Q$. -/
theorem lem_preliminaries_verdier_universal {A : ObjectProperty C} (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] (hF : A ≤ F.kernel) : ∃! G : A.trW.Localization ⥤ D, A.trW.Q ⋙ G = F := by
  sorry

/-- **Lemma 2.1 (3)** (`lem:preliminaries-verdier-universal`), uniqueness up to isomorphism: every
functor `G` with `Q ⋙ G ≅ F` is isomorphic to the functor given by `F`, by exactly one isomorphism
compatible with the two composites.

Source statement: Then $\Psi$ factors uniquely as $\Psi = \Psi^\prime \circ Q$. -/
theorem lem_preliminaries_verdier_universal_uniqueness {A : ObjectProperty C} (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] (hF : A ≤ F.kernel) (q : C ⥤ C') [q.IsLocalization A.trW]
    (G : C' ⥤ D) (α : q ⋙ G ≅ F) : ∃! e : G ≅ F.liftVerdierQuotient hF q,
      whiskerLeft q e.hom ≫ (F.liftVerdierQuotientIso hF q).hom = α.hom := by
  sorry

/-- **Lemma 2.1 (3)** (`lem:preliminaries-verdier-universal`), exactness: the functor on the
Verdier quotient given by `F` is exact.

Source statement: Then $\Psi$ factors uniquely as $\Psi = \Psi^\prime \circ Q$ with
$\Psi^\prime\colon \mathcal{D}/\mathcal{K} \to \mathcal{C}$ exact. -/
theorem lem_preliminaries_verdier_universal_exactness [CategoryTheory.IsTriangulated C]
    {A : ObjectProperty C} [A.IsTriangulated] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : A ≤ F.kernel) : (F.liftVerdierQuotient hF A.trW.Q).IsTriangulated := by
  sorry

/-- **Lemma 2.1 (4)** (`lem:preliminaries-verdier-natural`): the natural transformations between
two functors on the Verdier quotient are those between their composites with the quotient functor.

Source statement: Let $F$ and $G$ be functors from $\mathcal{D}/\mathcal{K}$ to a category
$\mathcal{C}$.  Then every natural transformation $F \circ Q \to G \circ Q$ is a natural
transformation $F \to G$. -/
theorem lem_preliminaries_verdier_natural (A : ObjectProperty C) (F G : A.trW.Localization ⥤ E) :
    Function.Bijective (fun τ : F ⟶ G ↦ whiskerLeft A.trW.Q τ) := by
  sorry

/-- **Lemma 2.2 (1)** (`lem:thick-conservative`): an exact functor which sends no nonzero object
to zero reflects isomorphisms.

Source statement: Let $\Psi\colon \mathcal{A} \to \mathcal{S}$ be an exact functor of triangulated
categories. Suppose that $\Psi$ is conservative, i.e. $\Psi(A) \cong 0$ implies $A \cong 0$. Then
[...] The functor $\Psi$ reflects isomorphisms. -/
theorem lem_thick_conservative (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : F.kernel ≤ IsZero) : F.ReflectsIsomorphisms := by
  sorry

/-- **Lemma 2.2 (2)** (`lem:thick-good`): for an exact functor `F` which sends no nonzero object
to zero, the objects from which `F` is surjective on all morphisms form a thick subcategory, and
on these morphisms `F` is bijective.

Source statement: Define $\mathcal{A}_{\textrm{good}}$ to be the class of objects $B$ of
$\mathcal{A}$ such that the map $\operatorname{Hom}_{\mathcal{A}}(B, D) \to
\operatorname{Hom}_{\mathcal{S}}(\Psi B, \Psi D)$ is surjective for every object $D$ of
$\mathcal{A}$.  Then these maps are bijective for $B \in \mathcal{A}_{\textrm{good}}$.  Moreover,
$\mathcal{A}_{\textrm{good}}$ is a thick subcategory. -/
theorem lem_thick_good (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hF : F.kernel ≤ IsZero)
    (P : ObjectProperty C)
    (hP : ∀ M, P M ↔ ∀ N, Function.Surjective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) :
    (∀ M, P M → ∀ N, Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) ∧
      P.IsTriangulated ∧ P.IsStableUnderRetracts := by
  sorry

/-- **Lemma 2.2 (2)** (`lem:thick-good`), the dual claim: for an exact functor `F` which sends no
nonzero object to zero, the objects to which `F` is surjective on all morphisms form a thick
subcategory, and on these morphisms `F` is bijective.

Source statement: Dually, the objects $D$ such that this map is surjective for every $B$ form a
thick subcategory.  For such $D$, these maps are bijective. -/
theorem lem_thick_good_dual (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : F.kernel ≤ IsZero) (P : ObjectProperty C)
    (hP : ∀ N, P N ↔ ∀ M, Function.Surjective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) :
    (∀ N, P N → ∀ M, Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) ∧
      P.IsTriangulated ∧ P.IsStableUnderRetracts := by
  sorry

/-- **Lemma 2.2 (3)** (`lem:thick-full`): a full exact functor which sends no nonzero object to
zero is faithful, and its essential image is a triangulated subcategory.

Source statement: If $\Psi$ is full, then it is faithful and its essential image is a triangulated
subcategory of $\mathcal{S}$. -/
theorem lem_thick_full (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hF : F.kernel ≤ IsZero)
    [F.Full] : F.Faithful ∧ F.essImage.IsTriangulated := by
  sorry

end

/-! ### The functor on the Verdier quotient by the kernel -/

section

variable (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) {T : Set (Pts X)}
  (hT : IsClosed T)

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), first claim: the functor `Φ^T_f` sends
no nonzero object to zero.

Source statement: In the situation of Definition 2.12, $\Phi^T_f$ kills no nonzero object. -/
theorem lem_preliminaries_phi_conservative : (quotientPush f hX hf hT).kernel ≤ IsZero := by
  sorry

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), second claim: the functor `Φ^T_f`
reflects isomorphisms.

Source statement: Hence, it reflects isomorphisms. -/
theorem lem_preliminaries_phi_conservative_isomorphisms :
    (quotientPush f hX hf hT).ReflectsIsomorphisms := by
  sorry

/-- **Lemma 2.13** (`lem:preliminaries-phi-conservative`), third claim: the functor `Φ^T_f` is
fully faithful if it is full.

Source statement: Moreover, if it is full, then it is fully faithful. -/
theorem lem_preliminaries_phi_conservative_full [(quotientPush f hX hf hT).Full] :
    (quotientPush f hX hf hT).Faithful := by
  sorry

/-- **Theorem 1.4** (`thm:intro-cd2`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` whose fibres have dimension at most two.  Then `Φ^T_f` is an
equivalence for every closed subset `T` of `|X|`.  It is Theorem A.5. -/
theorem thm_intro_cd2 (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) :
    (quotientPush f hX hf hT).IsEquivalence := by
  sorry

/-- **Theorem A.5** (`thm:cd2-localization`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces with `𝒪_X ≅ Rf_*𝒪_Y` whose fibres have dimension at most two.  Then the functor
`Φ^T_f : D^b_{coh,|f|⁻¹(T)}(Y)/ker(Rf_*) ⥤ D^b_{coh,T}(X)` is an equivalence for every closed
subset `T` of `|X|`.

Source statement: Suppose that $\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every
$x \in |X|$.  Then $\Phi^Z_f$ is an equivalence for every closed subset $Z \subseteq |X|$.

The space `Y` is Noetherian by the other hypotheses. -/
theorem thm_cd2_localization (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) :
    (quotientPush f hX hf hT).IsEquivalence := by
  sorry

end

/-! ### The derived pullback and truncations -/

section

attribute [-instance] modules_abelian

/-- **Reminder 6.2** (`remind:ascent-truncation`), flat representatives: an object of `D^{≤ m}(X)`
is represented by a complex of flat `𝒪_X`-modules concentrated in degrees at most `m`.

Source statement: The objects of $D^{\leq m}(X)$ are represented by complexes of flat
$\mathcal{O}_X$-modules concentrated in degrees $\leq m$. -/
theorem remind_ascent_truncation (E : D B S hS X) (m : ℤ) (hE : E.IsLE m) :
    ∃ K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ,
      (∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
        (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) ∧
      K.IsStrictlyLE m ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), the termwise computation: on a complex of flat
modules concentrated in degrees at most `m`, the canonical morphism from `Lf^*` to the termwise
pullback is an isomorphism.

Source statement: On a bounded above complex of flat modules, $\mathbf{L}f^\ast$ is computed
termwise. -/
theorem remind_ascent_truncation_termwise (f : Y ⟶ X)
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) (m : ℤ)
    [K.IsStrictlyLE m]
    (hK : ∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) :
    IsIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), the bound: `Lf^*` maps `D^{≤ m}(X)` into `D^{≤
m}(Y)`.

Source statement: As $f^\ast$ is right exact, it follows that $\mathbf{L}f^\ast$ maps $D^{\leq
m}(X)$ into $D^{\leq m}(Y)$. -/
theorem remind_ascent_truncation_bound (f : Y ⟶ X) {E : D B S hS X} {m : ℤ} (hE : E.IsLE m) :
    ((pull f).obj E).IsLE m := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), the top cohomology: the canonical morphism
`H^m(Lf^*E) ⟶ f^*H^m(E)` is an isomorphism for `E` in `D^{≤ m}(X)`.

Source statement: [...] for $E \in D^{\leq m}(X)$, there exist natural isomorphisms
$\mathcal{H}^m(\mathbf{L}f^\ast E) \cong f^\ast\mathcal{H}^m(E)$. -/
theorem remind_ascent_truncation_top_cohomology (f : Y ⟶ X) (E : D B S hS X) (m : ℤ)
    (hE : E.IsLE m) : IsIso (homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE) := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), naturality: the morphism `H^m(Lf^*E) ⟶
f^*H^m(E)` is compatible with the morphisms of `D^{≤ m}(X)`.

Source statement: [...] there exist natural isomorphisms $\mathcal{H}^m(\mathbf{L}f^\ast E) \cong
f^\ast\mathcal{H}^m(E)$. -/
theorem remind_ascent_truncation_naturality (f : Y ⟶ X) {E E' : D B S hS X} (φ : E ⟶ E') (m : ℤ)
    (hE : E.IsLE m) (hE' : E'.IsLE m) :
    (DerivedCategory.homologyFunctor _ m).map ((pull f).map φ) ≫
        homologySmallEtaleDerivedModulePullbackTopDegreeMap f E' m hE' =
      homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE ≫
        (modulePullback B S hS f).map ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) m).map φ) := by
  sorry

/-- **Reminder 6.2** (`remind:ascent-truncation`), adjoint composites: for `g : f^*F ⟶ G`, the
composites `Lf^*F ⟶ f^*F ⟶ G` and `F ⟶ f_*G ⟶ Rf_*G` correspond to each other under the adjunction
of `Lf^*` and `Rf_*`.

Source statement: Then the two composites $\mathbf{L}f^\ast\mathcal{F} \to f^\ast\mathcal{F}
\xrightarrow{g} \mathcal{G}$ and $\mathcal{F} \to f_\ast\mathcal{G} \to
\mathbf{R}f_\ast\mathcal{G}$ correspond to each other under the adjunction between
$\mathbf{L}f^\ast$ and $\mathbf{R}f_\ast$. -/
theorem remind_ascent_truncation_adjoint (f : Y ⟶ X)
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
    (g : (modulePullback B S hS f).obj F ⟶ G) :
    (pullPushAdj f).homEquiv ((DerivedCategory.singleFunctor _ 0).obj F)
        ((DerivedCategory.singleFunctor _ 0).obj G)
        (smallEtaleDerivedToOrdinaryPullbackSingle f F 0 ≫
          (DerivedCategory.singleFunctor _ 0).map g) =
      (DerivedCategory.singleFunctor _ 0).map
          ((modulePullbackAdjunction B S hS f).homEquiv F G g) ≫
        (modulePushforwardSingleToDerived B S hS f).app G := by
  sorry

section FlatBaseChange

variable {X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (1), the first assertion: the base change
morphism `β_E : Lg^* Rf_* E ⟶ Rp_* Lq^* E` is natural in `E ∈ D(Y)`.  The morphism is AxiomMath's
`smallEtaleDerivedModuleBaseChangeMap`, the adjoint of the composite of the comparison
`Lp^* Lg^* ≅ Lq^* Lf^*` and `Lq^*` of the counit of `f`
(`smallEtaleDerivedModuleBaseChangeMap_adjoint`).  No condition on `f` and `g` is needed.

Source statement: "The morphisms $\beta_E$ are natural in $E \in D(Y)$." -/
theorem lem_preliminaries_flat_base_change_iso_naturality (f : Y ⟶ X) (g : X' ⟶ X)
    {E E' : D B S hS Y} (a : E ⟶ E') :
    (pull g).map ((push f).map a) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition E' =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition E ≫
        (push (pullback.snd f g)).map ((pull (pullback.fst f g)).map a) := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (1), the second assertion: if `f` is
quasi-compact and quasi-separated and `f` or `g` is flat, then the base change morphism
`β_E : Lg^* Rf_* E ⟶ Rp_* Lq^* E` is an isomorphism for `E ∈ D_qc(Y)` ([Stacks, Tag 08IR],
AxiomMath's `isIso_smallEtaleDerivedBaseChangeMap_of_isFlat` and
`isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`).

Source statement: "Moreover, $\beta_E$ is an isomorphism for every
$E \in D_{\operatorname{qc}}(Y)$." -/
theorem lem_preliminaries_flat_base_change_iso (f : Y ⟶ X) (g : X' ⟶ X)
    (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) (h : IsFlatHom f ∨ IsFlatHom g) {E : D B S hS Y}
    (hE : Dqc Y E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
      pullback.condition E) := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (2): for the units `η` of `f` and `η'` of
`p`, and the isomorphism `c_M : Lp^* Lg^* M ≅ Lq^* Lf^* M`, the composite of `Lg^*(η_M)` and
`β_{Lf^* M}` is that of `η'_{Lg^* M}` and `Rp_*(c_M)`.  No condition on `f` and `g` is needed.

Source statement: "Denote by $\eta$ and $\eta^\prime$ the units of the adjunctions for $f$ and $p$.
For every $M \in D(X)$, we have \begin{displaymath}
\beta_{\mathbf{L}f^\ast M} \circ \mathbf{L}g^\ast(\eta_M) =
\mathbf{R}p_\ast(c_M) \circ \eta^\prime_{\mathbf{L}g^\ast M}. \end{displaymath}" -/
theorem lem_preliminaries_flat_base_change_unit (f : Y ⟶ X) (g : X' ⟶ X) (M : D B S hS X) :
    (pull g).map ((pullPushAdj f).unit.app M) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition ((pull f).obj M) =
      (pullPushAdj (pullback.snd f g)).unit.app ((pull g).obj M) ≫
        (push (pullback.snd f g)).map
          (((smallEtaleDerivedModulePullbackCompIso B S hS (pullback.snd f g) g).hom ≫
            (smallEtaleDerivedModulePullbackSquareIso B S hS f g (pullback.snd f g)
              (pullback.fst f g) pullback.condition).inv).app M) := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (2), the last assertion: the unit
`𝒪_{X'} ⟶ Rp_* 𝒪_{Y ×_X X'}` is the composite of `Lg^*` of the unit `𝒪_X ⟶ Rf_* 𝒪_Y` with
`β_{𝒪_Y}`, where `Lg^* 𝒪_X` and `Lq^* 𝒪_Y` are identified with the structure sheaves.

Source statement: "In particular, the unit
$\mathcal{O}_{X^\prime} \to \mathbf{R}p_\ast\mathcal{O}_{Y \times_X X^\prime}$ of $p$ is the
composite of $\mathbf{L}g^\ast(\eta_{\mathcal{O}_X})$ with $\beta_{\mathcal{O}_Y}$." -/
theorem lem_preliminaries_flat_base_change_unit_structure_sheaves (f : Y ⟶ X) (g : X' ⟶ X) :
    structureUnit (pullback.snd f g) =
      (pullStructureIso g).inv ≫ (pull g).map (structureUnit f) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition (structureObj Y) ≫
        (push (pullback.snd f g)).map (pullStructureIso (pullback.fst f g)).hom := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (3), the first assertion: the projection
`p : Y ×_X X' ⟶ X'` is a proper morphism of Noetherian algebraic spaces if `f` is proper and `X'` is
Noetherian.  That `X` and `Y` are Noetherian and that `g` is flat is not needed.

Source statement: "Suppose that $f$ is a proper morphism of Noetherian algebraic spaces, $X^\prime$
is a Noetherian algebraic space, and $g$ is flat. Then $p$ is a proper morphism of Noetherian
algebraic spaces." -/
theorem lem_preliminaries_flat_base_change_proper {f : Y ⟶ X} {g : X' ⟶ X} (hf : IsProperHom f)
    (hX' : IsNoetherianSpace X') :
    IsProperHom (pullback.snd f g) ∧ IsNoetherianSpace (pullback f g) := by
  sorry

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (3), the second assertion: if `f` is
proper with `𝒪_X ≅ Rf_* 𝒪_Y` and `g` is flat, then `p : Y ×_X X' ⟶ X'` satisfies
`𝒪_{X'} ≅ Rp_* 𝒪_{Y ×_X X'}`.

Source statement: "Moreover, if $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$,
then $p$ satisfies
$\mathcal{O}_{X^\prime} \cong \mathbf{R}p_\ast\mathcal{O}_{Y \times_X X^\prime}$." -/
theorem lem_preliminaries_flat_base_change_proper_unit {f : Y ⟶ X} {g : X' ⟶ X}
    (h : IsStructureUnitIso f) (hf : IsProperHom f)
    (hg : IsFlatHom g) : IsStructureUnitIso (pullback.snd f g) := by
  sorry

end FlatBaseChange

section StrictHenselization

open IsLocalRing

universe v

/-- **Lemma 2.17** (`lem:sh-completion`), (1), the first two assertions: let `A` be a strict
henselization of a Noetherian local ring `R` with residue field `K`.

Source statement: "The ring $R^{\textrm{sh}}$ is a Noetherian local ring with maximal ideal
$\mathfrak{m}R^{\textrm{sh}}$ and residue field $k^s$. Moreover, $R \to R^{\textrm{sh}}$ is
faithfully flat and $\dim R^{\textrm{sh}} = \dim R$." -/
theorem lem_sh_completion_basic
    {R : Type*} {A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] {K : Type*} [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    IsNoetherianRing A ∧ (maximalIdeal R).map (algebraMap R A) = maximalIdeal A ∧
      (∃ e : K ≃+* ResidueField A, ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
        residue A (algebraMap R A r)) ∧
      (algebraMap R A).FaithfullyFlat ∧ ringKrullDim A = ringKrullDim R := by
  sorry

/-- **Lemma 2.17** (`lem:sh-completion`), (1), the third assertion: let `A` be a strict
henselization of a henselian local ring `R` with residue field `K`. For every finite extension `L`
of the residue field of `R` in `K`, which is separable since `K` is, there is a finite étale local
`R`-algebra `F L` with residue field `L`; for `L ⊆ L'` there is an étale homomorphism `F L ⟶ F L'`
over `R` which induces the inclusion `L ⊆ L'` on the residue fields, functorially; and `A` is the
union of the images of injective homomorphisms `F L ⟶ A` compatible with these. The finite
extensions `L` are a directed set, so that `A` is the filtered colimit of the algebras `F L`. The
ring `R` need not be Noetherian.

Source statement: "If $R$ is henselian, then $R^{\textrm{sh}}$ is the filtered colimit of finite
\'{e}tale local $R$-algebras $R(k^\prime)$ with residue field $k^\prime$ and \'{e}tale transition
maps. This colimit is indexed by the finite separable extensions
$k \subseteq k^\prime \subseteq k^s$." -/
theorem lem_sh_completion_basic_colimit {R K : Type u} {A : Type v} [CommRing R]
    [HenselianLocalRing R] [CommRing A] [IsLocalRing A] [Algebra R A] [Field K]
    [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    ∃ (F : ∀ L, FiniteEtaleLocalResidueLift.{u, u, u} R R K (RingEquiv.refl _) L)
      (map : ∀ {L L'}, L ≤ L' → F L →ₐ[R] F L') (ι : ∀ L, F L →ₐ[R] A),
      (∀ L L' (h : L ≤ L'), (map h).toRingHom.Etale) ∧
      (∀ L L' (h : L ≤ L') a, residue _ (map h a) = FiniteEtaleLocalResidueLift.residueMap
        (F L) (F L') (IntermediateField.inclusion h) (residue _ a)) ∧
      (∀ L, map (le_refl L) = AlgHom.id R (F L)) ∧
      (∀ L₁ L₂ L₃ (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃),
        (map h₂₃).comp (map h₁₂) = map (h₁₂.trans h₂₃)) ∧
      (∀ L L' (h : L ≤ L') a, ι L' (map h a) = ι L a) ∧
      (∀ L, Function.Injective (ι L)) ∧ ∀ x, ∃ L a, ι L a = x := by
  sorry

/-- **Lemma 2.17** (`lem:sh-completion`), (2), the isomorphism: let `A` be a strict henselization of
`R` and `A'` one of the completion of `R`, with respect to the same extension `K` of the residue
field, and let identifications `e` and `e'` of `K` with their residue fields be given. The canonical
homomorphism `ψ : A ⟶ A'`, that is, the only local homomorphism over `R` which is the identity of
`K` on the residue fields, induces an isomorphism of the completions.

Source statement: "The canonical maps induce an isomorphism
$\widehat{R^{\textrm{sh}}} \cong \widehat{(\widehat{R})^{\textrm{sh}}}$. Here the strict
Henselization of $\widehat{R}$ is taken with respect to the same $k \subseteq k^s$."

This is [Stacks, Tag 06LJ].  AxiomMath's
`isNoetherianRing_iff_henselizations_and_completion_properties`, with the same tag, compares the
completion of `R^{sh}` with that of a tensor product; here the isomorphism is the one induced by the
canonical homomorphism, by flatness and the bijection on residue fields. -/
theorem lem_sh_completion_iso
    {R : Type*} {A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] {K : Type*} [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A]
    {A' : Type*} [CommRing A'] [IsLocalRing A']
    [Algebra (AdicCompletion (maximalIdeal R) R) A']
    [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A']
    (hK : ∀ x, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K
      (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) x) =
        algebraMap (ResidueField R) K x)
    (e : K ≃+* ResidueField A) (he : ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
      residue A (algebraMap R A r))
    (e' : K ≃+* ResidueField A')
    (he' : ∀ r, e' (algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K (residue _ r)) =
      residue A' (algebraMap _ A' r)) :
    ∃! ψ : A →+* A', IsLocalHom ψ ∧
      ψ.comp (algebraMap R A) = (algebraMap _ A').comp
        (algebraMap R (AdicCompletion (maximalIdeal R) R)) ∧
      (∀ a, residue A' (ψ a) = e' (e.symm (residue A a))) ∧
      ∃ E : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A',
        ∀ a, E (algebraMap A _ a) = algebraMap A' _ (ψ a) := by
  sorry

/-- **Lemma 2.17** (`lem:sh-completion`), (2), the properties of the completion of the strict
henselization `A` of `R`.

Source statement: "This ring is a complete Noetherian local ring of dimension $\dim R$ with maximal
ideal $\mathfrak{m}\widehat{R^{\textrm{sh}}}$ and residue field $k^s$. Moreover, it is flat over
$R$." -/
theorem lem_sh_completion_iso_properties
    (R : Type*) (A : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] (K : Type*) [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    ∃ _ : IsLocalRing (AdicCompletion (maximalIdeal A) A),
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim R ∧
      (maximalIdeal R).map ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
        (algebraMap R A)) = maximalIdeal (AdicCompletion (maximalIdeal A) A) ∧
      (∃ e : K ≃+* ResidueField (AdicCompletion (maximalIdeal A) A),
        ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
          residue _ (algebraMap A _ (algebraMap R A r))) ∧
      ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp (algebraMap R A)).Flat := by
  sorry

end StrictHenselization

section EtaleLocalRing

open IsLocalRing

universe v w

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the first assertion: let `a : U ⟶ X`
be an étale morphism from a scheme to an algebraic space, `u` a point of `U`, and `x` a geometric
point of `X` over the image of `u`. For every separable closure `k` of `κ(u)`, the étale local ring
`𝒪_{X,x}` is a strict henselization of `𝒪_{U,u}` with residue field `k`, by the canonical
homomorphism, which sends the germ of a section of `𝒪_U` to its germ at `x`.

Source statement: "There exists an isomorphism
$\mathcal{O}_{X,\overline{x}} \cong \mathcal{O}_{U,u}^{\textrm{sh}}$. Here the strict Henselization
is taken with respect to a separable closure $k$ of $\kappa(u)$." -/
theorem lem_preliminaries_etale_local_ring_sh
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the second assertion: in the
situation of `exists_isHenselization_etaleLocalRing`, if `X` is Noetherian, then `𝒪_{X,x}` is a
Noetherian local ring (`instIsLocalRingEtaleLocalRing`) of the dimension of `𝒪_{U,u}`, and its
residue field is isomorphic to `k` over `κ(u)`.  This is Lemma 2.17 (1), that is, Stacks Tags 06LJ
and 06LK.

Source statement: "In particular, $\mathcal{O}_{X,\overline{x}}$ is a Noetherian local ring of
dimension $\dim \mathcal{O}_{U,u}$, and its residue field is isomorphic to $k$." -/
theorem lem_preliminaries_etale_local_ring_sh_dimension
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    (hX : IsNoetherianSpace X) :
    IsNoetherianRing (etaleLocalRing B S hS X.1 x) ∧
      ringKrullDim (etaleLocalRing B S hS X.1 x) =
        ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
      ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
          etaleLocalRing B S hS X.1 x, IsCanonicalStalkHom ha x φ ∧
        ∃ e : k ≃+* ResidueField (etaleLocalRing B S hS X.1 x),
          ∀ r, e (algebraMap _ k (residue _ r)) = residue _ (φ r) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the third assertion: in the
situation of `exists_isHenselization_etaleLocalRing`, the canonical homomorphism `𝒪_{U,u} ⟶ 𝒪_{X,x}`
is local and faithfully flat, and the maximal ideal of `𝒪_{U,u}` generates that of `𝒪_{X,x}`. This
is Lemma 2.17 (1), that is, Stacks Tag 07QM.

Source statement: "Moreover, $\mathcal{O}_{U,u} \to \mathcal{O}_{X,\overline{x}}$ is a faithfully
flat local homomorphism which maps the maximal ideal to a set of generators of the maximal
ideal." -/
theorem lem_preliminaries_etale_local_ring_sh_homomorphism
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) ∧
        φ.FaithfullyFlat ∧ IsLocalHom φ ∧
        (maximalIdeal _).map φ = maximalIdeal (etaleLocalRing B S hS X.1 x) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the fourth assertion: let `X` be an
algebraic space over `ℚ` (`IsOverRat`), `U ⟶ X` a morphism from a scheme and `u` a point of `U`.
Then every separable closure `k` of `κ(u)` is algebraically closed.

Source statement: "If $X$ is over $\mathbb{Q}$, then $k$ is algebraically closed."

It holds for every morphism `U ⟶ X`, étale or not. -/
theorem lem_preliminaries_etale_local_ring_sh_characteristic_zero
    {U : BigFppfOver B S hS} {u : (BigFppfOver.toScheme B S hS).obj U}
    (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    (hX : IsOverRat X) (a : Space.yonedaSpace B S hS U ⟶ X) :
    IsAlgClosed k := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (1), the last assertion: let `X` be a
scheme, that is, let `a : U ⟶ X` be an isomorphism from a scheme, let `u` be a point of `U`, `x` a
geometric point of `X` over `u`, and `k` a separable closure of `κ(u)`. Then `a` is étale, and the
canonical homomorphism `𝒪_{U,u} ⟶ 𝒪_{X,x}` is a strict henselization with residue field `k`; it is
local and faithfully flat, and the maximal ideal of `𝒪_{U,u}` generates that of `𝒪_{X,x}`. If `X` is
Noetherian, then `𝒪_{X,x}` is a Noetherian local ring of the dimension of `𝒪_{U,u}`, with residue
field `k`.

Source statement: "Finally, if $X$ is a scheme, this applies to $U = X$ and $\mathcal{O}_{X,x}$." -/
theorem lem_preliminaries_etale_local_ring_sh_schemes
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [IsIso a]
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) :
    ∃ ha : Space.IsEtale B S hS a.hom,
    (∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) ∧
        φ.FaithfullyFlat ∧ IsLocalHom φ ∧
        (maximalIdeal _).map φ = maximalIdeal (etaleLocalRing B S hS X.1 x)) ∧
    (IsNoetherianSpace X → IsNoetherianRing (etaleLocalRing B S hS X.1 x) ∧
      ringKrullDim (etaleLocalRing B S hS X.1 x) =
        ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
      ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
          etaleLocalRing B S hS X.1 x, IsCanonicalStalkHom ha x φ ∧
        ∃ e : k ≃+* ResidueField (etaleLocalRing B S hS X.1 x),
          ∀ r, e (algebraMap _ k (residue _ r)) = residue _ (φ r)) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2), the morphism `c`: let `a : U ⟶ X` be
an étale morphism from a scheme, `u` a point of `U`, `x` a geometric point of `X` over the image of
`u`, and `k` a separable closure of `κ(u)`. The canonical morphism `c : Spec 𝒪_{X,x} ⟶ X` is the
composite of `Spec 𝒪_{X,x} ⟶ Spec 𝒪_{U,u} ⟶ U` and `a`, where the first morphism is that of the
canonical homomorphism `φ : 𝒪_{U,u} ⟶ 𝒪_{X,x}`, a strict henselization with residue field `k`. The
isomorphism `e` identifies `𝒪_{X,x}` with the ring whose spectrum is the source of `c`, a ring in
the universe of the schemes. In particular `c` does not depend on `U` and `u`.

Source statement: "Denote by $c\colon \operatorname{Spec}(\mathcal{O}_{X,\overline{x}}) \to X$ the
composite of the isomorphism of [(1)] with the morphisms
$$\operatorname{Spec}(\mathcal{O}_{U,u}^{\textrm{sh}}) \to \operatorname{Spec}(\mathcal{O}_{U,u})
\to U \xrightarrow{a} X.$$" -/
theorem lem_preliminaries_etale_local_ring_flat_construction {U : BigFppfOver B S hS}
    {a : Space.yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+* etaleLocalRing B S hS X.1 x)
      (e : etaleLocalRing B S hS X.1 x ≃+* strictHenselizationRing X x)
      (j : strictHenselizationObj X.2 x ⟶ U),
      IsCanonicalStalkHom ha x φ ∧
      (letI := φ.toAlgebra
       IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
        (etaleLocalRing B S hS X.1 x)) ∧
      (BigFppfOver.toScheme B S hS).map j = Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ)) ≫
        ((BigFppfOver.toScheme B S hS).obj U).fromSpecStalk u ∧
      strictHenselizationSpaceHom X x = (ObjectProperty.homMk (yoneda.map j) :
        strictHenselizationSpace X x ⟶ Space.yonedaSpace B S hS U) ≫ a := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2): the canonical morphism
`c : Spec 𝒪_{X,x} ⟶ X` is flat and maps the closed point to the image of the geometric point `x`.

Source statement: "Then $c$ is flat and maps the closed point to $x$." -/
theorem lem_preliminaries_etale_local_ring_flat (x : GeometricPoint B S hS X.1) :
    IsFlatHom (strictHenselizationSpaceHom X x) ∧
      ptsMap (strictHenselizationSpaceHom X x) (strictHenselizationClosedPoint X.2 x) =
        x.image := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (2), for a scheme `T` and a point `p`:
the canonical morphism `Spec 𝒪_{T,p} ⟶ T` is flat and maps the closed point to `p`.

Source statement: "If $X$ is a scheme, the same holds for the canonical morphism
$\operatorname{Spec}(\mathcal{O}_{X,x}) \to X$." -/
theorem lem_preliminaries_etale_local_ring_flat_schemes (T : BigFppfOver B S hS)
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsFlatHom (stalkHom T p) ∧
      ptsMap (stalkHom T p) (stalkClosedPoint p) = (pointsEquivScheme B S hS T).symm p := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (3): let `F` be a quasi-coherent
`𝒪_X`-module, `x` a geometric point of `X` and `c : Spec 𝒪_{X,x} ⟶ X` the canonical morphism. The
sections of `c^*F` over `Spec 𝒪_{X,x}` are the stalk of `F` at `x`: there are an isomorphism of the
ring of functions on `Spec 𝒪_{X,x}` with `𝒪_{X,x}` and an additive isomorphism of the sections with
the stalk which is semilinear along it.

Source statement: "For a quasi-coherent $\mathcal{O}_X$-module $\mathcal{F}$, we have
$\Gamma(\operatorname{Spec}(\mathcal{O}_{X,\overline{x}}), c^\ast\mathcal{F}) \cong
\mathcal{F}_{\overline{x}}$."

For an affine étale neighborhood `Spec B` of `x` and `M = F(Spec B)`, both sides are
`M ⊗_B 𝒪_{X,x}`: the stalk by [Stacks, Tag 05VP]
(`AlgebraicGeometry.Space.geometricModuleStalkTensorEquiv`), the sections because `c` factors
through `Spec B`
(`AlgebraicGeometry.Space.isCartesianOnAffineChartDiagrams_of_isQuasicoherentOnSite`). -/
theorem lem_preliminaries_etale_local_ring_stalk (x : GeometricPoint B S hS X.1)
    (F : Space.Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    ∃ (σ : ((Stacks.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
          (strictHenselizationSpace X x).1 (strictHenselizationSpace X x).2).O)).obj.obj
            (.op (idChart B S hS (strictHenselizationObj X.2 x))) ≃+* etaleLocalRing B S hS X.1 x)
      (e : ((modulePullback B S hS (strictHenselizationSpaceHom X x)).obj F).val.obj
          (.op (idChart B S hS (strictHenselizationObj X.2 x))) ≃+
        geometricModuleStalk B S hS X x F), ∀ r m, e (r • m) = σ r • e m := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (4): let `E` be an object of `D_qc(X)`
and `T` a set of points of `X`, closed or not. The following are equivalent: `E` is supported in
`T`; the stalks of all cohomology sheaves of `E` vanish at every geometric point over a point
outside `T`; they vanish at one geometric point over each such point; the pullback of `E` along the
canonical morphism `Spec 𝒪_{X,x} ⟶ X` is zero for every such geometric point `x`; it is zero for one
geometric point over each such point.

Source statement: "Let $T \subseteq |X|$ be a closed subset and $E \in D_{\operatorname{qc}}(X)$.
Then $E$ is supported in $T$ if, and only if, the following condition holds: for every point
$x^\prime \in |X| \setminus T$ and one, equivalently every, geometric point $\overline{x}^\prime$
lying over $x^\prime$, the stalks $\mathcal{H}^i(E)_{\overline{x}^\prime}$ vanish for all $i$. This
holds if, and only if, for all these $x^\prime$, the pullback of $E$ along the morphism $c$ of [(2)]
for $\overline{x}^\prime$ is zero." -/
theorem lem_preliminaries_etale_local_ring_support
    {E : D B S hS X} (hE : Dqc X E) (T : Set (Pts X)) :
    List.TFAE [supp X E ⊆ T,
      ∀ x : GeometricPoint B S hS X.1, x.image ∉ T → ∀ i : ℤ,
        Limits.IsZero (geometricModuleStalk B S hS X x
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)),
      ∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧ ∀ i : ℤ,
        Limits.IsZero (geometricModuleStalk B S hS X x
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)),
      ∀ x : GeometricPoint B S hS X.1, x.image ∉ T →
        Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E),
      ∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧
        Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E)] := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the isomorphism: let `a : U ⟶ X` be
an étale morphism from a scheme to a Noetherian algebraic space, `u` a point of `U`, `x` a geometric
point of `X` over the image of `u`, and `k` a separable closure of `κ(u)`. The ring `𝒪_{U,u}` is
Noetherian, and the canonical homomorphism `φ : 𝒪_{U,u} ⟶ 𝒪_{X,x}` is a strict henselization with
residue field `k` with the following property. Let `T` be a strict henselization of the
completion of `𝒪_{U,u}` with respect to the same `κ(u) ⊆ k`. Then the completions of `𝒪_{X,x}` and
`T` are isomorphic over `𝒪_{U,u}`.

Source statement: "There exists an isomorphism $\widehat{\mathcal{O}_{X,\overline{x}}} \cong
\widehat{(\widehat{\mathcal{O}_{U,u}})^{\textrm{sh}}}$." -/
theorem lem_preliminaries_etale_local_ring_completion
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image)
    (hX : IsNoetherianSpace X) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x)
      (_ : IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)),
      letI := φ.toAlgebra
      letI R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
      IsCanonicalStalkHom ha x φ ∧ IsHenselization R k (etaleLocalRing B S hS X.1 x) ∧
      ∀ (T : Type w) [CommRing T] [IsLocalRing T] [Algebra (AdicCompletion (maximalIdeal R) R) T]
        [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) k]
        [IsHenselization (AdicCompletion (maximalIdeal R) R) k T],
        (∀ z, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) k
          (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) z) =
            algebraMap (ResidueField R) k z) →
        ∃ E : AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
            (etaleLocalRing B S hS X.1 x) ≃+* AdicCompletion (maximalIdeal T) T,
          ∀ r : R, E (algebraMap _ _ (φ r)) =
            algebraMap T _
              (algebraMap _ T (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the second and third assertions: in
the situation of `exists_adicCompletion_etaleLocalRing_ringEquiv`, the completion of `𝒪_{X,x}` is a
complete Noetherian local ring of the dimension of `𝒪_{U,u}` with residue field `k`, and the
canonical homomorphism from `𝒪_{U,u}` is flat and local, and the maximal ideal of `𝒪_{U,u}`
generates that of the completion.

Source statement: "This ring is a complete Noetherian local ring of dimension $\dim
\mathcal{O}_{U,u}$, and its residue field is a separable closure of $\kappa(u)$. Moreover, the
canonical homomorphism $\mathcal{O}_{U,u} \to \widehat{\mathcal{O}_{X,\overline{x}}}$ is a flat
local homomorphism which maps the maximal ideal to a set of generators of the maximal ideal." -/
theorem lem_preliminaries_etale_local_ring_completion_properties
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image)
    (hX : IsNoetherianSpace X) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x)
      (_ : IsLocalRing (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
        (etaleLocalRing B S hS X.1 x))),
      letI := φ.toAlgebra
      letI R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
      letI A := etaleLocalRing B S hS X.1 x
      letI c := (algebraMap A (AdicCompletion (maximalIdeal A) A)).comp φ
      IsCanonicalStalkHom ha x φ ∧ IsHenselization R k A ∧
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim R ∧
      (∃ e : k ≃+* ResidueField (AdicCompletion (maximalIdeal A) A),
        ∀ r, e (algebraMap (ResidueField R) k (residue R r)) = residue _ (c r)) ∧
      c.Flat ∧ IsLocalHom c ∧
      (maximalIdeal R).map c = maximalIdeal (AdicCompletion (maximalIdeal A) A) := by
  sorry

/-- **Lemma 2.18** (`lem:preliminaries-etale-local-ring`), (5), the last assertion: the completions
of the étale local rings of an algebraic space at two geometric points over the same point are
isomorphic.  The space need not be Noetherian.

Source statement: "This ring depends only on $x$ up to isomorphism." -/
theorem lem_preliminaries_etale_local_ring_completion_uniqueness
    {x x' : GeometricPoint B S hS X.1} (h : x.image = x'.image) :
    Nonempty (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
      (etaleLocalRing B S hS X.1 x) ≃+*
        AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x'))
          (etaleLocalRing B S hS X.1 x')) := by
  sorry

end EtaleLocalRing

end

end

end Lan26m
