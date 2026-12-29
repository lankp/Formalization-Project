/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Defs
import TopicsForDerivedCategoriesInGeometry.Perfectness.Defs
import TopicsForDerivedCategoriesInGeometry.Reflexivity.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TriangulatedCategories.WeakApproximability.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
import SchemeTheory.MorphismsOfSchemes.Proper.Projective
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedClassicalGenerator
import SchemeTheory.PropertiesOfSchemes.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineLineDirectImageFree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangeMap
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSubmodulePushforward
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedQuasicoherentDerived
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import SchemeTheory.Varieties.Curve.Defs
import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct

/-!
# The numbered results of [GL26] proved in the third tier

Each numbered result of [GL26] whose tagged declaration needs the modules of
`DerivedCategoriesAndAlgebraicGeometryFull`,
stated against the vocabulary of the `Defs.lean` files it imports and proved by `sorry`: the
challenge of Lake's comparator `comparator/Full/GL26.json`, whose solution is
`test/Comparator/Full/GL26.lean`.  A theorem is named after the label of its result.
The results not stated are listed, with the reason, in `Preprints/GL26.todo`.

## Implementation notes

* The base algebraic space, `S` in [GL26], is `S'` here; `S` is the base scheme of the site.
* The hypothesis that `Y₁` and `Y₂` are Noetherian is left out where they are proper over a
  Noetherian `S'`, because it follows.
* In Section 10 the morphism `t : T ⟶ S'` of Setup 2.20 has a Noetherian source, as there.
* A statement with "resp." is the conjunction of its two readings.
* "Of finite tor-dimension" is the notion of Remark 4.2 (4), `HasGlobalFiniteTorDimension`.
* `𝐑𝓗om(E, -)` in Lemmas 2.11, 3.4, 3.6 and Proposition 3.12 is any right adjoint of `- ⊗^L E` on
  `D_qc(X)`, as in Lemma 2.11 of [GL26]; `R𝓗om` is the internal Hom of `D(X)`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

section Schemes

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.WeakApproximability
open DCAG.Duality DCAG.Duality.SupportedClassicalGenerator

universe w u

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]

section LocallySmall

attribute [local instance] SheafOfModules.hasDerivedCategory
  AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

attribute [local instance 10000] DCAG.Duality.Coherator.isTriangulated_quasiCoherentProp in
/-- **Example 2.2**, first claims: for a quasi-compact quasi-separated scheme `X`, `D_qc(X)` has
small direct sums, its compact objects are the perfect ones, and `Perf(X)` has a classical
generator: a perfect object `P`, compact and a generator of `D_qc(X)`, whose thick envelope is the
subcategory of the compact objects. `D(X)` is taken in AxiomMath's locally small model.

Source statement: Let $X$ be a quasi-compact quasi-separated scheme. Then
$D_{\operatorname{qc}}(X)^c=\operatorname{Perf}(X)$, and moreover, $\operatorname{Perf}(X)$ admits a
classical generator. See [BvdB03, Theorem 3.1.1]. -/
theorem example_2_2 :
    HasCoproducts.{u} (quasiCoherentDerivedCategory X) ∧
      (∃ P : quasiCoherentDerivedCategory X,
        RingedSpace.IsPerfect (X := X.toRingedSpace) P.obj ∧
          IsCompactObject.{u} P ∧ IsZeroDetecting P ∧
          (ObjectProperty.singleton P).triangEnvelope =
            IsCompactObject.{u} (C := quasiCoherentDerivedCategory X)) ∧
      ∀ E : quasiCoherentDerivedCategory X, IsCompactObject.{u} E ↔
        RingedSpace.IsPerfect (X := X.toRingedSpace) E.obj := by
  sorry

end LocallySmall

/-- **Example 2.2**, with supports: let `X` be a quasi-compact quasi-separated scheme and `Z ⊆ X`
closed with quasi-compact complement.  Then `D_{qc,Z}(X)` has small direct sums and is generated by
a single compact object `P`; its compact objects are the perfect ones, and the thick envelope of `P`
is the subcategory of the compact objects, so that `P` is a classical generator of
`Perf(X) ∩ D_{qc,Z}(X)`.  `D(X)` is taken in any model.

Source statement: More generally, let $Z\subseteq X$ be closed with quasi-compact complement. By
[Rou08, Theorem 6.8], $D_{\operatorname{qc},Z}(X)$ is compactly generated by a single object. Hence,
$\operatorname{Perf}(X)\cap D_{\operatorname{qc},Z}(X)$ admits a classical generator. -/
theorem example_2_2_supported [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    (Z : Set X) (hZ : IsClosed Z) (hZc : _root_.IsCompact Zᶜ) :
    HasCoproducts.{u} (QuasiCoherentSupportedDerivedCategory X Z) ∧
      (∃ P : QuasiCoherentSupportedDerivedCategory X Z,
        perfectSupported X Z P ∧ IsCompactObject.{u} P ∧ IsZeroDetecting P ∧
          (ObjectProperty.singleton P).triangEnvelope =
            IsCompactObject.{u} (C := QuasiCoherentSupportedDerivedCategory X Z)) ∧
      ∀ E : QuasiCoherentSupportedDerivedCategory X Z,
        IsCompactObject.{u} E ↔ perfectSupported X Z E := by
  sorry

end Schemes

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic DCAG.Openness DCAG.RelativelyPerfect
open DCAG.Duality
open DCAG.WeakApproximability (IsZeroDetecting Recollement)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The introduction -/

section Kernels

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Theorem 1.2** (`thm:fm_locus`): let `f₁`, `f₂` be proper flat morphisms to a Noetherian
algebraic space `S'`, and $K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  Then `FM(K)` is an open
subset of `|S'|`, and $|t|^{-1}(\mathrm{FM}(K)) = \mathrm{FM}(\mathbf{L}(t')^*K)$ for every morphism
`t : T ⟶ S'` of algebraic spaces.  If `K` is relatively perfect over `Y₁` and `Y₂`, the same holds
for `fm(K)`.

Source statement: Consider proper flat morphisms $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ of
Noetherian algebraic spaces.  Let $K\in D_{\operatorname{coh}}^b(Y_1 \times_{S}  Y_2 )$.  Then:
(1) $\operatorname{FM}(K)$ is an open subset of $|S|$ (2) $\operatorname{FM}(K)$ commutes with
arbitrary base change.  If $K$ is relatively perfect over both $Y_i$, then a similar statement holds
for $\operatorname{fm}(K)$.  [...]  The base change assertion means that for every morphism
$t\colon T\to S$ of  algebraic spaces, with induced map $t^\prime$ on the product,
$t^{-1}(\operatorname{FM}(K))=\operatorname{FM}(\mathbf{L}(t^\prime)^\ast K)$. -/
theorem thm_fm_locus (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : DbCoh _ K) :
    (IsOpen (FMLocus f₁ f₂ K) ∧
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
          ptsMap t ⁻¹' FMLocus f₁ f₂ K =
            FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
              (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      (IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
        IsOpen (fmLocus f₁ f₂ K) ∧
          ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'),
            ptsMap t ⁻¹' fmLocus f₁ f₂ K =
              fmLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)) := by
  sorry

end Kernels

/-- **Theorem 1.3** (`thm:stacky_all_coincide`): let `f : Y ⟶ X` be a proper morphism of Noetherian
algebraic spaces and $E \in D_{\mathrm{qc}}(Y)$ pseudo-coherent.  The following are equivalent: `E`
is `f`-perfect; $E \otimes^{\mathbf{L}} \mathbf{L}f^*A$ lies in $D^b_{\mathrm{coh}}(Y)$ for all `A`
in $D^b_{\mathrm{coh}}(X)$; `E` is `f`-quasi-perfect.

Source statement: Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces.  For any
$E\in D_{\operatorname{qc}}(Y)$ pseudocoherent, the following are equivalent: (1) $E$ is $f$-perfect
(2) $E\otimes^{\mathbf{L}}\mathbf{L}f^\ast A\in D^b_{\operatorname{coh}}(Y)$ for all
$A\in D^b_{\operatorname{coh}}(X)$ (3) $E$ is $f$-quasi-perfect. -/
theorem thm_stacky_all_coincide {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (E : D B S hS Y) (hE : Dqc Y E) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E) :
    List.TFAE
      [DCAG.RelativelyPerfect.IsRelativelyPerfect f E,
        ∀ A : D B S hS X, DbCoh X A → DbCoh Y (tensorObj E ((pull f).obj A)),
        IsQuasiPerfect f E] := by
  sorry

section Transforms

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Corollary 1.4** (`cor:preservation`): let `f₁`, `f₂` be proper morphisms to a Noetherian
algebraic space `S'`, `p₁`, `p₂` the projections of $Y_1 \times_{S'} Y_2$, and
$E \in D^-_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  Then `E` is `p₁`-perfect if and only if `Φ_E` maps
$D^b_{\mathrm{coh}}(Y_1)$ into $D^b_{\mathrm{coh}}(Y_2)$, and `p₂`-perfect if and only if `Φ_E` maps
`Perf(Y₁)` into `Perf(Y₂)`.

Source statement: Let $S$ be a Noetherian algebraic space.  Consider proper morphisms of algebraic
spaces $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$.  Denote by
$p_i\colon Y_1 \times_{S} Y_2 \to Y_i$ the natural projections.  For any
$E\in D^-_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$, the following are equivalent: (1) $E$ is
$p_1$-perfect (resp.\ $p_2$-perfect)
(2) $\Phi_E (D^b_{\operatorname{coh}}(Y_1))\subseteq D^b_{\operatorname{coh}}(Y_2)$ (resp.\
$\Phi_E (\operatorname{Perf}(Y_1))\subseteq \operatorname{Perf}(Y_2)$). -/
theorem cor_preservation (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (E : D B S hS (Limits.pullback f₁ f₂)) (hE : DminusCoh _ E) :
    (DCAG.RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A)) ∧
      (DCAG.RelativelyPerfect.IsRelativelyPerfect (pullback.snd f₁ f₂) E ↔
        ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A)) := by
  sorry

/-- **Theorem 1.5** (`introthm:base_change`): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'`, and $K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  The following
are equivalent: `K` is relatively perfect over `Y₁`; $\mathbf{L}(t')^*K$ is relatively perfect over
$Y_1 \times_{S'} T$ for every morphism `t : T ⟶ S'` with `T` Noetherian; every closed point of
`|S'|` has a representative `t` for which $\mathbf{L}(t')^*K$ is relatively perfect over
$Y_1 \times_{S'} \mathrm{Spec}(k)$; there is a faithfully flat morphism `t : T ⟶ S'` with `T`
Noetherian for which $\mathbf{L}(t')^*K$ is relatively perfect over $Y_1 \times_{S'} T$.  The same
holds for `Y₂` in place of `Y₁`.

Source statement: Let $f_i\colon Y_i \to S$ be proper flat morphisms of Noetherian algebraic spaces.
For any $K\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$, the following are equivalent: (1) $K$ is
relatively perfect over $Y_1$ (2) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over
$Y_1\times_S T$ for every morphism $t\colon T\to S$ of Noetherian algebraic spaces.  (3) for every
closed point $p\in |S|$ there exists a representative $t\colon \operatorname{Spec}(k)\to S$ of $p$
such that $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over
$Y_1\times_S \operatorname{Spec}(k)$ (4) there exists a faithfully flat morphism $T\to S$ of
Noetherian algebraic spaces such that the derived pullback of $K$ to $Y_1\times_S Y_2\times_S T$ is
relatively perfect over $Y_1\times_S T$.  The analogous statement holds for $Y_2$ in place of
$Y_1$. -/
theorem introthm_base_change (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    List.TFAE
      [IsRelPerfOverFst f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)] ∧
    List.TFAE
      [IsRelPerfOverSnd f₁ f₂ K,
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
        ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
          IsSurjective B S hS t.hom ∧
          IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)] := by
  sorry

/-- **Theorem 1.6** (`introthm:descent_ascent`): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'`, and let $K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$ be
relatively perfect over `Y₁` and `Y₂`.  The following are equivalent: `Φ_K` is fully faithful on
$D^b_{\mathrm{coh}}$; $\Phi_{\mathbf{L}(t')^*K}$ is fully faithful on $D^b_{\mathrm{coh}}$ for every
`t : Spec k ⟶ S'` of finite type that represents a closed point; every closed point of `|S'|` has a
representative `t` for which $\Phi_{\mathbf{L}(t')^*K}$ is fully faithful on $D^b_{\mathrm{coh}}$.
The same holds with "an equivalence" in place of "fully faithful".

Source statement: Let $S$ be a Noetherian algebraic space.  Consider proper flat morphisms of
algebraic spaces $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$.  Suppose
$K\in D^b_{\operatorname{coh}}(Y_1 \times_{S}  Y_2 )$ is relatively perfect over each $Y_i$.  Then
the following are equivalent: (1) $\Phi_{K}$ is fully faithful (resp.\ an equivalence) on
$D^b_{\operatorname{coh}}$ (2) $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp.\ an
equivalence) on $D^b_{\operatorname{coh}}$ for every $t\colon \operatorname{Spec}(k)\to S$ of finite
type that represents any closed point $p\in |S|$ (3) for any closed point $p\in |S|$ there exists a
representative $t\colon \operatorname{Spec}(k)\to S$ of $p$ such that
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp.\ an equivalence) on
$D^b_{\operatorname{coh}}$. -/
theorem introthm_descent_ascent (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
    (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] ∧
    List.TFAE
      [IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] := by
  sorry

end Transforms

/-- **Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`): for an elliptic `X`-fibration
`f : Y ⟶ X`, the integral transform whose kernel is the ideal sheaf of the diagonal
$\Delta_f\colon Y \to Y \times_X Y$ restricts to an autoequivalence of $D^b_{\mathrm{coh}}(Y)$.

Source statement: Let $f\colon Y \to X$ be an elliptic $X$-fibration.  Then
$\Phi_{\mathcal{I}_{\Delta_f}}$ induces an autoequivalence of $D^b_{\operatorname{coh}}(Y)$ where
$\mathcal{I}_{\Delta_f}$ is the ideal sheaf of the diagonal $\Delta_f\colon Y \to Y \times_X Y$. -/
theorem thm_elliptic_fibration_autoequivalence {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEllipticFibration f) :
    IsEquivalenceOn (DbCoh Y) (DbCoh Y) (transformOver f f (idealSheaf f)) := by
  sorry

section GenericFibre

attribute [local instance] pointTopology

section

variable {S : Scheme.{u}} [IsIntegral S] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of (S.residueField (genericPoint S)))) [Smooth c] [IsProper c]
  [GeometricallyConnected c]

/-- **Example 1.8** (`ex:generic_elliptic_fibration`): let `S` be a quasi-compact regular integral
scheme of dimension one with generic point `η`, and `C` a smooth proper geometrically connected
curve of genus one over `κ(η)`.  There is a proper flat morphism `f : Y ⟶ S` from a scheme of
dimension two with generic fibre `C`.  For every site containing `S`, the fibre at
`η` of the transform with kernel the ideal sheaf of the diagonal of `f` is an autoequivalence of
`D_qc` and of $D^b_{\mathrm{coh}}$, and the Fourier–Mukai locus of this kernel is an open subset of
`|S|` that contains `η` and all but finitely many closed points.

Source statement: Let $S$ be a quasi-compact regular scheme of Krull dimension one with generic
point $\eta$.  For any geometrically connected elliptic curve $C$ over $\kappa(\eta)$, there exists
a proper flat morphism $f\colon Y \to S$ from a scheme of Krull dimension two satisfying
$Y\times_S \operatorname{Spec}(\kappa(\eta))\cong C$ [...].  Denote by $\mathcal{I}_{\Delta_f}$ the
ideal sheaf of the diagonal $\Delta_f\colon Y \to Y\times_S Y$.  By [...], the fiber of
$\Phi_{\mathcal{I}_{\Delta_f}}$ at $\eta$ induces an autoequivalence.  Hence, by [Theorem 1.2],
$\operatorname{FM}(\mathcal{I}_{\Delta_f})$ is an open subset of $|S|$ containing $\eta$, and so it
contains all but finitely many closed points of $S$. -/
theorem ex_generic_elliptic_fibration [CompactSpace S] (hreg : AlgebraicGeometry.IsRegular S)
    (hdS : topologicalKrullDim S = 1) (hdC : topologicalKrullDim C = 1) (hg : genus c = 1) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ S) (q : C ⟶ Y) (_ : IsProper f), Flat f ∧
      topologicalKrullDim Y = 2 ∧ IsPullback q c f (S.fromSpecResidueField (genericPoint S)) ∧
      ∀ (B : BigFppfSite.{u}) (hBS : B.Contains S),
        haveI hBY : B.Contains Y := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hBS
        let X : BigFppfOver B S hBS := Over.mk (𝟙 (B.obj hBS))
        let F : schemeSpace (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj hBS) : BigFppfOver B S hBS) ⟶
          schemeSpace X := schemeSpaceMap (Over.homMk ⟨f⟩ (Category.comp_id _))
        let η : Pts (schemeSpace X) := (schemePointsHomeomorph B S hBS X).symm (genericPoint S)
        (∀ x : Representative (schemeSpace X), x.Represents η →
          IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform F F x.hom
            (idealSheaf F)) ∧
            IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform F F
              x.hom (idealSheaf F))) ∧
          IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
            {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  sorry

/-- **Example 1.8** (`ex:generic_elliptic_fibration`), the locus: the assertions on the transform
hold for every proper flat morphism `f : Y ⟶ S` of schemes with generic fibre `C`, where `S` is an
integral Noetherian scheme of dimension at most one.

Source statement: By [Theorem 1.7, Proposition 11.4], the fiber of
$\Phi_{\mathcal{I}_{\Delta_f}}$ at $\eta$ induces an autoequivalence.  Hence, by [Theorem 1.2],
$\operatorname{FM}(\mathcal{I}_{\Delta_f})$ is an open subset of $|S|$ containing $\eta$, and so it
contains all but finitely many closed points of $S$. -/
theorem ex_generic_elliptic_fibration_locus [IsNoetherian S] (hdS : topologicalKrullDim S ≤ 1)
    (hdC : topologicalKrullDim C = 1) (hg : genus c = 1) {Y : Scheme.{u}} (f : Y ⟶ S) [IsProper f]
    [Flat f] {q : C ⟶ Y} (sq : IsPullback q c f (S.fromSpecResidueField (genericPoint S)))
    {B : BigFppfSite.{u}} (hBS : B.Contains S) :
    haveI hBY : B.Contains Y := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hBS
    let X : BigFppfOver B S hBS := Over.mk (𝟙 (B.obj hBS))
    let F : schemeSpace (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj hBS) : BigFppfOver B S hBS) ⟶
      schemeSpace X := schemeSpaceMap (Over.homMk ⟨f⟩ (Category.comp_id _))
    let η : Pts (schemeSpace X) := (schemePointsHomeomorph B S hBS X).symm (genericPoint S)
    (∀ x : Representative (schemeSpace X), x.Represents η →
      IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform F F x.hom
        (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform F F x.hom
          (idealSheaf F))) ∧
      IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
        {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  sorry

end

/-- **Example 1.8** (`ex:generic_elliptic_fibration`), the integers: let `f : Y ⟶ Spec ℤ` be a
proper flat morphism whose fibre over the generic point `η` is a smooth proper geometrically
connected curve of genus one over `κ(η)`.  For all but finitely many prime numbers `ℓ`, the fibre of
the transform with kernel the ideal sheaf of the diagonal at every point `Spec k ⟶ Spec ℤ`, `k` a
field of characteristic `ℓ`, is an autoequivalence of `D_qc` and of $D^b_{\mathrm{coh}}$.

Source statement: For instance, if $S=\operatorname{Spec}(\mathbb{Z})$, then the fiber of
$\Phi_{\mathcal{I}_{\Delta_f}}$ is an autoequivalence for all but finitely many reductions modulo
primes. -/
theorem ex_generic_elliptic_fibration_integers {η : (⊤_ Scheme.{u} : Scheme.{u})}
    (hη : IsGenericPoint η ⊤) {C : Scheme.{u}}
    (c : C ⟶ Spec (.of ((⊤_ Scheme.{u}).residueField η))) [Smooth c] [IsProper c]
    [GeometricallyConnected c] (hdC : topologicalKrullDim C = 1) (hg : genus c = 1)
    {Y : Scheme.{u}} (f : Y ⟶ ⊤_ Scheme.{u}) [IsProper f] [Flat f] {q : C ⟶ Y}
    (sq : IsPullback q c f ((⊤_ Scheme.{u}).fromSpecResidueField η))
    {B : BigFppfSite.{u}} :
    haveI hBY : B.Contains Y := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f
      B.contains_terminal
    let X : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
      Over.mk (𝟙 (B.obj B.contains_terminal))
    let F : schemeSpace (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj B.contains_terminal) :
      BigFppfOver B _ B.contains_terminal) ⟶
      schemeSpace X := schemeSpaceMap (Over.homMk ⟨f⟩ (Category.comp_id _))
    {ℓ : ℕ | ℓ.Prime ∧ ¬ ∀ x : Representative (schemeSpace X), CharP x.carrier ℓ →
      IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform F F x.hom
        (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _)
          (DCAG.IntegralTransform.fibreTransform F F x.hom (idealSheaf F))}.Finite := by
  sorry

end GenericFibre

/-! ### Section 2 -/

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Example 2.1** (`ex:regular_ring`), the first claim: for a regular ring `R`, the thick
subcategory of $D(\mathcal{O}_X)$ generated by the structure sheaf of $X = \operatorname{Spec}(R)$
is $D^b_{\mathrm{coh}}(X)$.  Here `X` is the algebraic space represented by an affine scheme `T` of
the site, and `R` is its ring of global sections.

Source statement: Let $X=\operatorname{Spec}(R)$ where $R$ is a regular ring.  Then
$\langle \mathcal{O}_X \rangle = D^b_{\operatorname{coh}}(X)$. -/
theorem ex_regular_ring (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsRegularRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] :
    (ObjectProperty.singleton
        (IntegralTransform.structureObj (AlgebraicGeometry.yonedaSpace B S hS T))).triangEnvelope =
      DbCoh (AlgebraicGeometry.yonedaSpace B S hS T) := by
  sorry

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Example 2.1** (`ex:regular_ring`), the second claim: let `X` be the algebraic space
represented by an affine Noetherian scheme `T` of the site and `P` a perfect object with
$\operatorname{Supp}(P) = Z$.  An object lies in the thick subcategory generated by `P` if and only
if it is perfect and lies in $D^b_{\mathrm{coh},Z}(X)$, that is, in $D^b_{\mathrm{coh}}(X)$ with
support in `Z`.  That `Z` is closed is not assumed: $Z = \operatorname{Supp}(P)$ is closed because
`P` is perfect.

Source statement: More generally, let $X$ be an affine Noetherian scheme and $Z\subseteq X$ be
closed.  If $P\in \operatorname{Perf}(X)$ satisfies $\operatorname{Supp}(P)=Z$, then
$\langle P \rangle = \operatorname{Perf}(X)\cap D^b_{\operatorname{coh},Z}(X)$. -/
theorem ex_regular_ring_supported (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]
    {Z : Set (Pts (AlgebraicGeometry.yonedaSpace B S hS T))}
    (P : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)) (hP : Perf _ P) (hPZ : supp _ P = Z)
    (E : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)) :
    (ObjectProperty.singleton P).triangEnvelope E ↔ Perf _ E ∧ DbCoh _ E ∧ supp _ E ⊆ Z := by
  sorry

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Remark 2.6** (`rmk:equivalences_induced`): let `Y₁`, `Y₂` be Noetherian algebraic spaces and
$\Phi \colon D_{\mathrm{qc}}(Y_1) \to D_{\mathrm{qc}}(Y_2)$ an exact functor that preserves small
coproducts.  The following are equivalent: `Φ` is an equivalence; it restricts to an equivalence on
$D^-_{\mathrm{coh}}$; on $D^b_{\mathrm{coh}}$; on `Perf`.

$D_{\mathrm{qc}}(Y_i)$ is triangulated as a subcategory of $D(\mathcal{O}_{Y_i})$ (Stacks 06UQ),
by the instance `Dqc_isTriangulated`.

Source statement: For $i=1,2$, let $Y_i$ be Noetherian algebraic spaces.  [...]  Let $\Phi\colon
D_{\operatorname{qc}}(Y_1)\to D_{\operatorname{qc}}(Y_2)$ be an exact functor that preserves
coproducts.  The following are equivalent: (1) $\Phi$ is an equivalence (2) $\Phi$ restricts to an
equivalence on $D^-_{\operatorname{coh}}$ (3) $\Phi$ restricts to an equivalence on
$D^b_{\operatorname{coh}}$ (4) $\Phi$ restricts to an equivalence on $\operatorname{Perf}$. -/
theorem rmk_equivalences_induced {Y₁ Y₂ : AlgebraicSpaces B S hS} (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂)
    (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) Φ) :
    List.TFAE
      [Φ.IsEquivalence,
        IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ DminusCoh Y₁ A.obj)
          (fun A : (Dqc Y₂).FullSubcategory ↦ DminusCoh Y₂ A.obj) Φ,
        IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ DbCoh Y₁ A.obj)
          (fun A : (Dqc Y₂).FullSubcategory ↦ DbCoh Y₂ A.obj) Φ,
        IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ Perf Y₁ A.obj)
          (fun A : (Dqc Y₂).FullSubcategory ↦ Perf Y₂ A.obj) Φ] := by
  sorry

/-- **Remark 2.7** (`rem:rel_perfect_is_free`): let `f₁`, `f₂` be proper morphisms to a Noetherian
algebraic space `S'`, and $K \in D^-_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  If `Φ_K` restricts to an
equivalence on $D_{\mathrm{qc}}$, on $D^-_{\mathrm{coh}}$, on $D^b_{\mathrm{coh}}$ or on `Perf`,
then `K` is relatively perfect over `Y₁` and `Y₂`, and it lies in $D^b_{\mathrm{coh}}$.

Source statement: Let $f_i\colon Y_i\to S$ be proper morphisms of Noetherian algebraic spaces.  Let
$K\in D^-_{\operatorname{coh}}(Y_1\times_SY_2)$.  If $\Phi_K$ induces an equivalence on any of
$D_{\operatorname{qc}}$, $D_{\operatorname{coh}}^-$, $D_{\operatorname{coh}}^b$ or
$\operatorname{Perf}$, then [...] $K$ is relatively perfect over each $Y_i$.  (In particular,
$K\in D_{\operatorname{coh}}^b(Y_1\times_SY_2)$ by Remark 4.2 (1) [...].) -/
theorem rem_rel_perfect_is_free {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DminusCoh _ K)
    (h : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (DminusCoh Y₁) (DminusCoh Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)) :
    IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K ∧ DbCoh _ K := by
  sorry

/-- **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`): let `X` be a
Noetherian algebraic space, and let $E \in D_{\mathrm{qc}}(X)$ have coherent cohomology.  The
support of `E` is the set of the points `p` of `|X|` that have a representative `i` with
$\mathbf{L}i^*E \not\cong 0$, and whether $\mathbf{L}i^*E$ is zero does not depend on the
representative `i` of `p`.

Source statement: Let $X$ be a Noetherian algebraic space and $E\in D_{\operatorname{qc}}(X)$ have
coherent cohomology.  Then $\operatorname{Supp}(E)$ coincides with the $p\in |X|$ such that
$\mathbf{L}i^\ast E \not\cong 0$ where $i$ is a representative of $p$; in fact, this is independent
of the representative. -/
theorem lem_support_is_cohomological_for_finite_type_cohomology {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) (E : D B S hS X) (hE : Dqc X E)
    (hcoh : ∀ j : ℤ,
      coh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E)) :
    supp X E = {p | ∃ i : Representative X, i.Represents p ∧ ¬ IsZero ((pull i.hom).obj E)} ∧
      ∀ i j : Representative X, i.point = j.point →
        (IsZero ((pull i.hom).obj E) ↔ IsZero ((pull j.hom).obj E)) := by
  sorry

/-- **Lemma 2.10** (`lem:rhom_tensor_morphism`): let `X` be an algebraic space.  For `K` perfect and
`L`, `M` in `D(X)` there are isomorphisms
`K ⊗^L R𝓗om(M, L) ≅ R𝓗om(R𝓗om(K, M), L)`, natural in `L`, in `M` and in `K`.

Source statement: Let $X$ be an algebraic space.  If $K$ is perfect and $L,M\in D(X)$, then there
exists a functorial isomorphism
$K\otimes^{\mathbf{L}} \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(M,L) \to
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}
( \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(K,M), L)$. -/
theorem lem_rhom_tensor_morphism (X : AlgebraicSpaces B S hS) :
    ∃ e : ∀ K M L : D B S hS X, Perf X K →
        (tensorObj K (sheafHomObj M L) ≅ sheafHomObj (sheafHomObj K M) L),
      (∀ (K M : D B S hS X) (hK : Perf X K) {L L' : D B S hS X} (l : L ⟶ L'),
        ((tensor X).obj K).map (((DCAG.AlgebraicSpace.sheafHom X).obj (op M)).map l) ≫
          (e K M L' hK).hom =
          (e K M L hK).hom ≫
            ((DCAG.AlgebraicSpace.sheafHom X).obj (op (sheafHomObj K M))).map l) ∧
      (∀ (K L : D B S hS X) (hK : Perf X K) {M' M : D B S hS X} (m : M' ⟶ M),
        ((tensor X).obj K).map (((DCAG.AlgebraicSpace.sheafHom X).map m.op).app L) ≫
          (e K M' L hK).hom =
          (e K M L hK).hom ≫
            ((DCAG.AlgebraicSpace.sheafHom X).map
              (((DCAG.AlgebraicSpace.sheafHom X).obj (op K)).map m).op).app L) ∧
      ∀ (M L : D B S hS X) {K K' : D B S hS X} (hK : Perf X K) (hK' : Perf X K') (k : K ⟶ K'),
        ((tensor X).map k).app (sheafHomObj M L) ≫ (e K' M L hK').hom =
          (e K M L hK).hom ≫
            ((DCAG.AlgebraicSpace.sheafHom X).map
              (((DCAG.AlgebraicSpace.sheafHom X).map k.op).app M).op).app L := by
  sorry

section InternalHom

variable {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}

/-- **Lemma 2.11** (`lem:internal_hom`): let `X` be an algebraic space such that the inclusion
`i : D_qc(X) ⥤ D(X)` has a right adjoint `Q`, let `E ∈ D_qc(X)`, and let `𝐑𝓗om(E, -)` be any right
adjoint of `- ⊗^L E` on `D_qc(X)`.  Then `𝐑𝓗om(E, -) ≅ Q(R𝓗om(i E, i -))`.  If `R𝓗om(i E, i L)` has
quasi-coherent cohomology, then the counit `i Q(R𝓗om(i E, i L)) ⟶ R𝓗om(i E, i L)` is an isomorphism;
composed with `i` of the first isomorphism at `L`, it gives `i 𝐑𝓗om(E, L) ≅ R𝓗om(i E, i L)`.  This
happens if `E` is pseudo-coherent and `L ∈ D^+_qc(X)`.

Source statement: Let $X$ be an algebraic space such that
$i\colon D_{\operatorname{qc}}(X) \to D(X)$ admits a right adjoint
$Q\colon D(X) \to D_{\operatorname{qc}}(X)$ (e.g.\ $X$ quasi-compact quasi-separated).  For any
$E,L\in D_{\operatorname{qc}}(X)$, there is a canonical isomorphism
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L) \to
Q(\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L)))$, where
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,-)$ is any right adjoint of
$(-)\otimes^{\mathbf{L}} E$ on $D_{\operatorname{qc}}(X)$.  In particular, if
$\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L))$ has quasi-coherent cohomology, then
$i(\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,L)) \cong
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (i(E),i(L))$.  This happens if $E$ is
pseudocoherent and $L\in D^+_{\operatorname{qc}}(X)$, see [Stacks, Tag 0A8A]. -/
theorem lem_internal_hom (adj : (Dqc X).ι ⊣ Q) (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R) :
    Nonempty (R ≅ (Dqc X).ι ⋙ (DCAG.AlgebraicSpace.sheafHom X).obj (op E.obj) ⋙ Q) ∧
      (∀ L : (Dqc X).FullSubcategory, Dqc X (sheafHomObj E.obj L.obj) →
        IsIso (adj.counit.app (sheafHomObj E.obj L.obj))) ∧
      ∀ L : (Dqc X).FullSubcategory, DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj →
        DplusQc X L.obj →
        Dqc X (sheafHomObj E.obj L.obj) := by
  sorry

/-- **Lemma 2.11** (`lem:internal_hom`), the example: for `X` quasi-compact and quasi-separated the
inclusion `D_qc(X) ⥤ D(X)` has a right adjoint.  The source statement is quoted in
`GL26.lem_internal_hom`. -/
theorem lem_internal_hom_isLeftAdjoint (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) : (Dqc X).ι.IsLeftAdjoint := by
  sorry

end InternalHom

/-- **Remark 2.12**: let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated algebraic
spaces, `L ∈ D_qc(X)` and `K ∈ D_qc(Y)`.  The map `Rf_* 𝐑𝓗om(L, f^× K) ⟶ 𝐑𝓗om(Rf_* L, K)` of the
internal Homs of `D_qc` is an isomorphism.  The internal Homs are formed with any right adjoints of
the inclusions of `D_qc(X)` and `D_qc(Y)`, as in Lemma 2.11.

Source statement: Given a morphism of quasi-compact quasi-separated algebraic spaces, for
$L\in D_{\operatorname{qc}}(X)$ and $K\in D_{\operatorname{qc}}(Y)$, we have canonical maps
$\mathbf{R}f_\ast \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(L,f^\times K)
\to\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(\mathbf{R}f_\ast L,K)$,
$\mathbf{R}f_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(L,f^\times K)
\to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathbf{R}f_\ast L,K)$.  The latter is
obtained by mapping the former under the coherator [...].  The latter is an isomorphism
[Stacks, Tag 0E58] [...]. -/
theorem remark_2_12 {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqs : IsQuasiSeparatedSpace Y)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    IsIso (pushforwardQcHomTrace f hXqc hXqs hYqs adjX adjY L K) := by
  sorry

/-- **Remark 2.12**, the first map: let `f` be the structure morphism of the affine line
$\mathbf{A}^1$ over $\mathrm{Spec}(\mathbb{Z})$, the terminal scheme.  For $L = \mathcal{O}$ and
$K = \mathcal{O}$ the canonical map $\mathbf{R}f_* R\mathcal{H}om(L, f^\times K) \to
R\mathcal{H}om(\mathbf{R}f_*L, K)$ of the internal Homs of `D(𝒪)` is not an isomorphism.

The statement begins with the facts that the map uses: $\mathbf{A}^1$ is quasi-compact and
quasi-separated, the base is quasi-separated, and the structure sheaves lie in `D_qc`.

Source statement: The latter is an isomorphism [Stacks, Tag 0E58], but the former is not an
isomorphism in general [Stacks, Tag 0GEU]. -/
theorem remark_2_12_first_map :
    ∃ (hXqc : IsQuasiCompactSpace B _ B.contains_terminal
      (affineLineAlgebraicSpace B _ B.contains_terminal).1)
      (hXqs : IsQuasiSeparatedSpace (affineLineAlgebraicSpace B _ B.contains_terminal))
      (hYqs : IsQuasiSeparatedSpace (affineBaseSpace B _ B.contains_terminal))
      (hL : Dqc (affineLineAlgebraicSpace B _ B.contains_terminal)
        (IntegralTransform.structureObj _))
      (hK : Dqc (affineBaseSpace B _ B.contains_terminal) (IntegralTransform.structureObj _)),
      ¬ IsIso (smallEtalePushforwardTrace B.contains_terminal
        (affineLineMap B _ B.contains_terminal) hXqc hXqs hYqs
        ⟨_, hL⟩ ⟨_, hK⟩) := by
  sorry

section PullPush

open DCAG.Mates
open CategoryTheory.MonoidalCategory CategoryTheory.Functor

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the categories: for a quasi-compact
quasi-separated algebraic space `X`, `D_qc(X)` is a triangulated category; its product `⊗^L`
(`monoidalDqc`), which commutes with the shifts in both variables with the sign `(-1)^(pq)`
(`tensorQcCommShift₂`), is exact in each variable; and `- ⊗^L E` has a right adjoint, the internal
Hom `𝐑𝓗om(E, -)`, which is exact for the commutation with the shifts that the adjunction gives.  The
symmetry of the product is `symmetricDqc`.

Source statement: Let $\operatorname{Sp}$ be the category of quasi-compact quasi-separated algebraic
spaces over a base scheme (e.g.\ $\mathbb{Z}$). For each $X\in \operatorname{Sp}$, set $X^\ast =
X_\ast = D_{\operatorname{qc}}(X)$, which is a closed $\Delta$-category with product $\otimes$ and
internal Hom $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,-)$. -/
theorem lem_spacey_Lipman_Hashimoto_closed (X : Sp B S hS) :
    (Dqc X.obj).IsTriangulated ∧
      letI := monoidalDqc X.obj
      letI := tensorQcCommShift₂ (X := X.obj)
      (∀ E, ((curriedTensor (Dqc X.obj).FullSubcategory).obj E).IsTriangulated) ∧
        (∀ E, ((curriedTensor (Dqc X.obj).FullSubcategory).flip.obj E).IsTriangulated) ∧
        ∀ E, ((curriedTensor (Dqc X.obj).FullSubcategory).flip.obj E).IsLeftAdjoint ∧
          ∀ {H : (Dqc X.obj).FullSubcategory ⥤ (Dqc X.obj).FullSubcategory}
            (adj : (curriedTensor (Dqc X.obj).FullSubcategory).flip.obj E ⊣ H),
            letI := adj.rightAdjointCommShift ℤ
            H.IsTriangulated := by
  sorry

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the adjoint pair of pseudofunctors: on `Sp`,
with `f^* = Lf^*` and `f_* = Rf_*` on `D_qc`, the isomorphisms `d_{f,g}` (`pullCompQc`, Stacks 0D6D)
and `c_{f,g}` (`pushCompQc`, Stacks 0D6E) and the isomorphisms `𝟙^* ≅ 𝟭` and `𝟙_* ≅ 𝟭` satisfy the
associativity and the two unit conditions of a pseudofunctor, for `^*` and for `_*`; and `d_{f,g}`
is conjugate to `c_{f,g}⁻¹`, and `𝟙^* ≅ 𝟭` to `(𝟙_* ≅ 𝟭)⁻¹`, for the adjunctions `Lf^* ⊣ Rf_*`
(`adjQc`, Stacks 07A6). As in Stacks 0D6E, `c_{f,g}` is defined by the uniqueness of right adjoints,
so that the last two claims hold by definition.

Source statement: For $g\colon W \to Y$ and $f\colon Y \to X$ in $\operatorname{Sp}$, write $f^\ast
:= \mathbf{L}f^\ast\colon D_{\operatorname{qc}}(X) \to D_{\operatorname{qc}}(Y)$ and $f_\ast :=
\mathbf{R}f_\ast\colon D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$, and $d_{f,g}$ and
$c_{f,g}$ be respectively as in [Stacks, Tags 0D6D and 0D6E]. In the sense of [Lipman, (3.6.10)],
this defines an adjoint pair $({}^\ast,{}_\ast)$ of monoidal $\Delta$-pseudofunctors on
$\operatorname{Sp}$. -/
theorem lem_spacey_Lipman_Hashimoto_pseudofunctors :
    (∀ {W X Y Z : Sp B S hS} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
      (pullCompQc (a ≫ b) c).hom ≫ whiskerLeft (pullQc c.hom) (pullCompQc a b).hom =
        eqToHom (by rw [Category.assoc]) ≫ (pullCompQc a (b ≫ c)).hom ≫
          whiskerRight (pullCompQc b c).hom (pullQc a.hom) ≫
            (Functor.associator (pullQc c.hom) (pullQc b.hom) (pullQc a.hom)).hom) ∧
      (∀ {X Y : Sp B S hS} (f : X ⟶ Y),
        (pullCompQc (𝟙 X) f).hom ≫ whiskerLeft (pullQc f.hom) (pullIdQc X).hom =
          eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (pullQc f.hom)).inv) ∧
      (∀ {X Y : Sp B S hS} (f : X ⟶ Y),
        (pullCompQc f (𝟙 Y)).hom ≫ whiskerRight (pullIdQc Y).hom (pullQc f.hom) =
          eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (pullQc f.hom)).inv) ∧
      (∀ {W X Y Z : Sp B S hS} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
        (pushCompQc (a ≫ b) c).hom ≫ whiskerRight (pushCompQc a b).hom (pushSp c) ≫
            (Functor.associator (pushSp a) (pushSp b) (pushSp c)).hom =
          eqToHom (by rw [Category.assoc]) ≫ (pushCompQc a (b ≫ c)).hom ≫
            whiskerLeft (pushSp a) (pushCompQc b c).hom) ∧
      (∀ {X Y : Sp B S hS} (f : X ⟶ Y),
        (pushCompQc (𝟙 X) f).hom ≫ whiskerRight (pushIdQc X).hom (pushSp f) =
          eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (pushSp f)).inv) ∧
      (∀ {X Y : Sp B S hS} (f : X ⟶ Y),
        (pushCompQc f (𝟙 Y)).hom ≫ whiskerLeft (pushSp f) (pushIdQc Y).hom =
          eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (pushSp f)).inv) ∧
      (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
        conjugateEquiv ((adjQc g).comp (adjQc f)) (adjQc (f ≫ g)) (pullCompQc f g).hom =
          (pushCompQc f g).inv) ∧
      ∀ X : Sp B S hS,
        conjugateEquiv Adjunction.id (adjQc (𝟙 X)) (pullIdQc X).hom = (pushIdQc X).inv := by
  sorry

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the pseudofunctors are triangulated: `Lf^*` and
`Rf_*` are triangulated functors on `D_qc`, and the adjunctions `Lf^* ⊣ Rf_*`, the isomorphisms
`d_{f,g}` and `c_{f,g}` and the two unit isomorphisms commute with the shifts.  The source statement
is quoted at `lem_spacey_Lipman_Hashimoto_pseudofunctors`. -/
theorem lem_spacey_Lipman_Hashimoto_triangulated :
    (∀ X : Sp B S hS, (Dqc X.obj).IsTriangulated) ∧
      (∀ {X Y : Sp B S hS} (f : X ⟶ Y), (pullQc f.hom).IsTriangulated ∧
        (pushSp f).IsTriangulated ∧ (adjQc f).CommShift ℤ) ∧
      (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
        NatTrans.CommShift (pullCompQc f g).hom ℤ ∧ NatTrans.CommShift (pushCompQc f g).hom ℤ) ∧
      ∀ X : Sp B S hS,
        NatTrans.CommShift (pullIdQc X).hom ℤ ∧ NatTrans.CommShift (pushIdQc X).hom ℤ := by
  sorry

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the pseudofunctors are monoidal: `Lf^*` on
`D_qc` is a monoidal functor (`pullQcMonoidal`) whose tensor isomorphism is that of Stacks 07A4, and
it is compatible with the symmetries (`symmetricDqc`). For the lax monoidal structure of `Rf_*` as
its right adjoint, whose structure morphism is the relative cup product (Stacks 0B6C), the
adjunctions `Lf^* ⊣ Rf_*`, the isomorphisms `d_{f,g}` and `c_{f,g}` and the two unit isomorphisms
are monoidal. The source statement is quoted at `lem_spacey_Lipman_Hashimoto_pseudofunctors`. -/
theorem lem_spacey_Lipman_Hashimoto_monoidal :
    letI (X : Sp B S hS) := monoidalDqc X.obj
    letI (X : Sp B S hS) := (symmetricDqc X.obj).toBraidedCategory
    letI {X Y : Sp B S hS} (f : X ⟶ Y) := pullQcMonoidal f.hom
    letI {X Y : Sp B S hS} (f : X ⟶ Y) := (adjQc f).rightAdjointLaxMonoidal
    (∀ {X Y : Sp B S hS} (f : X ⟶ Y) (E F : (Dqc Y.obj).FullSubcategory),
      (OplaxMonoidal.δ (pullQc f.hom) E F).hom =
          (smallEtaleDerivedPullbackTensorIso f.hom).hom.app (E.obj, F.obj) ∧
        LaxMonoidal.μ (pullQc f.hom) E F ≫ (pullQc f.hom).map (β_ E F).hom =
          (β_ ((pullQc f.hom).obj E) ((pullQc f.hom).obj F)).hom ≫
            LaxMonoidal.μ (pullQc f.hom) F E) ∧
      (∀ {X Y : Sp B S hS} (f : X ⟶ Y), (adjQc f).IsMonoidal) ∧
      (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
        NatTrans.IsMonoidal (pullCompQc f g).hom ∧ NatTrans.IsMonoidal (pushCompQc f g).hom) ∧
      ∀ X : Sp B S hS,
        NatTrans.IsMonoidal (pullIdQc X).hom ∧ NatTrans.IsMonoidal (pushIdQc X).hom := by
  sorry

end PullPush

/-- **Lemma 2.14** (`lem:faithfully_flat_is_conservative`): for a faithfully flat morphism
`f : Y ⟶ X` of algebraic spaces, $\mathbf{L}f^*\colon D_{\mathrm{qc}}(X) \to D_{\mathrm{qc}}(Y)$ is
conservative.

Source statement: Consider a faithfully flat morphism $f\colon Y \to X$ of algebraic spaces.  Then
$\mathbf{L}f^\ast\colon D_{\operatorname{qc}}(X)\to D_{\operatorname{qc}}(Y)$ is conservative. -/
theorem lem_faithfully_flat_is_conservative {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) : (pullQc f).ReflectsIsomorphisms := by
  sorry

/-- **Lemma 2.15** (`lem:zero_object_via_covers`): for an algebraic space `X` and
$E \in D_{\mathrm{qc}}(X)$ the following are equivalent: $E \cong 0$; $\mathbf{L}f^*E \cong 0$ for
all flat `f : Y ⟶ X`; $\mathbf{L}f^*E \cong 0$ for some smooth surjective `f : Y ⟶ X`;
$\mathbf{L}f^*E \cong 0$ for some flat surjective `f : Y ⟶ X`.

Source statement: Let $X$ be an algebraic space.  For any $E\in D_{\operatorname{qc}}(X)$, the
following are equivalent: (1) $E\cong 0$ (2) $\mathbf{L}f^\ast E\cong 0$ for all flat morphisms
$f\colon Y\to X$ of algebraic spaces (3) $\mathbf{L}f^\ast E\cong 0$ for some smooth surjective
morphism $f\colon Y\to X$ of algebraic spaces (4) there exists a flat surjective morphism
$f\colon Y\to X$ of algebraic spaces such that $\mathbf{L}f^\ast E\cong 0$. -/
theorem lem_zero_object_via_covers {X : AlgebraicSpaces B S hS} (E : D B S hS X) (hE : Dqc X E) :
    List.TFAE
      [IsZero E,
        ∀ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X), IsFlatHom f → IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          IsSmoothHom f ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          IsFlatHom f ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E)] := by
  sorry

/-- **Lemma 2.15** (`lem:zero_object_via_covers`), the last claim: let `f : Y ⟶ X` be faithfully
flat and `E ∈ D(X)`.  If $\mathcal{H}^j(E)$ is quasi-coherent and
$\mathcal{H}^j(\mathbf{L}f^*E) \cong 0$, then $\mathcal{H}^j(E) \cong 0$.

Source statement: Moreover, for any $E\in D(X)$, if $\mathcal{H}^j(E)$ is quasi-coherent and
$\mathcal{H}^j (\mathbf{L} f^\ast E)\cong 0$ for some $j$, then $\mathcal{H}^j (E)\cong 0$ whenever
$f\colon Y \to X$ is faithfully flat. -/
theorem lem_zero_object_via_covers_homology {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (j : ℤ)
    (hE : qcoh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E))
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
      ((pull f).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E) := by
  sorry

section PullbackOfInternalHom

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
  (hXqs : IsQuasiSeparatedSpace X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
  (hYqs : IsQuasiSeparatedSpace Y)
  {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
  {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
  (E G : (Dqc X).FullSubcategory)

include hXqc hXqs hYqc hYqs

/-- **Lemma 2.16** (`lem:gortz_wedhorn_internal_hom`), case (1): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces.  The internal Homs are formed with any right
adjoints of the inclusions of `D_qc(X)` and `D_qc(Y)`, as in Lemma 2.11.  The canonical morphism
`Lf^* 𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lf^* E, Lf^* G)` is an isomorphism if `E` is perfect and `G ∈ D_qc(X)`.

Source statement: Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  The canonical morphism
$\mathbf{L}f^\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,G) \to
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(\mathbf{L}f^\ast E, \mathbf{L}f^\ast G)$ is an
isomorphism if any of the following hold: (1) $E \in \operatorname{Perf}(X)$ and
$G\in D_{\operatorname{qc}}(X)$ (2) $E$ is pseudocoherent on $X$,
$G \in D_{\operatorname{qc}}^+ (X)$, and $f$ is of finite tor-dimension. -/
theorem lem_gortz_wedhorn_internal_hom1 (hE : Perf X E.obj) :
    IsIso (qcHomPullbackMap f adjX adjY E G) := by
  sorry

/-- **Lemma 2.16** (`lem:gortz_wedhorn_internal_hom`), case (2): the canonical morphism is an
isomorphism if `E` is pseudo-coherent, `G ∈ D^+_qc(X)` and `f` is of finite tor-dimension.  The
source statement is quoted in `GL26.lem_gortz_wedhorn_internal_hom1`. -/
theorem lem_gortz_wedhorn_internal_hom2 (hf : HasGlobalFiniteTorDimension f)
    (hE : DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj) (hG : DplusQc X G.obj) :
    IsIso (qcHomPullbackMap f adjX adjY E G) := by
  sorry

end PullbackOfInternalHom

open scoped ZeroObject in
/-- **Example 2.17**: let `k` be a field, $A = k[\varepsilon]/(\varepsilon^2)$, $E =
A/(\varepsilon)$ and $F = A$, on the algebraic space `X` represented by $\mathrm{Spec}(A)$, and let
`i` be the closed immersion $\mathrm{Spec}(k) \to X$. Then the identity of `X` is flat and of
finite presentation, `E` is pseudo-coherent, and `F` is perfect relative to the identity.
Moreover `R𝓗om(E, F) ≅ E`; `Li^*E`, which is $k \otimes_A^{\mathbf{L}} k$, is represented by the
complex `⋯ ⟶ k ⟶ k ⟶ 0` with a copy of the structure sheaf `k` of `Spec k` in every degree `≤ 0`
and zero differentials; `Li^*F` is `k`; the cohomology of `Li^*R𝓗om(E, F)` in every degree `-j ≤ 0`
is `k`; and `R𝓗om(Li^*E, Li^*F)` is represented by the complex `0 ⟶ k ⟶ k ⟶ ⋯` with zero
differentials, so that its cohomology in degree `-1` vanishes. Hence the canonical morphism
`Li^*𝐑𝓗om(E, F) ⟶ 𝐑𝓗om(Li^*E, Li^*F)` of Lemma 2.16 is not an isomorphism, whichever right adjoints
of the inclusions of `D_qc(X)` and `D_qc(Spec k)` the internal Homs are formed with.

The site is any one that contains $\mathrm{Spec}(A)$, and hence $\mathrm{Spec}(k)$
(`AlgebraicGeometry.BigFppfSite.contains_spec_of_cardinalMk_le`); as `X` is the base
scheme, `i` is the only morphism between the two spaces.  `E` and `F` have quasi-coherent
cohomology, so `hE` and `hF` always hold.

Source statement: Let $k$ be a field. Set $A:=k[\varepsilon]/(\varepsilon^2)$,
$f:=1_{\operatorname{Spec}(A)}\colon \operatorname{Spec}(A)\to\operatorname{Spec}(A)$,
$E:=k=A/(\varepsilon)$, and $F:=A$. Then $f$ is flat and finitely presented, $E$ is pseudocoherent,
and $F$ is perfect relative to $\operatorname{Spec}(A)$. Consider the closed immersion $i\colon
\operatorname{Spec}(k)\to\operatorname{Spec}(A)$. [...] Consequently,
$\mathbf{R}\operatorname{Hom}_A(k,A) \cong k$. It follows that $\mathbf{L}i^\ast
\mathbf{R}\operatorname{Hom}_A(k,A) \cong k\otimes_A^{\mathbf{L}}k$. Tensoring the periodic
resolution of $k$ with $k$ shows that $k\otimes_A^{\mathbf{L}}k$ is represented by $\cdots
\xrightarrow{0} k \xrightarrow{0} k \xrightarrow{0} k \to 0$ with copies of $k$ in nonpositive
degrees. Hence, for every $j\geq 0$, $\mathcal{H}^{-j} ( \mathbf{L}i^\ast
\mathbf{R}\operatorname{Hom}_A(k,A)) \cong k$. On the other hand, $\mathbf{L}i^\ast k \cong
k\otimes_A^{\mathbf{L}}k$ and $\mathbf{L}i^\ast A\cong k$. Since $k$ is a field,
$\mathbf{R}\operatorname{Hom}_k ( k\otimes_A^{\mathbf{L}}k, k)$ is represented by $0 \to k
\xrightarrow{0} k \xrightarrow{0} k \xrightarrow{0} \cdots$ with copies of $k$ in nonnegative
degrees. In particular, $\mathcal{H}^{-1}(\mathbf{R}\operatorname{Hom}_k ( \mathbf{L}i^\ast k,
\mathbf{L}i^\ast A)) \cong 0$ [...]. Thus, the canonical base change morphism $\mathbf{L}i^\ast
\mathbf{R}\operatorname{Hom}_A(k,A) \to \mathbf{R}\operatorname{Hom}_k (\mathbf{L}i^\ast k,
\mathbf{L}i^\ast A)$ is not an isomorphism. -/
theorem example_2_17 {k : Type u} [Field k] (hA : B.Contains (Spec (.of (DualNumber k))))
    (hk : B.Contains (Spec (.of k)))
    (i : AlgebraicSpace.fieldSpace hA hk
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) ⟶
      AlgebraicGeometry.yonedaSpace B _ hA (Over.mk (𝟙 (B.obj hA)))) :
    letI U : BigFppfOver B _ hA := Over.mk (𝟙 (B.obj hA))
    haveI : IsAffine ((BigFppfOver.toScheme B _ hA).obj U) :=
      inferInstanceAs (IsAffine (Spec (.of (DualNumber k))))
    letI X : AlgebraicSpaces B _ hA := AlgebraicGeometry.yonedaSpace B _ hA U
    letI ε : Γ((BigFppfOver.toScheme B _ hA).obj U, ⊤) :=
      (Scheme.ΓSpecIso (.of (DualNumber k))).inv DualNumber.eps
    letI E : D B _ hA X := (representedAffineDerivedAssociated B _ hA U).obj
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of _ (_ ⧸ Ideal.span {ε})))
    IsFlatHom (𝟙 X) ∧ IsFinitePresentation B _ hA (𝟙 X : X ⟶ X).hom ∧
      DCAG.AlgebraicSpace.IsPseudoCoherent X E ∧
      DCAG.RelativelyPerfect.IsRelativelyPerfect (𝟙 X) (IntegralTransform.structureObj X) ∧
      Nonempty (sheafHomObj E (IntegralTransform.structureObj X) ≅ E) ∧
      Nonempty ((pull i).obj E ≅ DerivedCategory.Q.obj
        (CochainComplex.zeroDifferentialComplex fun n : ℤ ↦
          if n ≤ 0 then SheafOfModules.unit _ else 0)) ∧
      Nonempty ((pull i).obj (IntegralTransform.structureObj X) ≅
        IntegralTransform.structureObj _) ∧
      (∀ j : ℕ, Nonempty ((DerivedCategory.homologyFunctor _ (-(j : ℤ))).obj
        ((pull i).obj (sheafHomObj E (IntegralTransform.structureObj X))) ≅
          SheafOfModules.unit _)) ∧
      Nonempty (sheafHomObj ((pull i).obj E) ((pull i).obj (IntegralTransform.structureObj X)) ≅
        DerivedCategory.Q.obj (CochainComplex.zeroDifferentialComplex fun n : ℤ ↦
          if 0 ≤ n then SheafOfModules.unit _ else 0)) ∧
      IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
        (sheafHomObj ((pull i).obj E) ((pull i).obj (IntegralTransform.structureObj X)))) ∧
      ∀ (hE : Dqc X E) (hF : Dqc X (IntegralTransform.structureObj X))
        {QX : D B _ hA X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
        {QY : D B _ hA _ ⥤ (Dqc _).FullSubcategory} (adjY : (Dqc _).ι ⊣ QY),
        ¬ IsIso (qcHomPullbackMap i adjX adjY ⟨E, hE⟩ ⟨_, hF⟩) := by
  sorry

/-- **Lemma 2.18** (`lem:quasi-affine_via_diagonal`): let `g : Z ⟶ Y` and `f : Y ⟶ X` be morphisms
of algebraic spaces and `h` their composite.  If `h` and the diagonal of `f` are quasi-affine, then
`g` is quasi-affine.

Source statement: Consider a commutative diagram of algebraic spaces [$h = f \circ g$ with
$g\colon Z\to Y$, $h\colon Z\to X$ and $f\colon Y\to X$].  If both $h$ and $\Delta_f$ are
quasi-affine, then $g$ is quasi-affine. -/
theorem lem_quasi_affine_via_diagonal {X Y Z : AlgebraicSpaces B S hS} (g : Z ⟶ Y) (h : Z ⟶ X)
    (f : Y ⟶ X) (w : g ≫ f = h) (hh : AlgebraicSpace.IsQuasiAffineHom h)
    (hΔ : AlgebraicSpace.IsQuasiAffineHom (pullback.diagonal f)) : AlgebraicSpace.IsQuasiAffineHom
      g := by
  sorry

/-- **Lemma 2.19** (`lem:quasi_affine_diagonal`): every morphism from a quasi-affine scheme `U` to a
quasi-separated algebraic space `X` is quasi-affine.

Source statement: Let $X$ be a quasi-separated algebraic space.  Then every morphism to $X$ from a
quasi-affine scheme is quasi-affine. -/
theorem lem_quasi_affine_diagonal {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiSeparatedSpace X) (U : BigFppfOver B S hS)
    (hU : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj U))
    (f : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X) : AlgebraicSpace.IsQuasiAffineHom f := by
  sorry

section Duality

open DCAG.Duality (RhoData)

/-- **Lemma 2.21** (`lem:neeman186`): let `f : Z ⟶ Y` and `g : Y ⟶ X` be separated morphisms of
finite presentation between Noetherian algebraic spaces.  Compactifications `f = p₁ ∘ j₁`,
`g = p₂ ∘ j₂` and `j₂ ∘ p₁ = p₃ ∘ j₃` (`RhoData`) exist.  The functor $(g \circ f)^!$ is that of the
compactification `g ∘ f = (p₂ ∘ p₃) ∘ (j₃ ∘ j₁)`.  For every such choice, the morphism
$\rho(f,g) \colon (g \circ f)^! \to f^! \circ g^!$ is an isomorphism if (1) `f` is of finite
tor-dimension, (2) `g` is proper, or (3) `g ∘ f` is proper, and (4) it is one on
$D^+_{\mathrm{qc}}(X)$.

$\rho(f,g)$ is the map of [Nee23, Theorem 1.8.6], written out in `rhoOfIso`.  It uses the
isomorphism $e \colon i^\times \cong \mathbf{L}i^*$ of the open and closed immersion `i` of the
datum; `e` is unique with $e_G \circ \epsilon = \mathbf{L}i^*(\mathrm{tr}_G)$, for the counit
$\epsilon$ of $\mathbf{L}i^* \dashv \mathbf{R}i_*$, which is invertible, and the trace
$\mathrm{tr}_G \colon \mathbf{R}i_*i^\times G \to G$.

Source statement: Let $f\colon Z \to Y$ and $g\colon Y \to X$ be a pair of composable $1$-morphisms
in $(\operatorname{Sp}/S)_{Noeth,sep,fp}$.  Then the morphism
$\rho(f,g)\colon (g \circ f)^! \to f^! \circ g^!$ is an isomorphism if one of the following holds:
(1) $f$ is of finite tor-dimension (e.g.\ flat) (2) $g$ is proper (3) $g\circ f$ is proper (4) We
restrict to the subcategory $D^+_{\operatorname{qc}}(X)$. -/
theorem lem_neeman186 {X Y Z : AlgebraicSpaces B S hS} (f : Z ⟶ Y) (g : Y ⟶ X)
    (hZN : IsNoetherianSpace Z) (hYN : IsNoetherianSpace Y) (hXN : IsNoetherianSpace X)
    (hfs : IsSeparated B S hS f.hom) (hf : IsFinitePresentation B S hS f.hom)
    (hgs : IsSeparated B S hS g.hom) (hg : IsFinitePresentation B S hS g.hom) :
    Nonempty (RhoData f g) ∧ ∀ D : RhoData f g,
      ∃ hi : IsQcqsHom D.i,
        (∃! e : upperTimes D.i hi ≅ pullQc D.i, ∀ G,
          (pullPushAdj D.i).counit.app ((upperTimes D.i hi).obj G).obj ≫ (e.hom.app G).hom =
            (pull D.i).map ((upperTimesAdj D.i hi).counit.app G).hom) ∧
        ∀ e : upperTimes D.i hi ≅ pullQc D.i,
          (∀ G, (pullPushAdj D.i).counit.app ((upperTimes D.i hi).obj G).obj ≫ (e.hom.app G).hom =
            (pull D.i).map ((upperTimesAdj D.i hi).counit.app G).hom) →
          (HasGlobalFiniteTorDimension f → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            (IsProperHom g → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            (IsProperHom (f ≫ g) → IsIso (rhoOfIso D hXN hYN hi e)) ∧
            ∀ E, DplusQc X E.obj → IsIso ((rhoOfIso D hXN hYN hi e).app E) := by
  sorry

/-- **Lemma 2.22** (`lem:neeman187`): let `f : Y ⟶ X` be a proper morphism of algebraic spaces with
`X` Noetherian.  For every compactification of `f`, there is a natural isomorphism
$f^\times \cong f^!$ on $D_{\mathrm{qc}}$, with $f^!$ the functor of that compactification.

Source statement: Let $f\colon Y \to X$ be a $1$-morphism in
$(\operatorname{Sp}/S)_{Noeth,sep,fp}$.  If $f$ is proper, then there exists a natural isomorphism
$f^\times \to f^!$ on $D_{\operatorname{qc}}$. -/
theorem lem_neeman187 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hX : IsNoetherianSpace X) (hfp : IsProperHom f)
    (c : DCAG.Duality.Compactification f) :
    Nonempty (upperTimes f hf ≅ upperShriek c hX.1 hX.2.1) := by
  sorry

/-- **Lemma 2.23** (`lem:neeman188`): consider a fibered square of Noetherian algebraic spaces with
`u : W ⟶ X`, `f : W ⟶ Y`, `g : X ⟶ Z` and `v : Y ⟶ Z` flat.  If the four morphisms are separated
and of finite presentation, then for every compactification of `g` the base change morphism
$\mathbf{L}u^*g^! \to f^!\mathbf{L}v^*$ is an isomorphism if `f` is of finite tor-dimension, and it
is one on $D^+_{\mathrm{qc}}(Z)$.  If `g` is proper, the base change morphism
$\mathbf{L}u^*g^\times \to f^\times\mathbf{L}v^*$ is an isomorphism under the same two conditions.

$f^!$ is the functor of the base change of the compactification of `g`.  The base change morphisms
are those of Stacks 0E5D: `upperTimesBaseChange`, and `shriekBaseChange` for a compactification.

Source statement: Consider a $2$-fibered square in $(\operatorname{Sp}/S)_{Noeth,sep,fp}$ [...]
where $u,v$ are flat.  Then the base change morphism
$\mathbf{L}u^\ast g^! \to f^! \mathbf{L} v^\ast$ is an isomorphism if one of the following
conditions holds: (1) $f$ is of finite tor-dimension (2) We restrict to the subcategory
$D^+_{\operatorname{qc}}(Z)$.  More generally, consider a fibered square of Noetherian algebraic
spaces [...] where $v$ is flat and $g$ is proper.  Then the base change morphism
$\mathbf{L}u^\ast g^\times E \to f^\times \mathbf{L} v^\ast E$ is an isomorphism if one of the
following conditions holds: (1) $f$ is of finite tor-dimension and $E\in D_{\operatorname{qc}}(Z)$
(2) We restrict to the subcategory $D^+_{\operatorname{qc}}(Z)$. -/
theorem lem_neeman188 {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
    {v : Y ⟶ Z} (sq : IsPullback u f g v) (hWN : IsNoetherianSpace W)
    (hXN : IsNoetherianSpace X) (hYN : IsNoetherianSpace Y) (hZN : IsNoetherianSpace Z)
    (hv : IsFlatHom v) :
    (IsFlatHom u →
      IsSeparated B S hS u.hom → IsFinitePresentation B S hS u.hom →
      IsSeparated B S hS f.hom → IsFinitePresentation B S hS f.hom →
      IsSeparated B S hS g.hom → IsFinitePresentation B S hS g.hom →
      IsSeparated B S hS v.hom → IsFinitePresentation B S hS v.hom →
      ∀ c : DCAG.Duality.Compactification g,
        (HasGlobalFiniteTorDimension f → IsIso (shriekBaseChange sq c hZN hYN hv)) ∧
          ∀ E, DplusQc Z E.obj → IsIso ((shriekBaseChange sq c hZN hYN hv).app E)) ∧
      (IsProperHom g → ∀ hg : IsQcqsHom g,
        (HasGlobalFiniteTorDimension f → IsIso (upperTimesBaseChange sq hg hYN.1 hYN.2.1 hv)) ∧
          ∀ E, DplusQc Z E.obj → IsIso ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hv).app E)) := by
  sorry

/-- **Lemma 2.24** (`lem:neeman189`): let `f : Y ⟶ X` be a morphism of algebraic spaces with `Y`
quasi-compact quasi-separated and `X` quasi-separated (`IsQcqsHom`).  The natural transformation
$\chi(f,E,G) \colon \mathbf{L}f^*E \otimes^{\mathbf{L}} f^\times G \to
f^\times(E \otimes^{\mathbf{L}} G)$ of functors of `(E, G)` (`chiNat`, Stacks 0E5P) is an
isomorphism at `(E, G)` if `E` is perfect.  If `f` is moreover a separated morphism of finite
presentation between Noetherian algebraic spaces, then for every compactification of `f` the
natural transformation $\sigma(f,E,G) \colon \mathbf{L}f^*E \otimes^{\mathbf{L}} f^!G \to
f^!(E \otimes^{\mathbf{L}} G)$ (`sigmaNat`) is an isomorphism at `(E, G)` if `E` is perfect, and
everywhere if `f` is of finite tor-dimension.

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces with $Y$ quasi-compact
quasi-separated and $X$ quasi-separated.  Denote by $f^\times$ the right adjoint of
$\mathbf{R}f_\ast\colon D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$ [...].  Choose
$E,G\in D_{\operatorname{qc}}(X)$.  There exists a bifunctorial morphism $\chi(f,E,G)\colon
\mathbf{L}f^\ast E \otimes^{\mathbf{L}} f^\times G \to f^\times (E\otimes^{\mathbf{L}} G)$, which is
an isomorphism if $E$ is perfect [...].  If moreover $f$ is a $1$-morphism in
$(\operatorname{Sp}/S)_{Noeth,sep,fp}$, there exists a bifunctorial morphism $\sigma(f,E,G)\colon
\mathbf{L}f^\ast E \otimes^{\mathbf{L}} f^! G \to f^! (E\otimes^{\mathbf{L}} G)$.  If $E$ is
perfect, then $\sigma(f,E,G)$ is an isomorphism.  If $f$ is of finite tor-dimension (e.g.\ flat),
then $\sigma(f,E,G)$ is an isomorphism. -/
theorem lem_neeman189 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f) :
    (∀ E G, Perf X E.obj → IsIso ((chiNat f hf).app (E, G))) ∧
      ((hYN : IsNoetherianSpace Y) → (hXN : IsNoetherianSpace X) →
        IsSeparated B S hS f.hom → IsFinitePresentation B S hS f.hom →
          ∀ c : DCAG.Duality.Compactification f,
          (∀ E G, Perf X E.obj → IsIso ((sigmaNat c hXN.1 hXN.2.1).app (E, G))) ∧
            (HasGlobalFiniteTorDimension f → IsIso (sigmaNat c hXN.1 hXN.2.1))) := by
  sorry

end Duality

/-- **Lemma 2.25** (`lem:funct_on_kernel`): for a proper morphism `f : Y ⟶ S'` with diagonal
`Δ : Y ⟶ Y ×_{S'} Y`, the integral transform with kernel $\mathbf{R}\Delta_*\mathcal{O}_Y$ is
isomorphic to the identity on $D_{\mathrm{qc}}(Y)$.

Source statement: Let $f\colon Y \to S$ be a proper morphism of algebraic spaces.  Write
$\Delta\colon Y \to Y\times_S Y$ for the diagonal morphism.  Then
$\Phi_{\mathbf{R}\Delta_\ast \mathcal{O}_Y}\cong \operatorname{id}_{D_{\operatorname{qc}}(Y)}$. -/
theorem lem_funct_on_kernel {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S') (hf : IsProperHom f) :
    Nonempty ((Dqc Y).ι ⋙ transformOver f f (IntegralTransform.diagKernel f) ≅ (Dqc Y).ι) := by
  sorry

/-- **Lemma 2.26** (`lem:convolution`): let `f₁`, `f₂`, `f₃` be morphisms to `S'` with `f₁` proper
and flat and `f₂` proper, $K_1 \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ and
$K_2 \in D_{\mathrm{qc}}(Y_2 \times_{S'} Y_3)$.  Then
$\Phi_{K_2} \circ \Phi_{K_1} \cong \Phi_{K_2 \star K_1}$ on $D_{\mathrm{qc}}(Y_1)$.

Source statement: Let $f_i\colon Y_i \to S$ be morphisms of algebraic spaces for $i=1,2,3$, with
$f_2$ proper.  Let $K_i\in D_{\operatorname{qc}}(Y_i\times_S Y_{i+1})$ be objects, for $i=1,2$.
[...]  With the above notation, assume moreover that $f_1$ is proper and flat.  Then there exists an
isomorphism on $D_{\operatorname{qc}}$ $\Phi_{K_2} \circ \Phi_{K_1}\cong \Phi_{K_2 \star K_1}$. -/
theorem lem_convolution {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (f₃ : Y₃ ⟶ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    (K₁ : D B S hS (Limits.pullback f₁ f₂)) (hK₁ : Dqc _ K₁)
    (K₂ : D B S hS (Limits.pullback f₂ f₃)) (hK₂ : Dqc _ K₂) :
    Nonempty ((Dqc Y₁).ι ⋙ transformOver f₁ f₂ K₁ ⋙ transformOver f₂ f₃ K₂ ≅
      (Dqc Y₁).ι ⋙ transformOver f₁ f₃ (IntegralTransform.convolution f₁ f₂ f₃ K₁ K₂)) := by
  sorry

/-- **Remark 2.27** (`rem:FMP_is_equivalence_relation`): for a Noetherian algebraic space `S'`,
Fourier–Mukai partnership is an equivalence relation on the proper flat morphisms of algebraic
spaces to `S'`.

Source statement: Let $S$ be a Noetherian algebraic space.  Fourier--Mukai partnership is an
equivalence relation on the class of proper flat morphisms of Noetherian algebraic spaces over
$S$. -/
theorem rem_FMP_is_equivalence_relation {S' : AlgebraicSpaces B S hS}
    (hS' : IsNoetherianSpace S') :
    Equivalence fun p q : {p : Σ Y : AlgebraicSpaces B S hS, Y ⟶ S' //
      IsProperHom p.2 ∧ IsFlatHom p.2} ↦ Openness.AreFourierMukaiPartners p.1.2 q.1.2 := by
  sorry

/-! ### Section 3 -/

/-- **Lemma 3.1** (`lem:23`): let `X` be a quasi-separated algebraic space and `i : Spec k ⟶ X` a
representative of a point.  Then $\mathbf{R}i_*E \in D^b_{\mathrm{qc}}(X)$ for all
$E \in D^b_{\mathrm{qc}}(\mathrm{Spec}(k))$.

Source statement: Let $X$ be a quasi-separated algebraic space.  Then
$\mathbf{R}i_\ast E\in D^b_{\operatorname{qc}}(X)$ for all
$E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ where $i\colon \operatorname{Spec}(k) \to X$
represents some $p\in |X|$. -/
theorem lem_23 {X : AlgebraicSpaces B S hS} (hX : IsQuasiSeparatedSpace X)
    (i : Representative X) (E : D B S hS i.space) (hE : Dbqc i.space E) :
    Dbqc X ((push i.hom).obj E) := by
  sorry

/-- **Lemma 3.2** (`lem:quasi-affine_is_conservative`): let `f : Y ⟶ X` be a quasi-affine morphism
of algebraic spaces with `Y` quasi-compact and quasi-separated and `X` quasi-separated.  For
$E \in D_{\mathrm{qc}}(Y)$, if $\mathbf{R}f_*E \cong 0$, then $E \cong 0$.

Source statement: Let $f\colon Y \to X$ be a quasi-affine morphism of algebraic spaces with $Y$
quasi-compact quasi-separated and $X$ quasi-separated.  Then
$\mathbf{R}f_\ast\colon D_{\operatorname{qc}}(Y) \to D_{\operatorname{qc}}(X)$ is conservative
(i.e.\ $\mathbf{R}f_\ast E \cong 0$ implies $E\cong 0$). -/
theorem lem_quasi_affine_is_conservative {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : AlgebraicSpace.IsQuasiAffineHom f) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y)
    (hXqs : IsQuasiSeparatedSpace X) (E : D B S hS Y) (hE : Dqc Y E)
    (h : IsZero ((push f).obj E)) : IsZero E := by
  sorry

/-- **Lemma 3.3** (`lem:34`): let `X` be a quasi-separated algebraic space, `i : Spec k ⟶ X` a
representative of a point, and $E \in D_{\mathrm{qc}}(X)$.  If
$E \otimes^{\mathbf{L}} \mathbf{R}i_*\mathcal{O}_{\mathrm{Spec}(k)}$ lies in
$D^b_{\mathrm{qc}}(X)$, then $\mathbf{L}i^*E$ lies in $D^b_{\mathrm{qc}}(\mathrm{Spec}(k))$.

Source statement: Let $X$ be a quasi-separated algebraic space.  Suppose
$i\colon \operatorname{Spec}(k) \to X$ represents some $p\in |X|$.  If
$E\in D_{\operatorname{qc}}(X)$ satisfies
$E\otimes^{\mathbf{L}} \mathbf{R} i_\ast \mathcal{O}_{\operatorname{Spec}(k)}
\in D^b_{\operatorname{qc}}(X)$, then
$\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$. -/
theorem lem_34 {X : AlgebraicSpaces B S hS} (hX : IsQuasiSeparatedSpace X)
    (i : Representative X) (E : D B S hS X) (hE : Dqc X E)
    (h : Dbqc X (tensorObj E ((push i.hom).obj (IntegralTransform.structureObj i.space)))) :
    Dbqc i.space ((pull i.hom).obj E) := by
  sorry

/-- **Lemma 3.4** (`lem:45`): let `X` be a quasi-compact quasi-separated algebraic space,
$E \in D^b_{\mathrm{qc}}(X)$ pseudo-coherent, and `𝐑𝓗om(E, -)` a right adjoint of `- ⊗^L E` on
`D_qc(X)`.  If $\mathbf{L}i^*E$ lies in $D^b_{\mathrm{qc}}(\mathrm{Spec}(k))$ for every
representative `i : Spec k ⟶ X` of every point of `|X|`, then `𝐑𝓗om(E, A)` lies in
$D^b_{\mathrm{qc}}(X)$ for all $A \in D^b_{\mathrm{qc}}(X)$.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Choose
$E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent.  If
$\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for all
$i\colon \operatorname{Spec}(k) \to X$ that represents any $p\in |X|$, then
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,A)\in D^b_{\operatorname{qc}}(X)$ for all
$A\in D^b_{\operatorname{qc}}(X)$. -/
theorem lem_45 {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (E : (Dqc X).FullSubcategory)
    (hE : Dbqc X E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R)
    (h : ∀ i : Representative X, Dbqc i.space ((pull i.hom).obj E.obj))
    (A : (Dqc X).FullSubcategory) (hA : Dbqc X A.obj) : Dbqc X (R.obj A).obj := by
  sorry

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`): let `X` be a quasi-compact quasi-separated
algebraic space.  An object `E` of `D(X)` is perfect if and only if there is an étale presentation
`s : U ⟶ X`, a finitely presented étale surjective morphism from a scheme, with $\mathbf{L}s^*E$
perfect.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Then $E\in D(X)$ is
perfect if, and only if, there exists an \'{e}tale presentation $s\colon U \to X$ such that
$\mathbf{L}s^\ast E$ is perfect in $D(U)$. -/
theorem lem_perf_pullback_characterize {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E : D B S hS X) :
    Perf X E ↔
      ∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
        (∃ T : BigFppfOver B S hS, Nonempty (U ≅ AlgebraicGeometry.yonedaSpace B S hS T)) ∧
          IsEtale B S hS s.hom ∧ IsFinitePresentation B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            Perf U ((pull s).obj E) := by
  sorry

/-- **Lemma 3.5** (`lem:perf_pullback_characterize`), the second claim: let `s : U ⟶ X` be an étale
surjective morphism of algebraic spaces and `E ∈ D(X)`.  If $\mathbf{L}s^*E$ is perfect, then `E` is
perfect.

Source statement: Moreover, for any algebraic space $X$, any \'{e}tale surjective morphism
$s\colon U \to X$ of algebraic spaces and any $E\in D(X)$, if $\mathbf{L}s^\ast E$ is perfect in
$D(U)$, then $E$ is perfect. -/
theorem lem_perf_pullback_characterize_of_surjective {U X : AlgebraicSpaces B S hS} (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hs' : IsSurjective B S hS s.hom) (E : D B S hS X)
    (h : Perf U ((pull s).obj E)) : Perf X E := by
  sorry

/-- **Lemma 3.6** (`lem:61`): let `X` be a quasi-compact quasi-separated algebraic space,
$E \in D^b_{\mathrm{qc}}(X)$ pseudo-coherent, and `𝐑𝓗om(E, -)` a right adjoint of `- ⊗^L E` on
`D_qc(X)`.  If `𝐑𝓗om(E, Ri_*𝒪_{Spec k})` lies in $D^b_{\mathrm{qc}}(X)$ for every representative
`i : Spec k ⟶ X` of every point of `|X|`, then `E` is perfect.  The variable `hi` is the property
that `Ri_*𝒪_{Spec k}` lies in `D_qc(X)`, which always holds by Lemma 3.1.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Consider
$E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent.  If
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, \mathbf{R} i_\ast
\mathcal{O}_{\operatorname{Spec}(k)})\in D^b_{\operatorname{qc}}(X)$ for any $p\in |X|$ and for
$i\colon \operatorname{Spec}(k) \to X$ that represents $p$, then $E$ is perfect. -/
theorem lem_61 {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (E : (Dqc X).FullSubcategory)
    (hE : Dbqc X E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R)
    (h : ∀ (i : Representative X)
      (hi : Dqc X ((push i.hom).obj (IntegralTransform.structureObj i.space))),
        Dbqc X (R.obj ⟨_, hi⟩).obj) : Perf X E.obj := by
  sorry

/-- **Lemma 3.7** (`lem:pseudocoherence_affine_faithfully_flat_cover`): let `f : Y ⟶ X` be a
morphism of algebraic spaces and `E ∈ D(X)`.  If `E` is pseudo-coherent, or perfect, then so is
$\mathbf{L}f^*E$.  If $E \in D_{\mathrm{qc}}(X)$, `f` is flat, surjective and quasi-compact, and
$\mathbf{L}f^*E$ is pseudo-coherent, then `E` is pseudo-coherent.

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces and $E\in D(X)$.  If $E$
is pseudocoherent (resp.\ $\operatorname{Perf}(X)$), then $\mathbf{L}f^\ast E$ is pseudocoherent
(resp.\ $\mathbf{L}f^\ast E\in \operatorname{Perf}(Y)$).  Additionally, if
$E\in D_{\operatorname{qc}}(X)$ and $f$ is flat, surjective and quasi-compact, then $E$ is
pseudocoherent whenever $\mathbf{L}f^\ast E$ is pseudocoherent. -/
theorem lem_pseudocoherence_affine_faithfully_flat_cover {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (E : D B S hS X) :
    (DCAG.AlgebraicSpace.IsPseudoCoherent X E → DCAG.AlgebraicSpace.IsPseudoCoherent
      Y ((pull f).obj E)) ∧
      (Perf X E → Perf Y ((pull f).obj E)) ∧
      (Dqc X E → IsFlatHom f → IsSurjective B S hS f.hom → IsQuasiCompact B S hS f.hom →
        DCAG.AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E) →
          DCAG.AlgebraicSpace.IsPseudoCoherent X E) := by
  sorry

/-- **Lemma 3.8** (`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`): let `X` be
an algebraic space, `p ∈ |X|`, and `E` a pseudo-coherent complex on `X`.  Then $\mathbf{L}i^*E$
lies in $D^b_{\mathrm{coh}}$ for some representative `i` of `p` if and only if it does for every
representative of `p`.

Source statement: Let $X$ be an algebraic space.  Fix $p\in |X|$.  For any pseudocoherent complex
$E$ on $X$, the following are equivalent: (1) $\mathbf{L}i^\ast E\in D^b_{\operatorname{coh}}(k)$
for some $i\colon \operatorname{Spec}(k) \to X$ that represents $p$
(2) $\mathbf{L}t^\ast E\in D^b_{\operatorname{coh}}(L)$ for any
$t\colon \operatorname{Spec}(L) \to X$ that represents $p$. -/
theorem lem_pullback_is_perfect_iff_for_some_or_all_in_equivalence_class
    {X : AlgebraicSpaces B S hS} (p : Pts X) (E : D B S hS X)
    (hE : DCAG.AlgebraicSpace.IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ t : Representative X, t.Represents p → DbCoh t.space ((pull t.hom).obj E) := by
  sorry

/-- **Lemma 3.9** (`lem:pullback_is_perfect_iff_closed_pt`): let `X` be a quasi-compact
quasi-separated algebraic space, `p ∈ |X|`, and $E \in D^b_{\mathrm{qc}}(X)$ pseudo-coherent.  Then
$\mathbf{L}i^*E$ lies in $D^b_{\mathrm{coh}}$ for some representative `i` of `p` if and only if
$\mathbf{L}t^*E$ does for every representative `t` of every generalization `q` of `p`.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Let $p\in |X|$.  For
any $E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent, the following are equivalent:
(1) $\mathbf{L}i^\ast E\in D^b_{\operatorname{coh}}(k)$ for some
$i\colon \operatorname{Spec}(k) \to X$ that represents $p$
(2) $\mathbf{L}t^\ast E\in D^b_{\operatorname{coh}}(L)$ for any
$t\colon \operatorname{Spec}(L) \to X$ that represents a $q\in |X|$ which is a generalization of $p$
(i.e.\ $p\in \overline{\{q\}}$). -/
theorem lem_pullback_is_perfect_iff_closed_pt {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (p : Pts X) (E : D B S hS X)
    (hE : Dbqc X E) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ q : Pts X, p ∈ closure ({q} : Set (Pts X)) → ∀ t : Representative X, t.Represents q →
        DbCoh t.space ((pull t.hom).obj E) := by
  sorry

/-- **Proposition 3.12** (`prop:perfectness`): let `X` be a quasi-compact quasi-separated algebraic
space, $E \in D^b_{\mathrm{qc}}(X)$ pseudo-coherent, and `𝐑𝓗om(E, -)` a right adjoint of `- ⊗^L E`
on `D_qc(X)`.  The nine conditions of the source statement are equivalent.  In the last one, `hi` is
the property that `Ri_*𝒪_{Spec k}` lies in `D_qc(X)`, which always holds by Lemma 3.1.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  For any
$E\in D^b_{\operatorname{qc}}(X)$ pseudocoherent, the following are equivalent: (1) $E$ is perfect
(2) $E$ has finite flat dimension
(3) $E\otimes^{\mathbf{L}} \mathbf{R} i_\ast \mathcal{O}_{\operatorname{Spec}(k)}
\in D^b_{\operatorname{qc}}(X)$ for all $i\colon \operatorname{Spec}(k) \to X$ that represents any
$p\in |X|$ (4) $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for all
$i\colon \operatorname{Spec}(k) \to X$ that represents any $p\in |X|$ (5) for any $p\in |X|$ there
exists a representative  $i\colon \operatorname{Spec}(k) \to X$ such that
$\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$
(6) $\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for any
$i\colon \operatorname{Spec}(k) \to X$ that represents any closed $p\in |X|$ (7) for any closed
$p\in |X|$  there exists a representative $i\colon \operatorname{Spec}(k) \to X$ such that
$\mathbf{L}i^\ast E\in D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$
(8) $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,A)\in D^b_{\operatorname{qc}}(X)$ for all
$A\in D^b_{\operatorname{qc}}(X)$ (9) $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,
\mathbf{R} i_\ast \mathcal{O}_{\operatorname{Spec}(k)})\in D^b_{\operatorname{qc}}(X)$ for all
$i\colon \operatorname{Spec}(k) \to X$ that represents any $p\in |X|$. -/
theorem prop_perfectness {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (E : (Dqc X).FullSubcategory)
    (hE : Dbqc X E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R) :
    List.TFAE
      [Perf X E.obj,
        Perfectness.HasFiniteFlatDimension X E.obj,
        ∀ i : Representative X,
          Dbqc X (tensorObj E.obj ((push i.hom).obj (IntegralTransform.structureObj i.space))),
        ∀ i : Representative X, Dbqc i.space ((pull i.hom).obj E.obj),
        ∀ p : Pts X, ∃ i : Representative X, i.Represents p ∧
          Dbqc i.space ((pull i.hom).obj E.obj),
        ∀ i : Representative X, IsClosedPt i.point → Dbqc i.space ((pull i.hom).obj E.obj),
        ∀ p : Pts X, IsClosedPt p → ∃ i : Representative X, i.Represents p ∧
          Dbqc i.space ((pull i.hom).obj E.obj),
        ∀ A : (Dqc X).FullSubcategory, Dbqc X A.obj → Dbqc X (R.obj A).obj,
        ∀ (i : Representative X)
          (hi : Dqc X ((push i.hom).obj (IntegralTransform.structureObj i.space))),
            Dbqc X (R.obj ⟨_, hi⟩).obj] := by
  sorry

/-- **Proposition 3.12** (`prop:perfectness`), the implication (4) ⇒ (1) for `X` not necessarily
quasi-separated: let `X` be a quasi-compact algebraic space and $E \in D^b_{\mathrm{qc}}(X)$
pseudo-coherent.  If
$\mathbf{L}i^*E$ lies in $D^b_{\mathrm{qc}}(\mathrm{Spec}(k))$ for every representative `i` of every
point, then `E` is perfect.

Source statement: Moreover, (4) $\implies$ (1) holds for every quasi-compact algebraic space $X$ and
every pseudocoherent $E\in D^b_{\operatorname{qc}}(X)$. -/
theorem prop_perfectness_of_fibres {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : D B S hS X) (hE : Dbqc X E)
    (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E)
    (h : ∀ i : Representative X, Dbqc i.space ((pull i.hom).obj E)) : Perf X E := by
  sorry

/-- **Proposition 3.12** (`prop:perfectness`), the last claim: let `f : Y ⟶ X` be a flat surjective
morphism of Noetherian algebraic spaces and $E \in D_{\mathrm{qc}}(X)$.  If $\mathbf{L}f^*E$ is
perfect, then `E` is perfect.

Source statement: Lastly, let $f\colon Y \to X$ be a flat surjective morphism of Noetherian
algebraic spaces and $E\in D_{\operatorname{qc}}(X)$.  If
$\mathbf{L}f^\ast E\in \operatorname{Perf}(Y)$, then $E\in \operatorname{Perf}(X)$. -/
theorem prop_perfectness_descent {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (hE : Dqc X E)
    (h : Perf Y ((pull f).obj E)) : Perf X E := by
  sorry

/-! ### Section 4: relatively perfect complexes -/

/-- **Remark 4.2 (1)** (`rmk:relative_perfects1`): let `f : Y ⟶ X` be a morphism of algebraic
spaces. Every `f`-perfect object of $D(\mathcal{O}_Y)$ lies in $D^b_{\mathrm{qc}}(Y)$.

Source statement: Any object $E\in D_{\operatorname{qc}}(Y)$ which is $f$-perfect belongs to
$D^b_{\operatorname{qc}}(Y)$. -/
theorem rmk_relative_perfects1 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)
    (hE : DCAG.RelativelyPerfect.IsRelativelyPerfect f E) : Dbqc Y E := by
  sorry

/-- **Remark 4.2 (3)** (`rmk:relative_perfects3`): let `f : Y ⟶ X` be a morphism of algebraic spaces
and $E \in D_{\mathrm{qc}}(Y)$.  Then `E` is `f`-perfect if and only if there are integers `a`, `b`
such that $\mathcal{H}^j(E \otimes^{\mathbf{L}} \mathbf{L}f^*M) = 0$ for every `j ∉ [a, b]` and
every quasi-coherent module `M` on `X`.  The statement has no hypothesis on `X` and `Y`.

Source statement: Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  We claim that any $E\in D_{\operatorname{qc}}(Y)$ is $f$-perfect if, and only if, there
exists $[a,b]\subseteq \mathbb{Z}$ such that $\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast
M)\cong 0$ for all $j\not\in [a,b]$ and $M\in \operatorname{Qcoh}(X)$. -/
theorem rmk_relative_perfects3 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)
    (hE : Dqc Y E) :
    DCAG.RelativelyPerfect.IsRelativelyPerfect f E ↔
      ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M → ∀ j ∉ Set.Icc a b,
        IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
          (tensorObj E ((pull f).obj
            ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M)))) := by
  sorry

/-- **Remark 4.2 (4)** (`rmk:relative_perfects4`): let `f : Y ⟶ X` be a morphism of algebraic spaces
with `Y` quasi-compact.  The following are equivalent: `f` has finite tor-dimension; $\mathcal{O}_Y$
is `f`-perfect; every perfect complex on `Y` is `f`-perfect.

Source statement: Recall that a morphism $f\colon Y\to X$ of quasi-compact quasi-separated algebraic
spaces has finite tor-dimension if there exists $[a,b]\subseteq \mathbb{Z}$ such that
$\mathcal{H}^j (\mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$ and $M\in
\operatorname{Qcoh}(X)$. Hence, by \eqref{rmk:relative_perfects3}, $\mathcal{O}_Y$ is $f$-perfect
if, and only if, $f$ has finite tor-dimension.  In such a case, it follows from
\Cref{prop:perfectness} that every perfect complex on $Y$ is $f$-perfect.  Conversely, if every
perfect complex on $Y$ is $f$-perfect, then so is $\mathcal{O}_Y$, and hence $f$ is of finite
tor-dimension. -/
theorem rmk_relative_perfects4 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    List.TFAE
      [HasGlobalFiniteTorDimension f, DCAG.RelativelyPerfect.IsRelativelyPerfect f
        (IntegralTransform.structureObj Y),
        ∀ P : D B S hS Y, Perf Y P → DCAG.RelativelyPerfect.IsRelativelyPerfect f P] := by
  sorry

/-- **Lemma 4.3** (`lem:finite_coh_dim_implies_restriction_to_bounded`): let `f : Y ⟶ X` be a
quasi-compact quasi-separated morphism of algebraic spaces with `X` quasi-compact.  Then
$\mathbf{R}f_*$ maps $D^b_{\mathrm{qc}}(Y)$ into $D^b_{\mathrm{qc}}(X)$.

Source statement: Let $f\colon Y \to X$ be a quasi-compact quasi-separated morphism of algebraic
spaces with $X$ quasi-compact.  Then
$\mathbf{R}f_\ast D^b_{\operatorname{qc}}(Y)\subseteq D^b_{\operatorname{qc}}(X)$. -/
theorem lem_finite_coh_dim_implies_restriction_to_bounded {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : D B S hS Y) (hE : Dbqc Y E) :
    Dbqc X ((push f).obj E) := by
  sorry

/-- **Lemma 4.4** (`lem:quasi_affine_reflects_boundedness`): let `f : Y ⟶ X` be a quasi-affine
morphism of quasi-compact quasi-separated algebraic spaces, and $E \in D_{\mathrm{qc}}(Y)$.  If
$\mathbf{R}f_*E$ lies in $D^b_{\mathrm{qc}}(X)$, then `E` lies in $D^b_{\mathrm{qc}}(Y)$.

Source statement: Let $f\colon Y \to X$ be a quasi-affine morphism of quasi-compact quasi-separated
algebraic spaces.  If $E\in D_{\operatorname{qc}}(Y)$ satisfies
$\mathbf{R}f_\ast E \in D^b_{\operatorname{qc}}(X)$, then $E\in D^b_{\operatorname{qc}}(Y)$. -/
theorem lem_quasi_affine_reflects_boundedness {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hf : DCAG.AlgebraicSpace.IsQuasiAffineHom f) (E : D B S hS Y)
    (hE : Dqc Y E) (hE' : Dbqc X ((push f).obj E)) :
    Dbqc Y E := by
  sorry

/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`): consider a fibered square
of quasi-compact quasi-separated algebraic spaces with sides `f : Y ⟶ X`, `s : U ⟶ X`, `s' : W ⟶ Y`,
`f' : W ⟶ U`, where `s` is flat and quasi-affine.  If `E` is `f`-perfect, then $\mathbf{L}(s')^*E$
is `f'`-perfect.  The square is tor-independent because `s` is flat; that `W` is quasi-compact and
quasi-separated is not a hypothesis.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  Suppose that $s\colon U\to X$ is a flat quasi-affine morphism from a quasi-compact
quasi-separated algebraic space.  Consider the tor-independent fibered square [...].  If
$E\in D_{\operatorname{qc}}(Y)$ is $f$-perfect, then $\mathbf{L}(s^\prime)^\ast E$ is
$f^\prime$-perfect. -/
theorem prop_relative_perfect_smooth_locality_ascent {X Y U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsQuasiSeparatedSpace U)
    (hs : IsFlatHom s) (hs' : DCAG.AlgebraicSpace.IsQuasiAffineHom s) (E : D B S hS Y)
    (hE : DCAG.RelativelyPerfect.IsRelativelyPerfect f E) :
      DCAG.RelativelyPerfect.IsRelativelyPerfect f' ((pull s').obj E) := by
  sorry

/-- **Proposition 4.6** (`prop:relative_perfect_smooth_locality_descent`): consider a fibered square
of algebraic spaces with sides `f : Y ⟶ X`, `s : U ⟶ X`, `s' : W ⟶ Y`, `f' : W ⟶ U`, where `s` is
flat and surjective, and let $E \in D_{\mathrm{qc}}(Y)$.  If $\mathbf{L}(s')^*E$ is `f'`-perfect,
then `E` is `f`-perfect.

Source statement: Let $f\colon Y\to X$ be a morphism of algebraic spaces.  Suppose that
$s\colon U\to X$ is a flat surjective morphism of algebraic spaces.  Consider the fibered square
[...].  If $\mathbf{L}(s^\prime)^\ast E$ is $f^\prime$-perfect where
$E\in D_{\operatorname{qc}}(Y)$, then $E$ is $f$-perfect. -/
theorem prop_relative_perfect_smooth_locality_descent {X Y U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s) (hs : IsFlatHom s)
    (hs' : IsSurjective B S hS s.hom) (E : D B S hS Y) (hE : Dqc Y E)
    (h : DCAG.RelativelyPerfect.IsRelativelyPerfect f' ((pull s').obj E)) :
      DCAG.RelativelyPerfect.IsRelativelyPerfect f E := by
  sorry

/-- **Corollary 4.7** (`cor:smooth_locally_f_perfect_implies_f_perfect`): let `f : Y ⟶ X` be a
morphism of algebraic spaces with `X` quasi-compact quasi-separated and `Y` quasi-compact, and let
$E \in D_{\mathrm{qc}}(Y)$.  If $\mathbf{L}q^*E$ is `g`-perfect for all flat surjective morphisms
`p : U ⟶ X`, `q : V ⟶ Y` from quasi-compact quasi-separated schemes and all `g : V ⟶ U` with
`q ≫ f = g ≫ p`, then `E` is `f`-perfect.

Source statement: Let $f\colon Y\to X$ be a morphism of algebraic spaces with $X$ quasi-compact
quasi-separated and $Y$ quasi-compact.  Choose $E\in D_{\operatorname{qc}}(Y)$.  Assume
$\mathbf{L}q^\ast E$ is $g$-perfect for every commutative diagram [...] where $p$ and $q$ are flat
surjective morphisms from quasi-compact quasi-separated schemes.  Then $E$ is $f$-perfect. -/
theorem cor_smooth_locally_f_perfect_implies_f_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (E : D B S hS Y) (hE : Dqc Y E)
    (h : ∀ (U V : BigFppfOver B S hS) (p : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X)
      (q : AlgebraicGeometry.yonedaSpace B S hS V ⟶ Y)
      (g : AlgebraicGeometry.yonedaSpace B S hS V ⟶ AlgebraicGeometry.yonedaSpace B S hS U),
      q ≫ f = g ≫ p →
      CompactSpace ((BigFppfOver.toScheme B S hS).obj U) →
      QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) →
      CompactSpace ((BigFppfOver.toScheme B S hS).obj V) →
      QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj V) →
      IsFlatHom p → IsSurjective B S hS p.hom → IsFlatHom q → IsSurjective B S hS q.hom →
      DCAG.RelativelyPerfect.IsRelativelyPerfect g ((pull q).obj E)) :
    DCAG.RelativelyPerfect.IsRelativelyPerfect f E := by
  sorry

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`): let `f : Y ⟶ X` be a morphism of
algebraic spaces with `X` quasi-compact quasi-separated, and let $E \in D_{\mathrm{qc}}(Y)$.
Consider the condition that $\mathbf{L}q^*E$ is `g`-perfect for all étale surjective morphisms `p :
U ⟶ X`, `q : V ⟶ Y` from quasi-compact quasi-separated schemes and all `g : V ⟶ U` with `q ≫ f = g ≫
p`.  If `f` is quasi-compact and quasi-separated, then `E` is `f`-perfect if and only if the
condition holds. If `Y` is quasi-compact, the condition implies that `E` is `f`-perfect.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Consider a
quasi-compact quasi-separated morphism $f\colon Y\to X$ of algebraic spaces.  Then
$E\in D_{\operatorname{qc}}(Y)$ is $f$-perfect if, and only if, $\mathbf{L}q^\ast E$ is $g$-perfect
for every commutative diagram [...] where $p$ and $q$ are \'{e}tale surjective morphisms from
quasi-compact quasi-separated schemes.  Moreover, for $X$ as above, the `if' direction holds for any
morphism $f\colon Y \to X$ of algebraic spaces with $Y$ quasi-compact. -/
theorem thm_relative_perf_iff_smooth_locally {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E : D B S hS Y) (hE : Dqc Y E) :
    letI étaleLocally : Prop :=
      ∀ (U V : BigFppfOver B S hS) (p : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X)
        (q : AlgebraicGeometry.yonedaSpace B S hS V ⟶ Y)
        (g : AlgebraicGeometry.yonedaSpace B S hS V ⟶ AlgebraicGeometry.yonedaSpace B S hS U),
        q ≫ f = g ≫ p →
        CompactSpace ((BigFppfOver.toScheme B S hS).obj U) →
        QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) →
        CompactSpace ((BigFppfOver.toScheme B S hS).obj V) →
        QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj V) →
        IsEtale B S hS p.hom → IsSurjective B S hS p.hom → IsEtale B S hS q.hom →
        IsSurjective B S hS q.hom → DCAG.RelativelyPerfect.IsRelativelyPerfect g
          ((pull q).obj E)
    (IsQuasiCompact B S hS f.hom → IsQuasiSeparated B S hS f.hom →
        (DCAG.RelativelyPerfect.IsRelativelyPerfect f E ↔ étaleLocally)) ∧
      (IsQuasiCompactSpace B S hS Y.1 → étaleLocally →
        DCAG.RelativelyPerfect.IsRelativelyPerfect f E) := by
  sorry

/-! ### Section 5: relatively quasi-perfect complexes -/

/-- **Remark 5.2** (`rmk:quasi-perfect_morphisms`): a morphism `f : Y ⟶ X` of algebraic spaces is
quasi-perfect if and only if $\mathcal{O}_Y$ is `f`-quasi-perfect.

Source statement: Recall that $f$ is quasi-perfect if $\mathbf{R}f_\ast$ sends perfect complexes to
perfect complexes.  Hence, $f$ is quasi-perfect if, and only if, $\mathcal{O}_Y$ is
$f$-quasi-perfect. -/
theorem rmk_quasi_perfect_morphisms {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) :
    IsQuasiPerfectHom f ↔ IsQuasiPerfect f (IntegralTransform.structureObj Y) := by
  sorry

/-- **Lemma 5.3** (`lem:quasi-perfect_bounded`): let `f : Y ⟶ X` be a morphism of quasi-compact
quasi-separated algebraic spaces and `E` an `f`-quasi-perfect object.  Then
$E \otimes^{\mathbf{L}} Q$ is `f`-quasi-perfect for every perfect `Q`.  Suppose that `E` is
pseudo-coherent.  Then the derived sheaf Hom from `E` to $f^\times P$ lies in $D^b_{\mathrm{qc}}(Y)$
for every `P` in $D^b_{\mathrm{qc}}(X)$; and if `Y` is Noetherian and $f^\times\mathcal{O}_X$ has
coherent cohomology, the derived sheaf Hom from `E` to $f^\times\mathcal{O}_X$ is pseudo-coherent
and lies in $D^b_{\mathrm{coh}}(Y)$.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  If $E$ is $f$-quasi-perfect, then $E\otimes^{\mathbf{L}} Q$ is $f$-quasi-perfect for all
$Q\in \operatorname{Perf}(Y)$.  Moreover, if $E$ is $f$-quasi-perfect and pseudocoherent, then
$\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, f^\times P)\in D^b_{\operatorname{qc}}(Y)$
for all $P\in D^b_{\operatorname{qc}}(X)$.  Lastly, if $f^\times \mathcal{O}_X$ has coherent
cohomology and $Y$ is Noetherian, then $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E,
f^\times \mathcal{O}_X)$ is pseudocoherent (and hence, is in $D^b_{\operatorname{coh}}(Y)$). -/
theorem lem_quasi_perfect_bounded {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : D B S hS Y)
    (hE : IsQuasiPerfect f E) :
    (∀ Q : D B S hS Y, Perf Y Q → IsQuasiPerfect f (tensorObj E Q)) ∧
      (DCAG.AlgebraicSpace.IsPseudoCoherent Y E →
        (∀ P : (Dqc X).FullSubcategory, Dbqc X P.obj →
          Dbqc Y (sheafHomObj E ((upperTimes f hf).obj P).obj)) ∧
        (IsNoetherianSpace Y →
          DerivedCategoryB.derivedCategoryB (coh Y)
            ((upperTimes f hf).obj (structureQcObj X)).obj →
          DCAG.AlgebraicSpace.IsPseudoCoherent Y
            (sheafHomObj E ((upperTimes f hf).obj (structureQcObj X)).obj) ∧
            DbCoh Y (sheafHomObj E ((upperTimes f hf).obj (structureQcObj X)).obj))) := by
  sorry

/-- **Lemma 5.4** (`lem:neeman2023cor5_10`): let `f₁ : Y₁ ⟶ T`, `f₂ : Y₂ ⟶ T` be morphisms of
quasi-compact quasi-separated algebraic spaces with projections `p₁`, `p₂` of $Y_1 \times_T Y_2$,
and let `P₁`, `P₂` be compact generators of $D_{\mathrm{qc}}(Y_1)$, $D_{\mathrm{qc}}(Y_2)$.  Then
$\mathbf{L}p_1^*P_1 \otimes^{\mathbf{L}} \mathbf{L}p_2^*P_2$ is a compact generator of
$D_{\mathrm{qc}}(Y_1 \times_T Y_2)$.

Source statement: Let $f_i\colon Y_i \to S$ be morphisms of quasi-compact quasi-separated algebraic
spaces.  If $P_i$ compactly generates $D_{\operatorname{qc}}(Y_i)$ for each $i$, then
$D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is compactly generated by
$\mathbf{L}g_1^\ast P_1 \otimes^{\mathbf{L}} \mathbf{L}g_2^\ast P_2$ where
$g_i\colon Y_1\times_{S} Y_2 \to Y_i$ are the natural projections. -/
theorem lem_neeman2023cor5_10 {T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T)
    (hTqc : IsQuasiCompactSpace B S hS T.1) (hTqs : IsQuasiSeparatedSpace T)
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsQuasiSeparatedSpace Y₂)
    (P₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2)
    (P₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2)
    (hP₁ : IsCompactGeneratorQc P₁) (hP₂ : IsCompactGeneratorQc P₂) :
    IsCompactGeneratorQc ((tensorQcRight ((pullQc (pullback.snd f₁ f₂)).obj P₂)).obj
      ((pullQc (pullback.fst f₁ f₂)).obj P₁)) := by
  sorry

/-- **Proposition 5.6** (`prop:preservation_of_perfect`): let `f₁`, `f₂` be morphisms of
quasi-compact quasi-separated algebraic spaces with target `S'`, and `p₂` the second projection of
$Y_1 \times_{S'} Y_2$.  An object `E` of $D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ is
`p₂`-quasi-perfect if and only if `Φ_E` maps `Perf(Y₁)` into `Perf(Y₂)`.

Source statement: Let $S$ be a quasi-compact quasi-separated algebraic space.  Suppose
$f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ are morphisms of quasi-compact quasi-separated
algebraic spaces.  Denote by $p_i\colon Y_1 \times_{S} Y_2 \to Y_i$ the natural projection.  For any
$E\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$, the following are equivalent: (1) $E$ is
$p_2$-quasi-perfect (2)
$\Phi_E (\operatorname{Perf}(Y_1))\subseteq \operatorname{Perf}(Y_2)$. -/
theorem prop_preservation_of_perfect {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hS'qc : IsQuasiCompactSpace B S hS S'.1)
    (hS'qs : IsQuasiSeparatedSpace S')
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsQuasiSeparatedSpace Y₂)
    (E : D B S hS (Limits.pullback f₁ f₂)) (hE : Dqc _ E) :
    IsQuasiPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A) := by
  sorry

/-- **Lemma 5.7** (`lem:f_perf_implies_perf_preserved`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces and `E` a pseudo-coherent object of $D_{\mathrm{qc}}(Y)$.  If `E` is
`f`-perfect, then it is `f`-quasi-perfect.

Source statement: Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces.  Let
$E\in D_{\operatorname{qc}}(Y)$ be pseudocoherent.  If $E$ is $f$-perfect, then $E$ is
$f$-quasi-perfect. -/
theorem lem_f_perf_implies_perf_preserved {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (E : D B S hS Y) (hE : DCAG.AlgebraicSpace.IsPseudoCoherent Y E)
    (hE' : DCAG.RelativelyPerfect.IsRelativelyPerfect f E) :
    IsQuasiPerfect f E := by
  sorry

open Polynomial in
/-- **Example 5.8** (`ex:relative_perfect_and_quasi_do_not_coincide`): let `k` be a field with
`Spec k` in the site.  For every morphism `f : Y ⟶ Spec k` of algebraic spaces, $\mathcal{O}_Y$ is
`f`-perfect.  The structure morphism of the affine line over `k` is not proper, and the structure
sheaf of the affine line is not quasi-perfect relative to it.

The hypothesis `hA` follows from `hk`
(`DCAG.RelativelyQuasiPerfect.contains_spec_polynomial`).

Source statement: The two notions of $f$-perfect and $f$-quasi-perfectness do not coincide in
general.  For example, any morphism to a field has structure sheaves being $f$-perfect.  However, if
the morphism is not proper, structure sheaves need not be $f$-quasi-perfect. -/
theorem ex_relative_perfect_and_quasi_do_not_coincide (k : Type u) [Field k]
    (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)
    (hA : B.Contains (Spec (.of k[X]))) :
    (∀ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ AlgebraicSpace.fieldSpace hS hk σ),
        DCAG.RelativelyPerfect.IsRelativelyPerfect f (IntegralTransform.structureObj Y)) ∧
      letI A : BigFppfOver B S hS :=
        Over.mk (⟨Spec.map (CommRingCat.ofHom (C : k →+* k[X])) ≫ σ⟩ : B.obj hA ⟶ B.obj hS)
      ∀ g : A ⟶ AlgebraicSpace.fieldObject hS hk σ,
        (BigFppfOver.toScheme B S hS).map g = Spec.map (CommRingCat.ofHom (C : k →+* k[X])) →
        ¬ IsProperHom (representedSpaceMap B S hS g) ∧
          ¬ IsQuasiPerfect (representedSpaceMap B S hS g)
              (IntegralTransform.structureObj (AlgebraicGeometry.yonedaSpace B S hS A)) := by
  sorry

/-- **Lemma 5.9** (`lem:neeman23lem5_3`): let `f : Y ⟶ X` be a morphism of quasi-compact
quasi-separated algebraic spaces and $E \in D_{\mathrm{qc}}(Y)$.  For right adjoints
$H = \mathbf{R}\mathcal{H}\mathit{om}(E, -)$ of $- \otimes^{\mathbf{L}} E$ on $D_{\mathrm{qc}}(Y)$
and $H' = \mathbf{R}\mathcal{H}\mathit{om}(\mathbf{R}f_*E, -)$ of $- \otimes^{\mathbf{L}}
\mathbf{R}f_*E$ on $D_{\mathrm{qc}}(X)$, there is an isomorphism $\mathbf{R}f_* H(f^\times P) \cong
H'(P)$, natural in $P \in D_{\mathrm{qc}}(X)$.

Source statement: Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  For any $E\in D_{\operatorname{qc}}(Y)$ and $P\in D_{\operatorname{qc}}(X)$, there exists
an isomorphism $\mathbf{R}f_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E ,f^\times P)
\cong \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}( \mathbf{R}f_\ast E, P)$. -/
theorem lem_neeman23lem5_3 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory}
    (adjE : tensorQcRight E ⊣ H) {H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjE' : tensorQcRight ((pushQc f hf.qc hf.qs).obj E) ⊣ H') :
    Nonempty (upperTimes f hf ⋙ H ⋙ pushQc f hf.qc hf.qs ≅ H') := by
  sorry

/-- **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`): let `f : Y ⟶ X` be a morphism
of quasi-compact quasi-separated algebraic spaces and `E` an `f`-quasi-perfect pseudo-coherent
object of $D_{\mathrm{qc}}(Y)$, with a right adjoint $H = \mathbf{R}\mathcal{H}\mathit{om}(E, -)$ of
$- \otimes^{\mathbf{L}} E$.  Then $H(f^\times P)$ is `f`-quasi-perfect for every perfect `P`.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  Consider an $f$-quasi-perfect pseudocoherent complex $E$ on $Y$.  Then
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^\times P)$ is $f$-quasi-perfect for all
$P\in \operatorname{Perf}(X)$. -/
theorem lem_Ballard_relative_perf_implies_dual_is_such {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    (hE : IsQuasiPerfect f E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (P : (Dqc X).FullSubcategory) (hP : Perf X P.obj) :
    IsQuasiPerfect f (H.obj ((upperTimes f hf).obj P)).obj := by
  sorry

/-- **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces and $E \in D_{\mathrm{qc}}(Y)$, with a right adjoint
$H = \mathbf{R}\mathcal{H}\mathit{om}(E, -)$ of $- \otimes^{\mathbf{L}} E$.  Then `E` is
`f`-quasi-perfect if and only if the functor $H(f^\times(-))$ preserves small coproducts.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  For any $E\in D_{\operatorname{qc}}(Y)$, $E$ is $f$-quasi-perfect if, and only if,
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times (-))\colon
D_{\operatorname{qc}}(X) \to D_{\operatorname{qc}}(Y)$ preserves small coproducts. -/
theorem lem_f_quasi_perfect_via_small_coproducts {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H) :
    IsQuasiPerfect f E.obj ↔
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (upperTimes f hf ⋙ H) := by
  sorry

/-- **Proposition 5.12**
(`prop:stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor`): let `f : Y ⟶ X` be a
morphism of quasi-compact quasi-separated algebraic spaces and $E \in D_{\mathrm{qc}}(Y)$ an
`f`-quasi-perfect object, with a right adjoint $H = \mathbf{R}\mathcal{H}\mathit{om}(E, -)$ of
$E \otimes^{\mathbf{L}} -$.  There is a family of morphisms
$c_{G,A} \colon H(f^\times G) \otimes^{\mathbf{L}} \mathbf{L}f^*A \to
H(f^\times(G \otimes^{\mathbf{L}} A))$, for `G`, `A` in $D_{\mathrm{qc}}(X)$, such that

* $c_{G,A}$ is the only morphism for which the projection map
  $\mathbf{R}f_*(E \otimes H(f^\times G)) \otimes A \to
  \mathbf{R}f_*(E \otimes H(f^\times G) \otimes \mathbf{L}f^*A)$, followed by
$\mathbf{R}f_*(E \otimes c_{G,A})$ and the counit of $\mathbf{R}f_*(E \otimes -) \dashv H f^\times$
at $G \otimes A$, is the tensor product of the counit at `G` with `A`;
* $c$ is natural in `G` and in `A`;
* every $c_{G,A}$ is an isomorphism.

The counit is that of $E \otimes^{\mathbf{L}} - \dashv H$ followed by that of
$\mathbf{R}f_* \dashv f^\times$.  The letter `A` stands for `B` in [GL26].

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect, then for all
$G,B\in D_{\operatorname{qc}}(X)$ the canonical morphism
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times G) \otimes^{\mathbf{L}}
\mathbf{L}f^\ast B \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E, f^\times
(G\otimes^{\mathbf{L}} B))$, which is natural in $G$ and $B$, is an isomorphism. -/
theorem prop_stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    (hE : IsQuasiPerfect f E.obj)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQc E ⊣ H) :
    ∃ c : ∀ G A : (Dqc X).FullSubcategory,
        (tensorQcRight ((pullQc f).obj A)).obj (H.obj ((upperTimes f hf).obj G)) ⟶
          H.obj ((upperTimes f hf).obj ((tensorQcRight A).obj G)),
      (∀ G A c', c' = c G A ↔
        smallEtaleProjectionFormulaMap B S hS f
            ((tensorQc E).obj (H.obj ((upperTimes f hf).obj G))).obj A.obj ≫
          (push f).map ((smallEtaleDerivedTensorAssociator Y E.obj
              (H.obj ((upperTimes f hf).obj G)).obj ((pull f).obj A.obj)).hom ≫
            ((tensorQc E).map c' ≫ adjE.counit.app _).hom) ≫
          ((upperTimesAdj f hf).counit.app _).hom =
        ((tensorQcRight A).map ((pushQc f hf.qc hf.qs).map (adjE.counit.app _) ≫
          (upperTimesAdj f hf).counit.app G)).hom) ∧
      (∀ {G G' : (Dqc X).FullSubcategory} (g : G ⟶ G') (A : (Dqc X).FullSubcategory),
        (tensorQcRight ((pullQc f).obj A)).map (H.map ((upperTimes f hf).map g)) ≫ c G' A =
          c G A ≫ H.map ((upperTimes f hf).map ((tensorQcRight A).map g))) ∧
      (∀ (G : (Dqc X).FullSubcategory) {A A' : (Dqc X).FullSubcategory} (a : A ⟶ A'),
        (tensorQc (H.obj ((upperTimes f hf).obj G))).map ((pullQc f).map a) ≫ c G A' =
          c G A ≫ H.map ((upperTimes f hf).map ((tensorQc G).map a))) ∧
      ∀ G A, IsIso (c G A) := by
  sorry

/-- **Lemma 5.13** (`lem:zero_iff_pushforward_zero`): let `f : Y ⟶ X` be a morphism of quasi-compact
quasi-separated algebraic spaces, `P` a compact generator of $D_{\mathrm{qc}}(Y)$, and `E` an object
of $D_{\mathrm{qc}}(Y)$.  Then `E` is zero if and only if
$\mathbf{R}f_*(E \otimes^{\mathbf{L}} P)$ is zero.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  Let $P\in D_{\operatorname{qc}}(Y)$ be a compact generator.  Then
$E\in D_{\operatorname{qc}}(Y)$ is the zero object if, and only if,
$\mathbf{R}f_\ast (E\otimes^{\mathbf{L}} P)\cong 0$. -/
theorem lem_zero_iff_pushforward_zero {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) (hP : IsCompactGeneratorQc P)
    (E : D B S hS Y) (hE : Dqc Y E) :
    IsZero E ↔ IsZero ((push f).obj (tensorObj E (qcObj P))) := by
  sorry

/-- **Lemma 5.14** (`lem:upper_shriek_preserves_Dplusqc`): let `f : Y ⟶ X` be a separated morphism
of finite presentation of Noetherian algebraic spaces.  For every compactification $f = p \circ j$
of `f`, the functor $f^! = \mathbf{L}j^* \circ p^\times$ maps $D^+_{\mathrm{qc}}(X)$ into
$D^+_{\mathrm{qc}}(Y)$.

Source statement: Let $f\colon Y\to X$ be a separated finitely presented morphism of Noetherian
algebraic spaces.  Then
$f^! (D^+_{\operatorname{qc}}(X))\subseteq D^+_{\operatorname{qc}}(Y)$. -/
theorem lem_upper_shriek_preserves_Dplusqc {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsSeparated B S hS f.hom)
    (hf' : IsFinitePresentation B S hS f.hom) (c : DCAG.Duality.Compactification f)
    (E : (Dqc X).FullSubcategory) (hE : DplusQc X E.obj) :
    DplusQc Y ((upperShriek c hX.1 hX.2.1).obj E).obj := by
  sorry

/-- **Lemma 5.15** (`lem:upper_shriek_coherent_cohomology`): let `f : Y ⟶ X` be a separated morphism
of finite presentation of Noetherian algebraic spaces.  For every compactification $f = p \circ j$
of `f`, the functor $f^! = \mathbf{L}j^* \circ p^\times$ maps $D^+_{\mathrm{coh}}(X)$ into
$D^+_{\mathrm{coh}}(Y)$.

Source statement: Let $f\colon Y\to X$ be a separated finitely presented morphism of Noetherian
algebraic spaces.  Then $f^! D^+_{\operatorname{coh}}(X)\subseteq D^+_{\operatorname{coh}}(Y)$. -/
theorem lem_upper_shriek_coherent_cohomology {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsSeparated B S hS f.hom)
    (hf' : IsFinitePresentation B S hS f.hom) (c : DCAG.Duality.Compactification f)
    (E : (Dqc X).FullSubcategory) (hE : AlgebraicSpace.DplusCoh X E.obj) :
    AlgebraicSpace.DplusCoh Y ((upperShriek c hX.1 hX.2.1).obj E).obj := by
  sorry

/-- **Proposition 5.16** (`prop:ballard_quasi_perfect_involution`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces, `E` an `f`-quasi-perfect object of
$D_{\mathrm{qc}}(Y)$ and $\omega = f^\times\mathcal{O}_X$.  Let
$H = \mathbf{R}\mathcal{H}\mathit{om}(E, -)$ and $H' = \mathbf{R}\mathcal{H}\mathit{om}(H(\omega),
-)$ be right adjoints of $- \otimes^{\mathbf{L}} E$ and $- \otimes^{\mathbf{L}} H(\omega)$.  Then
the canonical morphism $\nu \colon E \to H'(\omega)$ is an isomorphism.  It is the morphism that
corresponds to the identity of $H(\omega)$ under the bijections $\mathrm{Hom}(E, H'(\omega)) \cong
\mathrm{Hom}(E \otimes^{\mathbf{L}} H(\omega), \omega) \cong \mathrm{Hom}(H(\omega)
\otimes^{\mathbf{L}} E, \omega) \cong \mathrm{Hom}(H(\omega), H(\omega))$ (tensor-Hom, symmetry,
tensor-Hom); that is, its adjoint $E \otimes^{\mathbf{L}} H(\omega) \to \omega$ is the symmetry
followed by the evaluation.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect, then the canonical morphism
$\nu\colon E \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}
(\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (E,f^\times \mathcal{O}_{X}) , f^\times
\mathcal{O}_{X})$ is an isomorphism. -/
theorem prop_ballard_quasi_perfect_involution {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    {H H' : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (adjH : tensorQcRight (H.obj ((upperTimes f hf).obj (structureQcObj X))) ⊣ H')
    (ν : E ⟶ H'.obj ((upperTimes f hf).obj (structureQcObj X)))
    (hν : (tensorQcRight (H.obj ((upperTimes f hf).obj (structureQcObj X)))).map ν ≫
        adjH.counit.app _ =
      ObjectProperty.homMk (((tensorBraiding Y).hom.app E.obj).app
        (H.obj ((upperTimes f hf).obj (structureQcObj X))).obj) ≫ adjE.counit.app _) :
    IsIso ν := by
  sorry

/-- **Remark 5.17**: the variation of Proposition 5.16 for $f^!$, which is the first claim of Lemma
8.5.  Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces, $f^! = \mathbf{L}j^*
\circ p^\times$ for a compactification $f = p \circ j$, `E` an `f`-perfect pseudo-coherent complex
on `Y`, and `H`, `H'` as in Proposition 5.16 for $\omega = f^!\mathcal{O}_X$.  Then the canonical
morphism $E \to H'(\omega)$ is an isomorphism.

Source statement: A variation of Proposition 5.16 for $f^!$ is proved in Lemma 8.5. -/
theorem remark_5_17 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (c : DCAG.Duality.Compactification f) (E : (Dqc Y).FullSubcategory)
    (hE : DCAG.RelativelyPerfect.IsRelativelyPerfect f E.obj)
    (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H H' : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (adjH : tensorQcRight (H.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))) ⊣ H') :
    IsIso (Reflexivity.qcReflexMapOfAdj adjE ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))
      adjH) := by
  sorry

/-- **Theorem 5.18** (`thm:adjoint_dqc_for_f-quasi-perfect`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces and `E` an `f`-quasi-perfect pseudo-coherent object
of $D_{\mathrm{qc}}(Y)$, with a right adjoint $H = \mathbf{R}\mathcal{H}\mathit{om}(E, -)$ of $-
\otimes^{\mathbf{L}} E$.  Then the functor $\mathbf{R}f_*(- \otimes^{\mathbf{L}}
H(f^\times\mathcal{O}_X))$ from $D_{\mathrm{qc}}(Y)$ to $D_{\mathrm{qc}}(X)$ is left adjoint to $E
\otimes^{\mathbf{L}} \mathbf{L}f^*(-)$.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces.  If $E\in D_{\operatorname{qc}}(Y)$ is $f$-quasi-perfect and pseudocoherent, then there
exists an adjunction $\mathbf{R} f_\ast ( (-) \otimes^{\mathbf{L}}
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^\times \mathcal{O}_{X}) )\colon
D_{\operatorname{qc}}(Y) \leftrightarrows D_{\operatorname{qc}}(X)\colon E \otimes^{\mathbf{L}}
\mathbf{L}f^\ast (-)$. -/
theorem thm_adjoint_dqc_for_f_quasi_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    (hE : IsQuasiPerfect f E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H) :
    Nonempty (tensorQcRight (H.obj ((upperTimes f hf).obj (structureQcObj X))) ⋙
      pushQc f hf.qc hf.qs ⊣ pullQc f ⋙ tensorQc E) := by
  sorry

/-! ### Section 6: properness and base change -/

attribute [local instance 10000]
  AlgebraicGeometry.Space.derivedCategoryB_isQuasicoherentOnSite_isStableUnderShift in
/-- **Lemma 6.1** (`lem:boundedness_via_coaisle`): let `X` be a quasi-compact quasi-separated
algebraic space, `Z` a closed subset of `|X|` with quasi-compact complement, and `G` a compact
generator of $D_{\mathrm{qc},Z}(X)$.  For `E` in $D_{\mathrm{qc},Z}(X)$, the following are
equivalent: `E` is cohomologically bounded below; there is an `i ≥ 0` such that $\mathrm{Hom}(G[t],
E) = 0$ for all `t ≥ i`.  For a compact generator `G` of $D_{\mathrm{qc}}(X)$ and `E` in
$D_{\mathrm{qc}}(X)$, the following are equivalent: `E` is cohomologically bounded above; there is
an `i ≥ 0` such that $\mathrm{Hom}(G[-t], E) = 0$ for all `t ≥ i`.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Consider a closed
subset $Z\subseteq |X|$ with quasi-compact complement.  Fix a compact generator $G$ for
$D_{\operatorname{qc},Z}(X)$.  For any $E\in D_{\operatorname{qc},Z}(X)$, the following are
equivalent: (1) $E\in D^+_{\operatorname{qc},Z}(X)$ (2) there exists $i\geq 0$ such that
$\operatorname{Hom}(G[t],E)\cong 0$ if $t\geq i$.  Moreover, if $Z=|X|$, then $E\in
D^-_{\operatorname{qc}}(X)$ if, and only if, there exists $i\geq 0$ such that
$\operatorname{Hom}(G[-t],E)\cong 0$ if $t\geq i$. -/
theorem lem_boundedness_via_coaisle {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    (∀ Z : Set (Pts X), IsClosed Z → _root_.IsCompact Zᶜ →
      ∀ G E : (quasicoherentDerivedSupportedOn X Z).FullSubcategory,
        IsCompactObject.{u} G → IsZeroDetecting G →
        ((∃ a : ℤ, (E.obj.obj : D B S hS X).IsGE a) ↔
          ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ g : G⟦t⟧ ⟶ E, g = 0)) ∧
      ∀ G E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactGeneratorQc G →
        ((∃ b : ℤ, (qcObj E).IsLE b) ↔
          ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ g : (qcObj G)⟦-t⟧ ⟶ qcObj E, g = 0) := by
  sorry

/-- **Proposition 6.2** (`prop:stacky_all_coincide`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces and $E \in D^-_{\mathrm{coh}}(Y)$.  Then `E` is `f`-perfect if and only
if it is `f`-quasi-perfect, and in this case $E \in D^b_{\mathrm{coh}}(Y)$.  If `f : Y ⟶ X` is any
morphism of quasi-compact quasi-separated algebraic spaces and `E` is pseudo-coherent, bounded above
and `f`-quasi-perfect, then `E` is `f`-perfect.

Source statement: Let $f\colon Y\to X$ be a proper morphism of Noetherian algebraic spaces.  Choose
$E\in D^-_{\operatorname{coh}}(Y)$.  Then $E$ is $f$-perfect if, and only if, it is
$f$-quasi-perfect.  In such a case, $E$ has bounded cohomology.  Moreover, if $f\colon Y \to X$ is
any morphism of quasi-compact quasi-separated algebraic spaces and $E\in D_{\operatorname{qc}}(Y)$
is pseudocoherent, bounded above, and $f$-quasi-perfect, then $E$ is $f$-perfect. -/
theorem prop_stacky_all_coincide {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y) :
    (IsNoetherianSpace X → IsNoetherianSpace Y → IsProperHom f → DminusCoh Y E →
        (DCAG.RelativelyPerfect.IsRelativelyPerfect f E ↔ IsQuasiPerfect f E) ∧
          (DCAG.RelativelyPerfect.IsRelativelyPerfect f E → DbCoh Y E)) ∧
      (IsQcqsHom f → IsQuasiCompactSpace B S hS X.1 → Dqc Y E →
        DCAG.AlgebraicSpace.IsPseudoCoherent Y E →
        (∃ b : ℤ, E.IsLE b) → IsQuasiPerfect f E →
          DCAG.RelativelyPerfect.IsRelativelyPerfect f E) := by
  sorry

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Remark 6.3** (`rem:pseudocoherent_kernel_inducing_equiv_is_bounded`): let `f₁`, `f₂` be proper
morphisms to a Noetherian algebraic space `S'` and
$K \in D^-_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  If
$\Phi_K \colon D_{\mathrm{qc}}(Y_1) \to D_{\mathrm{qc}}(Y_2)$ is an equivalence, then
$K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.

Source statement: Let $f_i\colon Y_i\to S$ be proper morphisms of Noetherian algebraic spaces for
$i=1,2$.  Let $K\in D_{\operatorname{coh}}^-(Y_1\times_SY_2)$.  If the Fourier--Mukai transform
$\Phi_K\colon D_{\operatorname{qc}}(Y_1)\to D_{\operatorname{qc}}(Y_2)$ is an equivalence, then
$K\in D_{\operatorname{coh}}^b(Y_1\times_SY_2)$. -/
theorem rem_pseudocoherent_kernel_inducing_equiv_is_bounded (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : DminusCoh _ K) (h : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) :
    DbCoh _ K := by
  sorry

/-- **Lemma 6.5** (`lem:perfectness_via_coherence`): let `X` be a Noetherian scheme of the site and
$E \in D^b_{\mathrm{coh}}(X)$.  Then `E` is perfect if and only if
$E \otimes^{\mathbf{L}} \mathbf{R}i_*\mathcal{O}_{\mathrm{Spec}(\kappa(p))}$ lies in
$D^b_{\mathrm{coh}}(X)$ for every closed point `p`, where $i \colon \mathrm{Spec}(\kappa(p)) \to X$
is the canonical morphism.  The derived category is that of the small étale site of `X`.

Source statement: Let $X$ be a Noetherian scheme.  Then $E\in D^b_{\operatorname{coh}}(X)$ is
perfect if, and only if, $E\otimes^{\mathbf{L}}\mathbf{R}i_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(p))}\in D^b_{\operatorname{coh}}(X)$ for all morphisms
$i\colon \operatorname{Spec}(\kappa(p)) \to X$ associated to a closed point $p\in X$. -/
theorem lem_perfectness_via_coherence (X : BigFppfOver B S hS)
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj X)]
    (E : D B S hS (AlgebraicGeometry.yonedaSpace B S hS X))
    (hE : DbCoh _ E) :
    Perf _ E ↔ ∀ p : (BigFppfOver.toScheme B S hS).obj X, IsClosed ({p} : Set _) →
      letI i : Representative (AlgebraicGeometry.yonedaSpace B S hS X) :=
        schemePointRepresentative B S hS X p
      DbCoh _ (tensorObj E ((push i.hom).obj (IntegralTransform.structureObj i.space))) := by
  sorry

/-- **Lemma 6.7** (`lem:perfect_locus_open`): let `X` be a Noetherian algebraic space and
$E \in D^b_{\mathrm{coh}}(X)$.  The set of points `p` of `|X|` with a representative
$s \colon \mathrm{Spec}(k) \to X$ such that $\mathbf{L}s^*E$ is perfect is open.

Source statement: Let $X$ be a Noetherian algebraic space.  For any
$E\in D^b_{\operatorname{coh}}(X)$, the collection of $p\in |X|$ such that $\mathbf{L}s^\ast E$ is
perfect, where $s\colon \operatorname{Spec}(k)\to X$ is a representative of $p$, is open in
$|X|$. -/
theorem lem_perfect_locus_open {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (E : D B S hS X) (hE : DbCoh X E) :
    IsOpen {p : Pts X | ∃ s : Representative X, s.Represents p ∧
      Perf s.space ((pull s.hom).obj E)} := by
  sorry

/-- **Proposition 6.8** (`prop:preservation_of_dbcoh`): let `f₁`, `f₂` be proper morphisms to a
Noetherian algebraic space `S'`, `p₁` the first projection of $Y_1 \times_{S'} Y_2$, and `E` a
pseudo-coherent object of $D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$.  Then `E` is `p₁`-perfect if and
only if `Φ_E` maps $D^b_{\mathrm{coh}}(Y_1)$ into $D^b_{\mathrm{coh}}(Y_2)$.

Source statement: Let $S$ be a Noetherian algebraic space.  Consider proper morphisms of algebraic
spaces $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$.  Denote by
$p_i\colon Y_1 \times_{S} Y_2 \to Y_i$ the natural projections.  For any
$E\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$ pseudocoherent, the following are equivalent: (1)
$E$ is $p_1$-perfect (2)
$\Phi_E (D^b_{\operatorname{coh}}(Y_1))\subseteq D^b_{\operatorname{coh}}(Y_2)$. -/
theorem prop_preservation_of_dbcoh (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (E : D B S hS (Limits.pullback f₁ f₂)) (hE : Dqc _ E)
    (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent _ E) :
    DCAG.RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A) := by
  sorry

/-- **Remark 6.9** (`rmk:fm_cube_pullback`): let `f₁`, `f₂` be proper flat morphisms to a Noetherian
algebraic space `S'` and `t : T ⟶ S'` a quasi-affine morphism from a Noetherian algebraic space,
with the morphisms `t₁`, `t₂`, `t'` of the cube obtained by base change along `t`.  Then `t₁`, `t₂`
and `t'` are quasi-affine and the algebraic spaces of the cube are Noetherian.  The categories
$D_{\mathrm{qc}}(Y_1)$ and $D_{\mathrm{qc}}(Y_2)$ have compact generators; and for compact
generators `G₁`, `G₂` of them, $G = \mathbf{L}p_1^*G_1 \otimes^{\mathbf{L}} \mathbf{L}p_2^*G_2$,
$\mathbf{L}t_1^*G_1$, $\mathbf{L}t_2^*G_2$ and $\mathbf{L}(t')^*G$ are compact generators of
$D_{\mathrm{qc}}$ of $Y_1 \times_{S'} Y_2$, $Y_1 \times_{S'} T$, $Y_2 \times_{S'} T$ and $Y_1
\times_{S'} Y_2 \times_{S'} T$.

Source statement: Consider \Cref{setup:fm_cube_pullback} with $t$ a quasi-affine morphism.  By base
change, $t^\prime$ and each $t_i$ are quasi-affine.  Moreover, base change implies each algebraic
space in the cube is Noetherian.  Note that $D_{\operatorname{qc}}(Y_1)$ and
$D_{\operatorname{qc}}(Y_2)$ are respectively compactly generated by some $G_1$ and $G_2$.  Hence,
\Cref{lem:neeman2023cor5_10} shows that $D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is compactly
generated by $\mathbf{L}(p_1)^\ast G_1 \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast G_2$.  Furthermore,
from \Cref{lem:pullback_compact_generator}, we have that
$D_{\operatorname{qc}}(Y_1\times_{S} T)$, $D_{\operatorname{qc}}(Y_2\times_{S} T)$, and
$D_{\operatorname{qc}}(Y_1\times_{S} T\times_{S} Y_2)$ are respectively compactly generated by
$\mathbf{L}t_1^\ast G_1$, $\mathbf{L}t_2^\ast G_2$, and
$\mathbf{L}(t^\prime)^\ast (\mathbf{L}(p_1)^\ast G_1 \otimes^{\mathbf{L}}
\mathbf{L}(p_2)^\ast G_2)$. -/
theorem rmk_fm_cube_pullback (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t) :
    (DCAG.AlgebraicSpace.IsQuasiAffineHom (pullback.fst f₁ t) ∧
      DCAG.AlgebraicSpace.IsQuasiAffineHom (pullback.fst f₂ t) ∧
        DCAG.AlgebraicSpace.IsQuasiAffineHom (cubeMap f₁ f₂ t)) ∧
      (IsNoetherianSpace Y₁ ∧ IsNoetherianSpace Y₂ ∧
        IsNoetherianSpace (Limits.pullback f₁ f₂) ∧ IsNoetherianSpace (Limits.pullback f₁ t) ∧
        IsNoetherianSpace (Limits.pullback f₂ t) ∧
        IsNoetherianSpace (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))) ∧
      (∃ G₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2,
        IsCompactGeneratorQc G₁) ∧
      (∃ G₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2,
        IsCompactGeneratorQc G₂) ∧
      ∀ (G₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2)
        (G₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2),
        IsCompactGeneratorQc G₁ → IsCompactGeneratorQc G₂ →
        letI G := (tensorQcRight ((pullQc (pullback.snd f₁ f₂)).obj G₂)).obj
          ((pullQc (pullback.fst f₁ f₂)).obj G₁)
        IsCompactGeneratorQc G ∧ IsCompactGeneratorQc ((pullQc (pullback.fst f₁ t)).obj G₁) ∧
          IsCompactGeneratorQc ((pullQc (pullback.fst f₂ t)).obj G₂) ∧
          IsCompactGeneratorQc ((pullQc (cubeMap f₁ f₂ t)).obj G) := by
  sorry

/-- **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`): a fibered square of algebraic
spaces in which one of the two morphisms to its corner is flat is tor-independent.  In particular,
for flat morphisms `f₁`, `f₂` to `S'` and any `t : T ⟶ S'`, each face of the cube obtained by base
change along `t` is a tor-independent square.

Source statement: A fibered square of algebraic spaces in which one of the two morphisms to its
corner is flat is tor-independent.  In particular, let $t\colon T \to S$ be a morphism of algebraic
spaces, let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be flat morphisms of algebraic spaces.
Consider the commutative diagram \eqref{diag:fm_cube_pullback} obtained by base change along $t$.
Then each face of \eqref{diag:fm_cube_pullback} is a tor-independent square. -/
theorem lem_fm_cube_locally_finite_tor_dimension :
    (∀ {W P Q X : AlgebraicSpaces B S hS} {p : W ⟶ P} {q : W ⟶ Q} {a : P ⟶ X} {b : Q ⟶ X},
        IsPullback p q a b → IsFlatHom a ∨ IsFlatHom b → BaseChange.IsTorIndependentSquare p q a b)
          ∧
      (IsFlatHom f₁ → IsFlatHom f₂ → BaseChange.CubeFacesTorIndependent f₁ f₂ t) := by
  sorry

/-- **Lemma 6.11** (`lem:fm_cube_flat_base_change_natural_isomorphism`): let `f₁`, `f₂` and `t : T ⟶
S'` be morphisms of algebraic spaces, and consider the cube obtained by base change along `t`: $p_i
\colon Y_1 \times_{S'} Y_2 \to Y_i$, $t_i \colon Y_i \times_{S'} T \to Y_i$, $q_i$ the projections
of $(Y_1 \times_{S'} T) \times_T (Y_2 \times_{S'} T)$, and $t'$ from the latter to $Y_1 \times_{S'}
Y_2$.  Let $p_2$ be flat, quasi-compact and quasi-separated and $K \in D_{\mathrm{qc}}(Y_1
\times_{S'} Y_2)$.  Then there is a natural isomorphism $\alpha^K \colon \mathbf{L}t_2^* \circ
\Phi_K \to \Phi_{\mathbf{L}(t')^*K} \circ \mathbf{L}t_1^*$ on $D_{\mathrm{qc}}$, whose component at
`E` is the composite `transformPullMap` of flat base change, monoidality and pseudofunctoriality.

`hq₂` and `hq₂'` follow by base change; they give $\Phi_{\mathbf{L}(t')^*K}$ on $D_{\mathrm{qc}}$.

Source statement: Let $t\colon T \to S$, $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be
morphisms of algebraic spaces, and consider the commutative diagram obtained by base change along
$t$.  Suppose $p_2$ is flat, quasi-compact and quasi-separated.  [...]  Let $K\in
D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$.  Then on $D_{\operatorname{qc}}$ there is a natural
isomorphism $\alpha^K\colon \mathbf{L} t_2^\ast \circ \Phi_{K} \to \Phi_{\mathbf{L}(t^\prime)^\ast
K} \circ \mathbf{L} t_1^\ast$. -/
theorem lem_fm_cube_flat_base_change_natural_isomorphism (hfl : IsFlatHom (pullback.snd f₁ f₂))
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory) :
    ∃ α : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⋙
        pullQc (pullback.fst f₂ t) ≅
      pullQc (pullback.fst f₁ t) ⋙ BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K),
      ∀ E, (α.hom.app E).hom =
        BaseChange.transformPullMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj := by
  sorry

/-- **Lemma 6.12** (`lem:pushforward_coherent_support_is_image`): let `f : Y ⟶ X` be a proper
morphism of Noetherian algebraic spaces and `Z` a closed subset of `|Y|`.  Then $\mathbf{R}f_*$ maps
$D^b_{\mathrm{coh},Z}(Y)$ into $D^b_{\mathrm{coh},f(Z)}(X)$.

Source statement: Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  Choose
a closed subset $Z\subseteq |Y|$.  Then $\mathbf{R}f_\ast D^b_{\operatorname{coh},Z}(Y) \subseteq
D^b_{\operatorname{coh},f(Z)}(X)$. -/
theorem lem_pushforward_coherent_support_is_image {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (Z : Set (Pts Y)) (hZc : IsClosed Z)
    (E : D B S hS Y) (hE : AlgebraicSpace.DbCohSupported Y Z E) :
    AlgebraicSpace.DbCohSupported X (ptsMap f '' Z) ((push f).obj E) := by
  sorry

/-- **Lemma 6.13** (`lem:reflecting_bounded_pseudocoherence_perfectness_trivial_case`): let `f₁`,
`f₂` be morphisms of algebraic spaces with target `S'`, `p₁` the first projection of $Y_1
\times_{S'} Y_2$, and $K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$.  Let `p` be a point of `|S'|`
outside $(f_1 \circ p_1)(\mathrm{Supp}(K))$ and `x` a representative of `p`.  Then the base change
of `K` along `x` is relatively perfect over both factors and is zero, and its transform vanishes on
$D_{\mathrm{qc}}$.

Source statement: Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces, with relative perfectness defined as in \Cref{def:relative_perf_stacks}.  Let
$K\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$.  For any
$p\not \in (f_1 \circ p_1)(\operatorname{Supp}(K))$, and for any representative
$t\colon \operatorname{Spec}(k)\to S$ of $p$, with the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$, one has that
$\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1 \times_{S} \operatorname{Spec}(k)$
(resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$).  Moreover, $\mathbf{L}(t^\prime)^\ast K\cong 0$;
in particular, $\Phi_{\mathbf{L}(t^\prime)^\ast K}(E)\cong 0$ for all $E\in
D_{\operatorname{qc}}(Y_1\times_S \operatorname{Spec}(k))$. -/
theorem lem_reflecting_bounded_pseudocoherence_perfectness_trivial_case
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : Dqc _ K) (p : Pts S')
    (hp : p ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) (x : Representative S')
    (hx : x.Represents p) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      IsZero (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      ∀ E : D B S hS (Limits.pullback f₁ x.hom), Dqc _ E →
        IsZero ((DCAG.IntegralTransform.fibreTransform f₁ f₂ x.hom K).obj E) := by
  sorry

-- AxiomMath proves these properties again; this choice makes the terms independent of imports.
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Lemma 6.14** (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`): let `f₁`,
`f₂` be proper flat morphisms to a Noetherian algebraic space `S'`, `t : T ⟶ S'` a quasi-affine
morphism from a Noetherian algebraic space, and $K \in D^-_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  If
`K` is relatively perfect over `Y₁`, then $\Phi_{\mathbf{L}(t')^*K}$ maps $D^b_{\mathrm{coh}}(Y_1
\times_{S'} T)$ into $D^b_{\mathrm{coh}}(Y_2 \times_{S'} T)$; if `K` is relatively perfect over
`Y₂`, it maps `Perf` into `Perf`.  In both cases the restricted functor is exact, for the
commutation with the shifts that it has from $\Phi_{\mathbf{L}(t')^*K}$.

Source statement: Consider \Cref{setup:fm_cube_pullback} with $t$ a quasi-affine morphism.  Let
$K\in D^-_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$.  If $K$ is relatively perfect over $Y_1$
(resp.\ over $Y_2$), then $\Phi_{\mathbf{L} (t^\prime)^\ast K}$ restricts to an exact functor on
$D^b_{\operatorname{coh}}$ (resp.\ on $\operatorname{Perf}$). -/
theorem lem_induced_dbcoh_perf_preservation_upon_pullback_with_t_affine
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DminusCoh _ K) :
    letI Φ : D B S hS (Limits.pullback f₁ t) ⥤ D B S hS (Limits.pullback f₂ t) :=
      transformOver (pullback.snd f₁ t) (pullback.snd f₂ t)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)
    letI : Φ.CommShift ℤ := instCommShiftTransformOver _ _ _
    (IsRelPerfOverFst f₁ f₂ K → ∃ h : ∀ A, DbCoh _ A → DbCoh _ (Φ.obj A),
        ((DbCoh _).lift ((DbCoh _).ι ⋙ Φ) fun A ↦ h A.obj A.property).IsTriangulated) ∧
      (IsRelPerfOverSnd f₁ f₂ K → ∃ h : ∀ A, Perf _ A → Perf _ (Φ.obj A),
        ((Perf _).lift ((Perf _).ι ⋙ Φ) fun A ↦ h A.obj A.property).IsTriangulated) := by
  sorry

/-- **Proposition 6.15 (1)** (`prop:reflecting_bounded_pseudocoherence_perfectness1`): let `f₁`,
`f₂` be morphisms of algebraic spaces with target `S'`, `t : T ⟶ S'` a faithfully flat morphism and
$K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$.  If $\mathbf{L}(t')^*K$ is relatively perfect over
$Y_1 \times_{S'} T$, then `K` is relatively perfect over `Y₁`; and likewise for `Y₂`.

Source statement: Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces.  For a morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$.  (1) Let
$K\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$.  If $\mathbf{L}(t^\prime)^\ast K$ is relatively
perfect over $Y_1 \times_{S} T$ (resp.\ $Y_2 \times_{S} T$) where $t$ is faithfully flat, then $K$
is relatively perfect over $Y_1$ (resp.\ $Y_2$). -/
theorem prop_reflecting_bounded_pseudocoherence_perfectness1 (ht : IsFlatHom t)
    (ht' : IsSurjective B S hS t.hom) (K : D B S hS (Limits.pullback f₁ f₂)) (hK : Dqc _ K) :
    (IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K) →
        IsRelPerfOverFst f₁ f₂ K) ∧
      (IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K) →
        IsRelPerfOverSnd f₁ f₂ K) := by
  sorry

/-- **Proposition 6.15 (2)** (`prop:reflecting_bounded_pseudocoherence_perfectness2`): let `f₁`,
`f₂` be proper morphisms to a Noetherian algebraic space `S'` and $K \in D^b_{\mathrm{coh}}(Y_1
\times_{S'} Y_2)$.  Suppose that `f₂` is flat and that, for every morphism $t \colon
\mathrm{Spec}(k) \to S'$ from a field, $\mathbf{L}(t')^*K$ is relatively perfect over $Y_1
\times_{S'} \mathrm{Spec}(k)$.  Then `K` is relatively perfect over `Y₁`.  The same holds with `f₁`
flat and `Y₂` in place of `Y₁`.

Source statement: Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces. [...] Suppose $S$ is Noetherian, $f_1$ is proper and $f_2$ is proper and flat (resp.\ $f_1$
is proper and flat and $f_2$ is proper). Let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If
$\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1 \times_{S} \operatorname{Spec}(k)$
(resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$) for all morphisms $t\colon \operatorname{Spec}(k)
\to S$ from a field, then $K$ is relatively perfect over $Y_1$ (resp.\ $Y_2$). -/
theorem prop_reflecting_bounded_pseudocoherence_perfectness2 (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : DbCoh _ K) :
    (IsFlatHom f₂ →
        (∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) →
        IsRelPerfOverFst f₁ f₂ K) ∧
      (IsFlatHom f₁ →
        (∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) →
        IsRelPerfOverSnd f₁ f₂ K) := by
  sorry

/-- **Proposition 6.15 (3)** (`prop:reflecting_bounded_pseudocoherence_perfectness3`): let `f₁`,
`f₂` be proper morphisms to a Noetherian algebraic space `S'` and $K \in D^b_{\mathrm{coh}}(Y_1
\times_{S'} Y_2)$.  Suppose that `f₂` is flat and that every closed point of `|S'|` has a
representative $t \colon \mathrm{Spec}(k) \to S'$ such that $\mathbf{L}(t')^*K$ is relatively
perfect over $Y_1 \times_{S'} \mathrm{Spec}(k)$.  Then `K` is relatively perfect over `Y₁`.  The
same holds with `f₁` flat and `Y₂` in place of `Y₁`.

Source statement: Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be morphisms of algebraic
spaces. [...] Suppose $S$ is Noetherian, $f_1$ is proper and $f_2$ is proper and flat (resp.\ $f_1$
is proper and flat and $f_2$ is proper). Let $K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If
for every closed point $p\in |S|$ there exists a representative $t\colon \operatorname{Spec}(k) \to
S$ of $p$ such that $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S}
\operatorname{Spec}(k)$ (resp.\ $Y_2 \times_{S} \operatorname{Spec}(k)$), then $K$ is relatively
perfect over $Y_1$ (resp.\ $Y_2$). -/
theorem prop_reflecting_bounded_pseudocoherence_perfectness3 (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : DbCoh _ K) :
    (IsFlatHom f₂ →
        (∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) →
        IsRelPerfOverFst f₁ f₂ K) ∧
      (IsFlatHom f₁ →
        (∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) →
        IsRelPerfOverSnd f₁ f₂ K) := by
  sorry

/-- **Theorem 6.16** (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`): let `f₁`,
`f₂` be proper morphisms to a Noetherian algebraic space `S'` with `f₂` flat, and
$K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  The following are equivalent: `K` is relatively
perfect over `Y₁`; the base change of `K` along `t` is relatively perfect over $Y_1 \times_{S'} T$
for every quasi-affine `t` from a Noetherian algebraic space `T`; for every `t` from the spectrum of
a field; for all representatives `t` of closed points of `|S'|`; for some representative `t` of each
closed point; for some faithfully flat `t` from a Noetherian algebraic space.  The same holds with
`f₁` flat and `Y₂` in place of `Y₁`.

Source statement: Let $S$ be a Noetherian algebraic space, and let $f_1\colon Y_1 \to S$ and
$f_2\colon Y_2 \to S$ be proper morphisms of algebraic spaces with $f_2$ (resp.\ $f_1$) flat.  For a
morphism $t\colon T \to S$ of algebraic spaces, consider the commutative diagram
\eqref{diag:fm_cube_pullback} obtained by base change along $t$.  Let
$K\in D^b_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$.  Then the following are equivalent: (1) $K$ is
relatively perfect over $Y_1$ (resp.\ $Y_2$) (2) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect
over $Y_1\times_{S} T$ (resp.\ $Y_2 \times_{S} T$) for every quasi-affine morphism $t$ from a
Noetherian algebraic space (3) $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over
$Y_1\times_{S} \operatorname{Spec}(k)$ (resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for all
morphisms $t\colon \operatorname{Spec}(k)\to S$ from a field (4) For each closed point $p\in |S|$,
$\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$
(resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for all morphisms
$t\colon \operatorname{Spec}(k)\to S$ representing $p$ (5) For each closed point $p\in |S|$,
$\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over $Y_1\times_{S} \operatorname{Spec}(k)$
(resp.\ $Y_2\times_{S} \operatorname{Spec}(k)$) for some morphism
$t\colon \operatorname{Spec}(k)\to S$ representing $p$ (6) $\mathbf{L}(t^\prime)^\ast K$ is
relatively perfect over $Y_1\times_{S} T$ (resp.\ $Y_2\times_{S} T$) for some faithfully flat
morphism $t\colon T\to S$ of Noetherian algebraic spaces. -/
theorem thm_bounded_pseudocoherence_perfectness_faithfully_flat_affine
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    (IsFlatHom f₂ →
        List.TFAE
          [IsRelPerfOverFst f₁ f₂ K,
            ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
              DCAG.AlgebraicSpace.IsQuasiAffineHom t → IsRelPerfOverFst (pullback.snd f₁ t)
                (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K),
            ∀ x : Representative S',
              IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
              IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
              IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
              IsSurjective B S hS t.hom ∧ IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)]) ∧
      (IsFlatHom f₁ →
        List.TFAE
          [IsRelPerfOverSnd f₁ f₂ K,
            ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
              DCAG.AlgebraicSpace.IsQuasiAffineHom t → IsRelPerfOverSnd (pullback.snd f₁ t)
                (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K),
            ∀ x : Representative S',
              IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
              IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
              IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
              IsSurjective B S hS t.hom ∧ IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)]) := by
  sorry

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Example 6.17** (`ex:relative_perf_counterexample`): let $S = \mathrm{Spec}(\mathbb{Z})$, the
terminal scheme, let $p_1 < p_2 < \cdots$ be prime numbers, `t n` the morphism
$\mathrm{Spec}(\mathbb{F}_{p_n}) \to S$, and $K = \mathcal{O}_S \oplus \bigoplus_{n \geq 1}
(t_n)_*\mathcal{O}[n]$; here `P` is a coproduct of the objects $(t_n)_*\mathcal{O}[n]$.  Then
$K \in D^-_{\mathrm{coh}}(S)$.  Let $x \colon \mathrm{Spec}(k) \to S$ be a representative of a point
of `|S|`.  If the point is none of the `p_n`, then $\mathbf{L}x^*K \cong \mathcal{O}$; if it is
`p_n`, then $\mathbf{L}x^*K \cong \mathcal{O} \oplus \mathcal{O}[n] \oplus \mathcal{O}[n+1]$.  In
either case $\mathbf{L}x^*K$ lies in $D^b_{\mathrm{coh}}$, and the base change along `x` of `K`, as
a kernel on $S \times_S S$, is relatively perfect over both factors.  But `K` is not bounded below,
and as a kernel it is relatively perfect over neither factor.

The hypothesis `h𝔽` holds for every site, since the prime fields are finite
(`AlgebraicGeometry.Space.contains_spec_of_countable`).

Source statement: Set $S=\operatorname{Spec}(\mathbb{Z})$.  Let $Y_1=Y_2=S$ with $f_1$ and $f_2$ the
identity.  Choose an infinite sequence of prime numbers $p_1 < p_2 < \cdots$.  For each $n\geq 1$,
denote by $t_n\colon \operatorname{Spec}(\mathbb{F}_{p_n}) \to S$ the associated closed immersion.
Consider $K := \mathcal{O}_S \oplus \bigoplus_{n\geq 1} (t_n)_\ast
\mathcal{O}_{\operatorname{Spec}(\mathbb{F}_{p_n})} [n] \in D^-_{\operatorname{coh}}(S)$.  Let
$t\colon \operatorname{Spec}(k)\to S$ be a representative of a point $p\in |S|$.  If
$p\not\in \{p_1,p_2,\dots\}$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)}$.
If $p=p_n$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)} \oplus
\mathcal{O}_{\operatorname{Spec}(k)}[n] \oplus \mathcal{O}_{\operatorname{Spec}(k)}[n+1]$.  In
either case, $\mathbf{L}t^\ast K \in D^b_{\operatorname{coh}}(\operatorname{Spec}(k))$, and so
$\mathbf{L}t^\ast K$ is relatively perfect over each factor $\operatorname{Spec}(k)$.  However, $K$
is not bounded below, and so it is not relatively perfect over either factor $S$ (take $A =
\mathcal{O}_S$ in \Cref{def:relative_perf_stacks}).  Thus, the boundedness hypothesis in
\Cref{prop:reflecting_bounded_pseudocoherence_perfectness}
\eqref{prop:reflecting_bounded_pseudocoherence_perfectness2},
\eqref{prop:reflecting_bounded_pseudocoherence_perfectness3} and
\Cref{thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine} cannot be dropped. -/
theorem ex_relative_perf_counterexample (p : ℕ+ → ℕ)
    [∀ n, Fact (p n).Prime] (hp : StrictMono p)
    (h𝔽 : ∀ n, B.Contains (Spec (.of (ULift.{u} (ZMod (p n))))))
    (t : ∀ n, AlgebraicSpace.fieldSpace B.contains_terminal (h𝔽 n) (terminal.from _) ⟶
      AlgebraicGeometry.yonedaSpace B (⊤_ Scheme.{u}) B.contains_terminal
        (Over.mk (𝟙 (B.obj B.contains_terminal))))
    (P : Cofan fun n : ℕ+ ↦ ((push (t n)).obj (IntegralTransform.structureObj _))⟦(n : ℤ)⟧)
    (hP : IsColimit P) :
    letI Z := AlgebraicGeometry.yonedaSpace B (⊤_ Scheme.{u}) B.contains_terminal
      (Over.mk (𝟙 (B.obj B.contains_terminal)))
    letI K : D B _ B.contains_terminal Z := IntegralTransform.structureObj _ ⊞ P.pt
    letI K' : D B _ B.contains_terminal (Limits.pullback (𝟙 Z) (𝟙 Z)) :=
      (pull (pullback.fst _ _)).obj K
    DminusCoh _ K ∧
      (∀ x : Representative Z,
        ((∀ n, ¬ x.Represents (AlgebraicSpace.ofHom (t n)).point) →
          Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space)) ∧
        (∀ n, x.Represents (AlgebraicSpace.ofHom (t n)).point →
          Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space ⊞
            ((IntegralTransform.structureObj x.space)⟦(n : ℤ)⟧ ⊞
              (IntegralTransform.structureObj x.space)⟦(n + 1 : ℤ)⟧))) ∧
        DbCoh x.space ((pull x.hom).obj K) ∧
        IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (DCAG.IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom K') ∧
        IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (DCAG.IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom K')) ∧
      (¬ ∃ a : ℤ, K.IsGE a) ∧
      ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) K' ∧ ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) K' := by
  sorry

/-- **Corollary 6.18** (`cor:noetherian_base_change_for_relative_perfectness`): let `t : T ⟶ S'` be
a morphism of Noetherian algebraic spaces, `f₁`, `f₂` proper morphisms to `S'`, and $K \in
D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$.  If `f₂` is flat and `K` is relatively perfect over `Y₁`,
then $\mathbf{L}(t')^*K$ is relatively perfect over $Y_1 \times_{S'} T$; if `f₁` is flat and `K` is
relatively perfect over `Y₂`, it is relatively perfect over $Y_2 \times_{S'} T$.

Source statement: Let $t\colon T \to S$ be a morphism of Noetherian algebraic spaces, and let
$f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be proper morphisms of algebraic spaces with $f_2$
(resp.\ $f_1$) flat.  Consider the commutative diagram \eqref{diag:fm_cube_pullback} obtained by
base change along $t$.  Let $K\in D_{\operatorname{qc}}(Y_1 \times_{S} Y_2)$ be relatively perfect
over $Y_1$ (resp.\ over $Y_2$).  Then $\mathbf{L}(t^\prime)^\ast K$ is relatively perfect over
$Y_1\times_ST$ (resp.\ over $Y_2\times_ST$). -/
theorem cor_noetherian_base_change_for_relative_perfectness (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : Dqc _ K) :
    (IsFlatHom f₂ → IsRelPerfOverFst f₁ f₂ K →
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      (IsFlatHom f₁ → IsRelPerfOverSnd f₁ f₂ K →
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)) := by
  sorry

end Cube

attribute [local instance] sheafTensor_additive_inverseImageRingedSite_over
  sheafTensor_obj_additive_inverseImageRingedSite_over
  hasMapBifunctor_sheafTensor_inverseImageRingedSite_over
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective in
/-- **Remark 6.19** (`rem:comparison_stacks_project`): let `f : Y ⟶ X` be a morphism of
quasi-compact quasi-separated algebraic spaces which is flat and locally of finite presentation, and
`E` a pseudo-coherent object of $D(\mathcal{O}_Y)$.  Then `E` is `X`-perfect in the sense of the
Stacks Project (Tag 0DKN) if and only if `E` is `f`-perfect.

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces which is flat and locally of finite presentation.  In [Tag 0DKN], a pseudocoherent
$E\in D(\mathcal{O}_Y)$ is called $X$-perfect if it locally has finite tor-dimension as an object of
$D(f^{-1}\mathcal{O}_X)$.  This agrees with $f$-perfectness. -/
theorem rem_comparison_stacks_project {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hf : IsFlat B S hS f.hom) (hf' : IsLocallyOfFinitePresentation B S hS f.hom)
    (E : D B S hS Y) (hE : DCAG.AlgebraicSpace.IsPseudoCoherent Y E) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hf hf' E ↔
      DCAG.RelativelyPerfect.IsRelativelyPerfect f E := by
  sorry

/-! ### Section 7.2: the base change morphisms on `D_qc` -/

section BaseChangeMorphisms

open CategoryTheory.Functor DCAG.Mates

section Square

variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`) on `D_qc`: for a commutative
square `p' ≫ q = q' ≫ p` of quasi-compact quasi-separated algebraic spaces, the
pseudofunctoriality isomorphisms `λ : L(p')^* Lq^* ≅ L(q')^* Lp^*` and
`ρ : Rp_* Rq'_* ≅ Rq_* Rp'_*` are conjugate for the composites of the adjunctions
`L(-)^* ⊣ R(-)_*`.

Source statement: The pseudofunctoriality isomorphisms $\lambda_\square\colon
\mathbf{L}(p^\prime)^\ast\mathbf{L}q^\ast \xrightarrow{\cong}
\mathbf{L}(q^\prime)^\ast\mathbf{L}p^\ast$, $\rho_\square\colon
\mathbf{R}p_\ast\mathbf{R}q^\prime_\ast \xrightarrow{\cong}
\mathbf{R}q_\ast\mathbf{R}p^\prime_\ast$, are conjugate to each other. -/
theorem lem_pseudofunctoriality_isos_are_conjugate_dqc (sq : CommSq p' q' q p) :
    conjugateEquiv ((adjQc p).comp (adjQc q')) ((adjQc q).comp (adjQc p')) (lamQc sq).hom =
      (rhoQc sq).hom := by
  sorry

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`): for a commutative square, the
left mate of `ρ` with respect to `L(q')^* ⊣ Rq'_*` and `Lq^* ⊣ Rq_*` and the right mate of `λ`
with respect to `L(p')^* ⊣ Rp'_*` and `Lp^* ⊣ Rp_*` are the same morphism
`Lq^* Rp_* ⟶ Rp'_* L(q')^*`.  The definition of `ϑ` in
`DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Defs.lean` is the second
description.

Source statement: The \textbf{$^\ast$-$_\ast$ base change morphism} $\vartheta_\square\colon
\mathbf{L}q^\ast\mathbf{R}p_\ast \to \mathbf{R}p^\prime_\ast \mathbf{L}(q^\prime)^\ast$ is
defined by any of the following descriptions, giving rise to the same morphism: (1) The left mate
of the pseudofunctoriality isomorphism $\rho_\square\colon
\mathbf{R}p_\ast\mathbf{R}q^\prime_\ast
\xrightarrow{\cong}\mathbf{R}q_\ast\mathbf{R}p^\prime_\ast$ with respect to the adjunctions
$\mathbf{L}(q^\prime)^\ast\dashv\mathbf{R}q^\prime_\ast$ and
$\mathbf{L}q^\ast\dashv\mathbf{R}q_\ast$.  (2) The right mate of the pseudofunctoriality
isomorphism $\lambda_\square\colon \mathbf{L}(p^\prime)^\ast\mathbf{L}q^\ast
\xrightarrow{\cong}\mathbf{L}(q^\prime)^\ast\mathbf{L}p^\ast$ with respect to the adjunctions
$\mathbf{L}(p^\prime)^\ast\dashv\mathbf{R}p^\prime_\ast$ and
$\mathbf{L}p^\ast\dashv\mathbf{R}p_\ast$. -/
theorem def_upper_star_lower_star_bc (sq : CommSq p' q' q p) :
    (mateEquiv (adjQc q') (adjQc q)).symm (rhoQc sq).hom =
      mateEquiv (adjQc p) (adjQc p') (lamQc sq).hom := by
  sorry

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), comparison with the Stacks
Project: for `E` in `D_qc(X)`, the component of `ϑ` at `E` is the base change map
`Lq^* Rp_* E ⟶ Rp'_* L(q')^* E` of Tag 07A7.  An addition to the printed statement, which defines
`ϑ` as in `def_upper_star_lower_star_bc`. -/
theorem def_upper_star_lower_star_bc_components (sq : CommSq p' q' q p)
    (w : q'.hom ≫ p.hom = p'.hom ≫ q.hom) (E : (Dqc X.obj).FullSubcategory) :
    ((thetaQc sq).app E).hom =
      smallEtaleDerivedModuleBaseChangeMap B S hS p.hom q.hom p'.hom q'.hom w E.obj := by
  sorry

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`), the equivalence in its
hypothesis: for a commutative square, `ϑ` is an isomorphism if and only if `ξ` is.

Source statement: Assume $\vartheta_\square$ is an isomorphism (equivalently, $\xi_\square$ is an
isomorphism). -/
theorem def_upper_star_upper_cross_bc_iff (sq : CommSq p' q' q p) :
    IsIso (thetaQc sq) ↔ IsIso (xiQc sq) := by
  sorry

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`): for a commutative square whose
`ϑ` is an isomorphism, `ξ` is an isomorphism, and the left mate of `ξ⁻¹` with respect to
`Lq^* ⊣ Rq_*` and `L(q')^* ⊣ Rq'_*` is `β`, which
`DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Defs.lean` defines as
the right mate of
`ϑ⁻¹` with respect to `Rp_* ⊣ p^×` and `Rp'_* ⊣ (p')^×`.

Source statement: Assume $\vartheta_\square$ is an isomorphism (equivalently, $\xi_\square$ is an
isomorphism).  The \textbf{$^\ast$-$^\times$ base change morphism} $\beta_\square\colon
\mathbf{L}(q^\prime)^\ast p^\times \to (p^\prime)^\times\mathbf{L}q^\ast$ is defined by any of
the following equivalent descriptions, giving rise to the same morphism: (1) The right mate of
$\vartheta_\square^{-1}\colon \mathbf{R}p^\prime_\ast \mathbf{L}(q^\prime)^\ast \to
\mathbf{L}q^\ast\mathbf{R}p_\ast$ with respect to the adjunctions $\mathbf{R}p_\ast\dashv
p^\times$ and $\mathbf{R}p_\ast^\prime\dashv(p^\prime)^\times$.  (2) The left mate of
$\xi_\square^{-1}\colon p^\times\mathbf{R}q_\ast \to \mathbf{R}q^\prime_\ast(p^\prime)^\times$
with respect to the adjunctions $\mathbf{L}q^\ast\dashv\mathbf{R}q_\ast$ and
$\mathbf{L}(q^\prime)^\ast \dashv \mathbf{R}q^\prime_\ast$. -/
theorem def_upper_star_upper_cross_bc (sq : CommSq p' q' q p) [IsIso (thetaQc sq)] :
    ∃ _ : IsIso (xiQc sq), (mateEquiv (adjQc q) (adjQc q')).symm (inv (xiQc sq)) = betaQc sq := by
  sorry

/-- **Remark 7.16**, the composite: for a commutative square whose `ϑ` is an isomorphism, `β` at
`E` is the composite of `L(q')^* p^×(η_q)`, `L(q')^*(ξ⁻¹) Lq^*` and `ε_{q'} (p')^× Lq^*`.  That
description (1) of Lemma-Definition 7.15 is the morphism of [Bergh–Schnürer, Example 4.4] is said
at the definition of `β` in
`DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Defs.lean`.

Source statement: [Description (2)] made out explicit is the composite $\mathbf{L}(q^\prime)^\ast
p^\times \xrightarrow{ \mathbf{L}(q^\prime)^\ast p^\times(\eta_q)} \mathbf{L}(q^\prime)^\ast
p^\times\mathbf{R}q_\ast\mathbf{L}q^\ast \xrightarrow{\mathbf{L}(q^\prime)^\ast(\xi_\square^{-1})
\mathbf{L}q^\ast} \mathbf{L}(q^\prime)^\ast \mathbf{R}q^\prime_\ast (p^\prime)^\times
\mathbf{L}q^\ast \xrightarrow{ \epsilon_{q^\prime} (p^\prime)^\times \mathbf{L}q^\ast}
(p^\prime)^\times\mathbf{L}q^\ast$, where
$\eta_q\colon 1\to\mathbf{R}q_\ast\mathbf{L}q^\ast$ is the unit of
$\mathbf{L}q^\ast\dashv\mathbf{R}q_\ast$, and
$\epsilon_{q^\prime}\colon \mathbf{L}(q^\prime)^\ast \mathbf{R}q^\prime_\ast \to 1$ is the counit of
$\mathbf{L}(q^\prime)^\ast \dashv\mathbf{R}q^\prime_\ast$. -/
theorem remark_7_16_composite (sq : CommSq p' q' q p) [IsIso (thetaQc sq)] :
    ∃ _ : IsIso (xiQc sq), ∀ E, (betaQc sq).app E =
      (pullQc q'.hom).map ((DCAG.Mates.upperTimes p).map ((adjQc q).unit.app E)) ≫
        (pullQc q'.hom).map ((inv (xiQc sq)).app ((pullQc q.hom).obj E)) ≫
          (adjQc q').counit.app ((DCAG.Mates.upperTimes p').obj
            ((pullQc q.hom).obj E)) := by
  sorry

/-- **Remark 7.16**, the comparison with the Stacks Project: for a fibered tor-independent
square, `ϑ` is an isomorphism and `β` is the base change map of Tag 0E5D, which is defined for
such squares.

Source statement: The composite [of description (2)] is exactly [Stacks, Tag 0E5D]. -/
theorem remark_7_16_stacks (sq : CommSq p' q' q p)
    (hsq : IsPullback q'.hom p'.hom p.hom q.hom)
    (h : Space.TorIndependent X.obj.2 Z'.obj.2 Z.obj.2 p.hom.hom q.hom.hom) :
    ∃ _ : IsIso (thetaQc sq), betaQc sq =
      quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal hsq X.property.1
        X.property.2 Z.property.2
        Z'.property.1 Z'.property.2 h := by
  sorry

/-- **Lemma 7.19** (`lem:etale_presen_bc`): for a fibered square of quasi-compact quasi-separated
algebraic spaces with `q` étale, `ϑ` is an isomorphism.

Source statement: Assume [the square] is fibered.  The base change morphism [$\vartheta_\square$] is
an isomorphism if $q$ is \'{e}tale. -/
theorem lem_etale_presen_bc (sq : CommSq p' q' q p) (hsq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hq : IsEtale B S hS q.hom.hom) : IsIso (thetaQc sq) := by
  sorry

/-- **Lemma 7.20** (`lem:characterize_tor-independence`): for a fibered square of quasi-compact
quasi-separated algebraic spaces, `ϑ` is an isomorphism, `ξ` is an isomorphism, and the square is
tor-independent, are equivalent.

Source statement: Assume [the square] is fibered.  The following are equivalent: (1) The morphism
$\vartheta_\square$ is an isomorphism.  (2) The morphism $\xi_\square$ is an isomorphism.  (3)
The square is tor-independent. -/
theorem lem_characterize_tor_independence (sq : CommSq p' q' q p)
    (hsq : IsPullback q'.hom p'.hom p.hom q.hom) :
    List.TFAE [IsIso (thetaQc sq), IsIso (xiQc sq),
      Space.TorIndependent X.obj.2 Z'.obj.2 Z.obj.2 p.hom.hom q.hom.hom] := by
  sorry

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.17 (1)** (`lem:upper_star_lower_star_pastes_horizontally`) on `D_qc`: for
commutative squares `sl` (left) and `sr` (right) of quasi-compact quasi-separated algebraic
spaces pasted along `f'`, under `L(h' ≫ h)^* ≅ L(h')^* Lh^*` and `L(g' ≫ g)^* ≅ L(g')^* Lg^*` the
`^*`-`_*` base change morphism of the outer rectangle is `(ϑ_l Lg^*) ∘ (L(h')^* ϑ_r)`.

Source statement: Let $\vartheta_{l}\colon \mathbf{L}(h^\prime)^\ast \mathbf{R}f^\prime_\ast \to
\mathbf{R}f^{\prime\prime}_\ast \mathbf{L}(g^\prime)^\ast$, $\vartheta_{r}\colon
\mathbf{L}h^\ast\mathbf{R}f_\ast \to \mathbf{R}f^\prime_\ast \mathbf{L}g^\ast$, be the base
change morphisms for the left and right squares.  Then, under the canonical pseudofunctorial
identifications, the $^\ast$-$_\ast$ base change morphisms for the outer rectangle is the
composite $\mathbf{L}(h^\prime)^\ast\mathbf{L}h^\ast\mathbf{R}f_\ast
\xrightarrow{\mathbf{L}(h^\prime)^\ast \vartheta_r}
\mathbf{L}(h^\prime)^\ast\mathbf{R}f_\ast^\prime\mathbf{L}g^\ast
\xrightarrow{\vartheta_l\mathbf{L}g^\ast}
\mathbf{R}f_\ast^{\prime\prime}\mathbf{L}(g^\prime)^\ast \mathbf{L}g^\ast$. -/
theorem lem_upper_star_lower_star_pastes_horizontally_dqc (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    thetaQc (sl.vert_comp sr) =
      whiskerLeft (pushSp f) (pullCompQc h' h).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (thetaQc sr) (pullQc h'.hom) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (pullQc g.hom) (thetaQc sl) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (pullCompQc g' g).inv (pushSp f'') := by
  sorry

/-- **Lemma 7.17 (2)** (`lem:lower_star_upper_cross_pastes_horizontally`) on `D_qc`: for
commutative squares `sl` (left) and `sr` (right) of quasi-compact quasi-separated algebraic
spaces pasted along `f'`, under `R(g' ≫ g)_* ≅ Rg_* Rg'_*` and `R(h' ≫ h)_* ≅ Rh_* Rh'_*` the
`_*`-`^×` base change morphism of the outer rectangle is `(ξ_r Rh'_*) ∘ (Rg_* ξ_l)`.

Source statement: Let $\xi_{l}\colon \mathbf{R}g^\prime_\ast (f^{\prime\prime})^\times \to
(f^\prime)^\times \mathbf{R}h^\prime_\ast$, $\xi_{r}\colon \mathbf{R}g_\ast(f^\prime)^\times \to
f^\times\mathbf{R}h_\ast$, be the base change morphisms for the left and right squares.  Then,
under the canonical pseudofunctorial identifications, the $_\ast$-$^\times$ base change morphism
for the outer rectangle is the composite
$\mathbf{R}g_\ast\mathbf{R}g_\ast^\prime(f^{\prime\prime})^\times
\xrightarrow{\mathbf{R}g_\ast\xi_l} \mathbf{R}g_\ast(f^\prime)^\times\mathbf{R}h_\ast^\prime
\xrightarrow{\xi_r\mathbf{R}h^\prime_\ast} f^\times\mathbf{R}h_\ast\mathbf{R}h^\prime_\ast$. -/
theorem lem_lower_star_upper_cross_pastes_horizontally_dqc (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    xiQc (sl.vert_comp sr) =
      whiskerLeft (DCAG.Mates.upperTimes f'') (pushCompQc g' g).hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight (xiQc sl) (pushSp g) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (pushSp h') (xiQc sr) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (pushCompQc h' h).inv (DCAG.Mates.upperTimes f) := by
  sorry

/-- **Lemma 7.21 (1)** (`lem:tor-independence_pastes`): if the left and right squares are fibered
and tor-independent, then the outer rectangle is fibered and tor-independent.

Source statement: [...] consider a commutative diagram of quasi-compact quasi-separated algebraic
spaces in which the two squares are fibered and tor-independent.  Then: The outer rectangle is
fibered and tor-independent. -/
theorem lem_tor_independence_pastes (sl : IsPullback g'.hom f''.hom f'.hom h'.hom)
    (sr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : Space.TorIndependent X'.obj.2 Y''.obj.2 Y'.obj.2 f'.hom.hom h'.hom.hom)
    (hr : Space.TorIndependent X.obj.2 Y'.obj.2 Y.obj.2 f.hom.hom h.hom.hom) :
    IsPullback (g' ≫ g).hom f''.hom f.hom (h' ≫ h).hom ∧
      Space.TorIndependent X.obj.2 Y''.obj.2 Y.obj.2 f.hom.hom (h' ≫ h).hom.hom := by
  sorry

/-- **Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`) on `D_qc`: if the left
square `sl` and the right square `sr` are fibered and tor-independent, then `ϑ` of both squares
and of the outer rectangle is an isomorphism, and under `L(h' ≫ h)^* ≅ L(h')^* Lh^*` and
`L(g' ≫ g)^* ≅ L(g')^* Lg^*` the `^*`-`^×` base change morphism of the outer rectangle is
`(β_l Lh^*) ∘ (L(g')^* β_r)`.

Source statement: Let $\beta_{l}\colon \mathbf{L}(g^\prime)^\ast (f^\prime)^\times \to
(f^{\prime\prime})^\times \mathbf{L}(h^\prime)^\ast$, $\beta_{r}\colon \mathbf{L}g^\ast f^\times
\to (f^\prime)^\times\mathbf{L}h^\ast$, be the base change morphisms [...] for the left and right
squares [...].  Then, under the canonical pseudofunctorial identifications, the $^\ast$-$^\times$
base change morphism for the outer rectangle [...] is the composite $\mathbf{L}(g^\prime)^\ast
\mathbf{L}g^\ast f^\times \xrightarrow{\mathbf{L}(g^\prime)^\ast \beta_{r}}
\mathbf{L}(g^\prime)^\ast (f^\prime)^\times \mathbf{L}h^\ast \xrightarrow{\beta_{l}
\mathbf{L}h^\ast} (f^{\prime\prime})^\times \mathbf{L}(h^\prime)^\ast \mathbf{L}h^\ast$. -/
theorem lem_upper_star_upper_cross_pastes_horizontally_dqc (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) (hsl : IsPullback g'.hom f''.hom f'.hom h'.hom)
    (hsr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : Space.TorIndependent X'.obj.2 Y''.obj.2 Y'.obj.2 f'.hom.hom h'.hom.hom)
    (hr : Space.TorIndependent X.obj.2 Y'.obj.2 Y.obj.2 f.hom.hom h.hom.hom) :
    ∃ (_ : IsIso (thetaQc sl)) (_ : IsIso (thetaQc sr)) (_ : IsIso (thetaQc (sl.vert_comp sr))),
      betaQc (sl.vert_comp sr) =
        whiskerLeft (DCAG.Mates.upperTimes f) (pullCompQc g' g).hom ≫
          (Functor.associator _ _ _).inv ≫
          whiskerRight (betaQc sr) (pullQc g'.hom) ≫ (Functor.associator _ _ _).hom ≫
            whiskerLeft (pullQc h.hom) (betaQc sl) ≫ (Functor.associator _ _ _).inv ≫
              whiskerRight (pullCompQc h' h).inv (DCAG.Mates.upperTimes f'') := by
  sorry

end Pasting

section VerticalPasting

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : Sp B S hS} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁}
  {q₁ : Z₁' ⟶ Z₁} {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

/-- **Remark 7.18 (2)** (`rem:hor_pasting_bc2`) on `D_qc`: the analogue of Lemma 7.17 (1) for
vertical pasting.  For commutative squares `s` (upper) and `t` (lower) of quasi-compact
quasi-separated algebraic spaces, under `R(p₁ ≫ p₂)_* ≅ Rp₂_* Rp₁_*` and
`R(p'₁ ≫ p'₂)_* ≅ Rp'₂_* Rp'₁_*` the `^*`-`_*` base change morphism of the composite is
`(Rp'₂_* ϑ_s) ∘ (ϑ_t Rp₁_*)`.  The squares need not be fibered.

Source statement: The analogous statement to Lemma 7.17 (1) for vertical pasting of fibered
squares holds, see [Stacks, Tag 0E46] or [Lipman, (3.7.2) (ii)]. -/
theorem rem_hor_pasting_bc2_dqc (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂) :
    thetaQc (s.horiz_comp t) =
      whiskerRight (pushCompQc p₁ p₂).hom (pullQc q₂.hom) ≫
        TwoSquare.hComp (thetaQc s) (thetaQc t) ≫
          whiskerLeft (pullQc q'₁.hom) (pushCompQc p'₁ p'₂).inv := by
  sorry

/-- **Remark 7.22 (2)** (`rem:hor_pasting_beta2`) on `D_qc`: the analogue of Lemma 7.21 for
vertical pasting.  If the upper square `s` and the lower square `t` are fibered and
tor-independent, then the composite is fibered and tor-independent, `ϑ` of the three squares is
an isomorphism, and `β` of the composite is the pasting of `β_t` and `β_s`, under the conjugates
`(p₁ ≫ p₂)^× ≅ p₁^× p₂^×` and `(p'₁ ≫ p'₂)^× ≅ (p'₁)^× (p'₂)^×` of the composition isomorphisms
of `R(-)_*`.

Source statement: The analogous statement to Lemma 7.21 (2) for vertical pasting of fibered
squares holds [Stacks, Tag 0E5E]. -/
theorem rem_hor_pasting_beta2_dqc (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    (hs : IsPullback q'₁.hom p'₁.hom p₁.hom q₁.hom) (ht : IsPullback q₁.hom p'₂.hom p₂.hom q₂.hom)
    (hs' : Space.TorIndependent X₁.obj.2 Z₁'.obj.2 Z₁.obj.2 p₁.hom.hom q₁.hom.hom)
    (ht' : Space.TorIndependent Z₁.obj.2 Z₂'.obj.2 Z₂.obj.2 p₂.hom.hom q₂.hom.hom) :
    (IsPullback q'₁.hom (p'₁ ≫ p'₂).hom (p₁ ≫ p₂).hom q₂.hom ∧
      Space.TorIndependent X₁.obj.2 Z₂'.obj.2 Z₂.obj.2 (p₁ ≫ p₂).hom.hom q₂.hom.hom) ∧
    ∃ (_ : IsIso (thetaQc s)) (_ : IsIso (thetaQc t)) (_ : IsIso (thetaQc (s.horiz_comp t))),
      betaQc (s.horiz_comp t) =
        whiskerRight (conjugateIsoEquiv ((DCAG.Mates.upperTimesAdj p₁).comp
          (DCAG.Mates.upperTimesAdj p₂))
            (DCAG.Mates.upperTimesAdj (p₁ ≫ p₂)) (pushCompQc p₁ p₂)).inv (pullQc q'₁.hom) ≫
          TwoSquare.hComp (betaQc t) (betaQc s) ≫
            whiskerLeft (pullQc q₂.hom)
              (conjugateIsoEquiv ((DCAG.Mates.upperTimesAdj p'₁).comp
                (DCAG.Mates.upperTimesAdj p'₂))
                (DCAG.Mates.upperTimesAdj (p'₁ ≫ p'₂)) (pushCompQc p'₁ p'₂)).hom := by
  sorry

end VerticalPasting

-- AxiomMath proves these properties again; this choice makes the terms independent of imports.
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Remark 7.23 (3)** (`rem:abstract_nonsense_for_base_change3`), the instance of algebraic
spaces: for `D_qc` of quasi-compact quasi-separated algebraic spaces, the pseudofunctor `L(-)^*`
with the adjoint triples `Lf^* ⊣ Rf_* ⊣ f^×` extends in exactly one way to an adjoint triple of
pseudofunctors: there is exactly one choice of unit and composition isomorphisms of `R(-)_*` and
`(-)^×` with which the data form an adjoint triple (`IsAdjointTriple`).

Source statement: Suppose we have a contravariant $^{\ast}$ or a covariant $_{\ast}$ pseudofunctor
on $\mathbf{S}$. Suppose furthermore that for each morphism $f\colon X\to Y$ on $\mathbf{S}$, there
is an adjoint triple $f^\ast\dashv f_\ast\dashv f^\times$, that we fix for each $f$. Then the data
of these adjoint triples extend uniquely to an adjoint triple of pseudofunctors $(^{\ast},\,
_{\ast},\, ^{\times})$. [...] Two instances where this result applies to are [...] or for
quasi-compact quasi-separated algebraic spaces, Lemma 2.13. -/
theorem rem_abstract_nonsense_for_base_change3_dqc :
    ∃! d : (∀ X : Sp B S hS, pushSp (𝟙 X) ≅ 𝟭 (Dqc X.obj).FullSubcategory) ×
        (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
          pushSp (f ≫ g) ≅ pushSp f ⋙ pushSp g) ×
        (∀ X : Sp B S hS, DCAG.Mates.upperTimes (𝟙 X) ≅
          𝟭 (Dqc X.obj).FullSubcategory) ×
        (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
          DCAG.Mates.upperTimes (f ≫ g) ≅
            DCAG.Mates.upperTimes g ⋙ DCAG.Mates.upperTimes f),
      IsAdjointTriple (fun X : Sp B S hS ↦ (Dqc X.obj).FullSubcategory)
        (fun {X Y} (f : X ⟶ Y) ↦ pullQc f.hom) (fun {X Y} (f : X ⟶ Y) ↦ pushSp f)
        (fun {X Y} (f : X ⟶ Y) ↦ DCAG.Mates.upperTimes f)
        (fun {X Y} (f : X ⟶ Y) ↦ adjQc f)
        (fun {X Y} (f : X ⟶ Y) ↦ DCAG.Mates.upperTimesAdj f) (fun X ↦ pullIdQc X)
        (fun {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) ↦ pullCompQc f g) d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  sorry

end BaseChangeMorphisms

section SchemePseudofunctor

open DCAG.Duality

attribute [local instance 20000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
-- AxiomMath proves this property again for closed immersions; this choice makes the terms
-- independent of imports.
attribute [local instance 10000]
  DerivedPushforward.isLeftAdjoint_quasiCoherentDerivedPushforward_of_qcqs

variable (P : ObjectProperty Scheme.{u}) [∀ X : P.FullSubcategory, CompactSpace X.obj]
  [∀ X : P.FullSubcategory, QuasiSeparatedSpace X.obj]

/-- **Remark 7.23 (3)** (`rem:abstract_nonsense_for_base_change3`), the instance of schemes: let `P`
be a full subcategory of the category of schemes whose objects are quasi-compact and
quasi-separated.  For `D_qc` of the schemes in `P`, the pseudofunctor `L(-)^*` with the adjoint
triples `Lf^* ⊣ Rf_* ⊣ f^×` extends in exactly one way to an adjoint triple of pseudofunctors: there
is exactly one choice of unit and composition isomorphisms of `R(-)_*` and `(-)^×` with which the
data form an adjoint triple (`IsAdjointTriple`).

Source statement: Suppose we have a contravariant $^{\ast}$ or a covariant $_{\ast}$ pseudofunctor
on $\mathbf{S}$. Suppose furthermore that for each morphism $f\colon X\to Y$ on $\mathbf{S}$, there
is an adjoint triple $f^\ast\dashv f_\ast\dashv f^\times$, that we fix for each $f$. Then the data
of these adjoint triples extend uniquely to an adjoint triple of pseudofunctors $(^{\ast},\,
_{\ast},\, ^{\times})$. [...] Two instances where this result applies to are $D_{\operatorname{qc}}$
for quasi-compact separated schemes [Lipman, (3.10), first paragraph] [...].

The printed case is the one where `P` consists of the quasi-compact separated schemes.  The unit and
composition isomorphisms of `L(-)^*` are AxiomMath's, of Stacks 0D5S. -/
theorem rem_abstract_nonsense_for_base_change3_scheme :
    ∃! d : (∀ X : P.FullSubcategory, quasiCoherentDerivedPushforward (𝟙 X : X ⟶ X).hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            𝟭 (quasiCoherentDerivedCategory X.obj)) ×
        (∀ {X Y Z : P.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
          quasiCoherentDerivedPushforward (f ≫ g).hom
              (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            quasiCoherentDerivedPushforward f.hom
                (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
              quasiCoherentDerivedPushforward g.hom
                (isQuasicoherent_homology_derivedPushforward_of_qcqs _)) ×
        (∀ X : P.FullSubcategory, twistedInverseImage (𝟙 X : X ⟶ X).hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            𝟭 (quasiCoherentDerivedCategory X.obj)) ×
        (∀ {X Y Z : P.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
          twistedInverseImage (f ≫ g).hom
              (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            twistedInverseImage g.hom (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
              twistedInverseImage f.hom (isQuasicoherent_homology_derivedPushforward_of_qcqs _)),
      IsAdjointTriple (fun X : P.FullSubcategory ↦ quasiCoherentDerivedCategory X.obj)
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedPullback' f.hom)
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedPushforward f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ twistedInverseImage f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedAdjunction f.hom
          (isQuasicoherent_homology_derivedPullback' _)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ twistedInverseImageAdjunction f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun X ↦ quasiCoherentDerivedPullbackIdIso X.obj
          (isQuasicoherent_homology_derivedPullback' _))
        (fun {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) ↦
          (quasiCoherentDerivedPullbackCompIso f.hom g.hom).symm)
        d.1 d.2.1 d.2.2.1 d.2.2.2 := by
  sorry

end SchemePseudofunctor

/-! ### Section 8: derived reflexivity -/

section Reflexivity

open DCAG.Reflexivity

/-- **Remark 8.2**: for `E` and `A` in `D(X)`, the canonical morphism $E \to
\mathbb{R}\mathcal{H}\mathit{om}(\mathbb{R}\mathcal{H}\mathit{om}(E, A), A)$ of Definition 8.1 is
the image of the identity of $\mathbb{R}\mathcal{H}\mathit{om}(E, A)$ under the three bijections of
the display: tensor-Hom, symmetry of $\otimes^{\mathbf{L}}$, tensor-Hom.

Source statement: [...] the canonical morphism is obtained via the following sequence of
adjunctions: $\operatorname{Hom} ( \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A) ,
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A) ) \cong \operatorname{Hom} (
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A) \otimes^{\mathbf{L}} E , A ) \cong
\operatorname{Hom} ( E \otimes^{\mathbf{L}} \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E ,
A) , A) \cong \operatorname{Hom}(E, \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E, A ) , A ))$. Take the morphism obtained from
the identity of $\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} (E , A)$. -/
theorem remark_8_2 {X : AlgebraicSpaces B S hS} (E A : D B S hS X) :
    reflexMap E A = (tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A
      ((((tensorBraiding X).app E).app (sheafHomObj E A)).hom ≫
        ((tensorSheafHomAdj E).homEquiv (sheafHomObj E A) A).symm (𝟙 _)) := by
  sorry

/-- **Lemma 8.3** (`lem:derived_reflexive_by_covers`), the equivalences: let `X` be a Noetherian
algebraic space and `E`, `A` in $D^b_{\mathrm{coh}}(X)$ such that `E` and
$\mathbb{R}\mathcal{H}\mathit{om}(E, A)$ are bounded pseudo-coherent complexes.  The following are
equivalent: `E` is derived `A`-reflexive; there is an isomorphism $E \cong
\mathbb{R}\mathcal{H}\mathit{om}(\mathbb{R}\mathcal{H}\mathit{om}(E, A), A)$; $\mathbf{L}s^*E$ is
derived $\mathbf{L}s^*A$-reflexive for every quasi-compact quasi-separated étale morphism `s` from a
scheme to `X`; this holds for some étale presentation `s` of `X`.

Source statement: Let $X$ be a Noetherian algebraic space.  Consider $E,A\in
D^b_{\operatorname{coh}}(X)$ such that $E$ and $\operatorname{\mathbb{R}\mathcal{H}\!
\mathit{om}}(E, A)$ are bounded pseudocoherent complexes.  Then the following are equivalent: (1)
$E$ is derived $A$-reflexive (2) there exists an isomorphism $E\to
\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}} ( \operatorname{\mathbb{R}\mathcal{H}\!
\mathit{om}}(E, A) , A)$ (3) $\mathbf{L}s^\ast E$ is derived $\mathbf{L}s^\ast A$-reflexive for
every quasi-compact quasi-separated \'{e}tale morphism $s\colon Y \to X$ from a scheme (4) there
exists an \'{e}tale presentation $s\colon Y \to X$ such that $\mathbf{L}s^\ast E$ is derived
$\mathbf{L}s^\ast A$-reflexive. -/
theorem lem_derived_reflexive_by_covers {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (E A : D B S hS X) (hE : DbCoh X E) (hA : DbCoh X A) (hE' : IsBoundedPseudoCoherent E)
    (hEA : IsBoundedPseudoCoherent (sheafHomObj E A)) :
    List.TFAE
      [IsDerivedReflexive E A,
        Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A),
        ∀ (Y : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS Y ⟶ X),
          IsQuasiCompact B S hS s.hom → IsQuasiSeparated B S hS s.hom → IsEtale B S hS s.hom →
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A),
        ∃ (Y : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS Y ⟶ X),
          IsEtale B S hS s.hom ∧ IsFinitePresentation B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)] := by
  sorry

/-- **Lemma 8.3** (`lem:derived_reflexive_by_covers`), the last sentence: if `A` and `A'` are
isomorphic objects of `D(X)`, then `E` is derived `A`-reflexive if and only if it is derived
`A'`-reflexive.

Source statement: Let $X$ be a Noetherian algebraic space. Consider $E,A\in
D^b_{\operatorname{coh}}(X)$ such that $E$ and $\operatorname{\mathbb{R}\mathcal{H}\!
\mathit{om}}(E, A)$ are bounded pseudocoherent complexes. [...] Moreover, if $A$ and $B$ are
isomorphic objects of $D(X)$, then $E$ is derived $A$-reflexive if, and only if, it is derived
$B$-reflexive. -/
theorem lem_derived_reflexive_by_covers_of_iso
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (E A A' : D B S hS X) (hE : DbCoh X E) (hA : DbCoh X A) (hE' : IsBoundedPseudoCoherent E)
    (hEA : IsBoundedPseudoCoherent (sheafHomObj E A)) (e : A ≅ A') :
    IsDerivedReflexive E A ↔ IsDerivedReflexive E A' := by
  sorry

/-- **Example 8.4** (`ex:relative_dualizing_is_bounded`): let `f : Y ⟶ X` be a proper flat morphism
of Noetherian algebraic spaces.  Then $f^!\mathcal{O}_X \in D^b_{\mathrm{coh}}(Y)$, where $f^! =
\mathbf{L}j^* \circ p^\times$ for any compactification $f = p \circ j$ of `f`.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic spaces.
Then $f^! \mathcal{O}_X \in D^b_{\operatorname{coh}}(Y)$. -/
theorem ex_relative_dualizing_is_bounded {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (hf' : IsFlatHom f) (c : DCAG.Duality.Compactification f) :
    DbCoh Y ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)).obj := by
  sorry

/-- **Lemma 8.5** (`lem:involution_for_f_perfect`): let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces, $f^! = \mathbf{L}j^* \circ p^\times$ for a compactification $f = p
\circ j$, and $\omega = f^!\mathcal{O}_X$.  Let `E` be an `f`-perfect pseudo-coherent complex on
`Y`, and let $H = \mathbf{R}\mathcal{H}\mathit{om}(E, -)$ and $H' =
\mathbf{R}\mathcal{H}\mathit{om}(H(\omega), -)$ be right adjoints of $- \otimes^{\mathbf{L}} E$ and
$- \otimes^{\mathbf{L}} H(\omega)$ on $D_{\mathrm{qc}}(Y)$.  Then the canonical morphism $E \to
H'(\omega)$, the transpose of the symmetry followed by the evaluation, is an isomorphism, and `E` is
derived $\omega$-reflexive.

Source statement: Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  If $E$
is an $f$-perfect pseudocoherent complex on $Y$, then there exists a canonical isomorphism $E \to
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} ( \operatorname{\mathbf{R}\mathcal{H}\!
\mathit{om}}(E, f^! \mathcal{O}_{X}) , f^! \mathcal{O}_{X})$.  In fact, $E$ is derived $f^!
\mathcal{O}_{X}$-reflexive. -/
theorem lem_involution_for_f_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (c : DCAG.Duality.Compactification f) (E : (Dqc Y).FullSubcategory)
    (hE : DCAG.RelativelyPerfect.IsRelativelyPerfect f E.obj)
    (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H H' : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (adjH : tensorQcRight (H.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))) ⊣ H') :
    IsIso (qcReflexMapOfAdj adjE ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)) adjH) ∧
      IsDerivedReflexive E.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)).obj := by
  sorry

end Reflexivity

/-! ### Section 9: base change for adjoints -/

/-- **Lemma 9.1** (`lem:base_change_relative_formula`): in a cartesian square of Noetherian
algebraic spaces with sides `f : Y ⟶ X`, `g : X' ⟶ X`, `f' : Y' ⟶ X'` and `g' : Y' ⟶ Y`, let `f` be
proper, flat and of finite presentation.  Then the base change morphism $\mathbf{L}(g')^*f^\times E
\to (f')^\times\mathbf{L}g^*E$ of Stacks 0E5D is an isomorphism for every `E` in
$D_{\mathrm{qc}}(X)$.

`f` and `f'` are proper, so that $f^!$ and $(f')^!$ are the right adjoints $f^\times$ and
$(f')^\times$ of $\mathbf{R}f_*$ and $\mathbf{R}f'_*$ (Lemma 2.22).  The square is Tor-independent
because `f` is flat; `hT` is that fact, which the definition of the morphism takes as an argument.
The bases `S` and `S'` of the source are `X` and `X'` here.

Source statement: Consider a fibered square of Noetherian algebraic spaces [...] where $f$ is
proper, finitely presented, and flat.  Then the base change morphism [Tag 0E5D]
$\beta_{f,g}(E)\colon \mathbf{L}(g^\prime)^\ast f^!E \to (f^\prime)^!\mathbf{L}g^\ast E$ is an
isomorphism for every $E\in D_{\operatorname{qc}}(S)$. -/
theorem lem_base_change_relative_formula {X Y X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hX' : IsNoetherianSpace X')
    (hY' : IsNoetherianSpace Y') (hf : IsProperHom f)
    (hf' : IsFinitePresentation B S hS f.hom) (hfl : IsFlatHom f)
    (hT : TorIndependent Y.2 X'.2 X.2 f.hom g.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hY.1 hY.2.1 hX.2.1
      hX'.1 hX'.2.1
      hT).app E) := by
  sorry

/-- **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`): in a cartesian square of
Noetherian algebraic spaces with sides `f : Y ⟶ X`, `g : X' ⟶ X`, `f' : Y' ⟶ X'` and `g' : Y' ⟶ Y`,
let `f` be proper and flat and `g` quasi-affine, and let $E \in D^b_{\mathrm{coh}}(Y)$ be
`f`-perfect.  Then the canonical morphism $\theta_E \colon
\mathbf{L}(g')^*\mathbf{R}\mathcal{H}\mathit{om}(E, f^!\mathcal{O}_X) \to
\mathbf{R}\mathcal{H}\mathit{om}(\mathbf{L}(g')^*E, (f')^!\mathcal{O}_{X'})$ is an isomorphism.  It
is the composite of the pullback morphism of Lemma 2.16 for $E$ and $f^!\mathcal{O}_X$ (Stacks 08JF)
with $\mathbf{R}\mathcal{H}\mathit{om}(1, \beta_{f,g}(\mathcal{O}_X))$, where
$\beta_{f,g}(\mathcal{O}_X) \colon \mathbf{L}(g')^*f^!\mathcal{O}_X \to
(f')^!\mathbf{L}g^*\mathcal{O}_X \cong (f')^!\mathcal{O}_{X'}$ is the morphism of Lemma 9.1.

As in Lemma 9.1, `f` and `f'` are proper, so that $f^! = f^\times$ and $(f')^! = (f')^\times$ (Lemma
2.22), and `hT` follows from the flatness of `f`.  `Q` and `Q'` are right adjoints of the inclusions
of $D_{\mathrm{qc}}$ in $D(\mathcal{O})$ (Lemma 2.11), with which $\mathbf{R}\mathcal{H}\mathit{om}$
is computed.  The morphisms `f : X ⟶ S` and `f' : X' ⟶ S'` of the source are `f : Y ⟶ X` and
`f' : Y' ⟶ X'` here.

Source statement: Consider a fibered square of Noetherian algebraic spaces [...] where $f$ is proper
and flat.  If $g$ is quasi-affine and $E\in D^b_{\operatorname{coh}}(X)$ is $f$-perfect, then the
canonical morphism $\theta_E \colon \mathbf{L}(g^\prime)^\ast \operatorname{\mathbf{R}\mathcal{H}\!
\mathit{om}} (E,f^!\mathcal{O}_S) \to \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}
(\mathbf{L}(g^\prime)^\ast E, \mathbf{L}(g^\prime)^\ast f^!\mathcal{O}_S) \xrightarrow{
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (1,\beta_{f,g}(\mathcal{O}_S))}
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\mathbf{L}(g^\prime)^\ast E,
(f^\prime)^!\mathcal{O}_{S^\prime})$ is an isomorphism, where $\beta_{f,g}(\mathcal{O}_S)$ is the
morphism of Lemma 9.1. -/
theorem lem_base_change_relative_dualizing_complex {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hX' : IsNoetherianSpace X')
    (hY' : IsNoetherianSpace Y') (hf : IsProperHom f) (hfl : IsFlatHom f)
    (hg : DCAG.AlgebraicSpace.IsQuasiAffineHom g)
    (hT : TorIndependent Y.2 X'.2 X.2 f.hom g.hom)
    (hfq : IsQcqsHom f) (hfq' : IsQcqsHom f')
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adj : (Dqc Y).ι ⊣ Q)
    {Q' : D B S hS Y' ⥤ (Dqc Y').FullSubcategory} (adj' : (Dqc Y').ι ⊣ Q')
    (E : (Dqc Y).FullSubcategory)
    (hE : DbCoh Y E.obj) (hE' : DCAG.RelativelyPerfect.IsRelativelyPerfect f E.obj) :
    IsIso (qcHomPullbackMap g' adj adj' E ((upperTimes f hfq).obj (structureQcObj X)) ≫
      (qcHom adj' ((pullQc g').obj E)).map
        ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hY.1 hY.2.1 hX.2.1
          hX'.1 hX'.2.1
            hT).app (structureQcObj X) ≫
          (upperTimes f' hfq').map (X := (pullQc g).obj (structureQcObj X)) (Y := structureQcObj X')
            (ObjectProperty.homMk (Elliptic.pullStructureIso g).hom))) := by
  sorry

section Adjoints

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), (1): let `f₁`, `f₂` be proper flat
morphisms to a Noetherian algebraic space `S'`, with projections $p_i \colon Y_1 \times_{S'} Y_2 \to
Y_i$, and let $K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ be pseudo-coherent and relatively perfect
over `Y₂`.  Then $\Phi_K \colon D_{\mathrm{qc}}(Y_1) \to D_{\mathrm{qc}}(Y_2)$ is left adjoint to
$\Phi_{K^r}$, where $K^r = \mathbf{R}\mathcal{H}\mathit{om}(K, (p_2)^!\mathcal{O}_{Y_2})$, and $K^r$
is bounded pseudo-coherent.

The projections are proper, so that $(p_2)^!$ is the right adjoint $(p_2)^\times$ of
$\mathbf{R}(p_2)_*$ (Lemma 2.22).  `Q` is a right adjoint of the inclusion of $D_{\mathrm{qc}}$ in
$D(\mathcal{O})$ (Lemma 2.11), with which $\mathbf{R}\mathcal{H}\mathit{om}$ is computed.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces,
$i=1,2$.  Let $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ be pseudocoherent and relatively
perfect over $Y_2$.  Then: (1) The integral transform $\Phi_K\colon D_{\operatorname{qc}}(Y_1)\to
D_{\operatorname{qc}}(Y_2)$ has a right adjoint, which is also an integral transform
$\Phi_{K^r}\colon D_{\operatorname{qc}}(Y_2)\to D_{\operatorname{qc}}(Y_1)$ where $K^r :=
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(K, (p_2)^! \mathcal{O}_{Y_2})$ is bounded
pseudocoherent. -/
theorem prop_right_adjoint_pullback1 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : DCAG.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj) (hp₁ : IsQcqsHom (pullback.fst f₁ f₂))
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q) :
    Nonempty (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₂.qc hp₂.qs K ⊣
      BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁.qc hp₁.qs
        (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K)) ∧
      DbCoh _ (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K).obj := by
  sorry

/-- **Proposition 9.3** (`prop:right_adjoint_pullback`), (2): in the cube of Setup 2.20 let `t : T ⟶
S'` be quasi-affine, `S'` and `T` Noetherian, and `f₁`, `f₂` proper and flat, and write $(-)_T$ for
the derived pullback to $(Y_1 \times_{S'} T) \times_T (Y_2 \times_{S'} T)$.  Let `K` be as in (1).
Then $(K^r)_T \cong (K_T)^r$, this complex is bounded pseudo-coherent, and $\Phi_{K_T}$ is left
adjoint to $\Phi_{(K_T)^r}$ on $D_{\mathrm{qc}}$.

`Q` and `QT` are right adjoints of the inclusions of $D_{\mathrm{qc}}$ in $D(\mathcal{O})$, as in
(1).

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces,
$i=1,2$. Let $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ be pseudocoherent and relatively
perfect over $Y_2$. [...] The formation of the right-adjoint kernel commutes with quasi-affine base
change. Precisely: Consider Setup 2.20 with $t$ quasi-affine. Then $(K^r)_T\cong (K_T)^r$, and this
is a bounded pseudocoherent complex; let us denote it by $K_T^r$. Therefore, we have
$\Phi_{K_T}\dashv \Phi_{K_T^r}$ on $D_{\operatorname{qc}}$. -/
theorem prop_right_adjoint_pullback2 {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hT : IsNoetherianSpace T) (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t)
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : DCAG.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj) (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q)
    (hq₁ : IsQcqsHom (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)))
    (hq₂ : IsQcqsHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)))
    {QT : D B S hS (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
      (Dqc (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
    (adjT : (Dqc (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT) :
    Nonempty ((pullQc (cubeMap f₁ f₂ t)).obj
        (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K) ≅
      BaseChange.rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₂ adjT
        ((pullQc (cubeMap f₁ f₂ t)).obj K)) ∧
      DbCoh _ (BaseChange.rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₂
        adjT ((pullQc (cubeMap f₁ f₂ t)).obj K)).obj ∧
      Nonempty (BaseChange.transform (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂.qc hq₂.qs
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⊣
        BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁.qc hq₁.qs
          (BaseChange.rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₂ adjT
            ((pullQc (cubeMap f₁ f₂ t)).obj K))) := by
  sorry

/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`): let
`f₁`, `f₂` be proper flat morphisms to a Noetherian algebraic space `S'`, with projections $p_i
\colon Y_1 \times_{S'} Y_2 \to Y_i$, and let $K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ be
pseudo-coherent and relatively perfect over `Y₁` and `Y₂`.  Then $\Phi_{K^r}$, for $K^r =
\mathbf{R}\mathcal{H}\mathit{om}(K, (p_2)^!\mathcal{O}_{Y_2})$ as in Proposition 9.3 (1), restricts
to a functor $D^b_{\mathrm{coh}}(Y_2) \to D^b_{\mathrm{coh}}(Y_1)$, and it is right adjoint to the
restriction of $\Phi_K$ to $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces
with $i=1,2$.  Suppose $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is pseudocoherent and
relatively perfect over each $Y_i$.  The integral transform $\Phi_{K^r}\colon
D_{\operatorname{qc}}(Y_2)\to D_{\operatorname{qc}}(Y_1)$ from Proposition 9.3 (1) restricts to
$D^b_{\operatorname{coh}}$.  Therefore, $\Phi_K\dashv\Phi_{K^r}$ on $D^b_{\operatorname{coh}}$. -/
theorem cor_relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : DCAG.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₁ : IsRelPerfOverFst f₁ f₂ K.obj) (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q) :
    letI G := spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K).obj
    ∃ (h₁ : ∀ A : (DbCoh Y₁).FullSubcategory, DbCoh Y₂ ((transformOver f₁ f₂ K.obj).obj A.obj))
      (h₂ : ∀ A : (DbCoh Y₂).FullSubcategory, DbCoh Y₁ (G.obj A.obj)),
      Nonempty ((DbCoh Y₂).lift ((DbCoh Y₁).ι ⋙ transformOver f₁ f₂ K.obj) h₁ ⊣
        (DbCoh Y₁).lift ((DbCoh Y₂).ι ⋙ G) h₂) := by
  sorry

/-- **Lemma 9.5** (`lem:left_adjoint`): let `f₁`, `f₂` be proper flat morphisms to a Noetherian
algebraic space `S'`, with projections $p_i \colon Y_1 \times_{S'} Y_2 \to Y_i$, and let $K \in
D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ be pseudo-coherent and relatively perfect over `Y₁`.  Then
$\Phi_K \colon D_{\mathrm{qc}}(Y_1) \to D_{\mathrm{qc}}(Y_2)$ is right adjoint to $\Phi_{K^\ell}$,
where $K^\ell = \mathbf{R}\mathcal{H}\mathit{om}(K, (p_1)^!\mathcal{O}_{Y_1})$, and $K^\ell$ is
bounded pseudo-coherent.

The projections are proper, so that $(p_1)^!$ is the right adjoint $(p_1)^\times$ of
$\mathbf{R}(p_1)_*$ (Lemma 2.22).  `Q` is a right adjoint of the inclusion of $D_{\mathrm{qc}}$ in
$D(\mathcal{O})$ (Lemma 2.11), with which $\mathbf{R}\mathcal{H}\mathit{om}$ is computed.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces,
$i=1,2$.  Suppose $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is pseudocoherent and relatively
perfect over $Y_1$.  The integral transform $\Phi_K\colon D_{\operatorname{qc}}(Y_1)\to
D_{\operatorname{qc}}(Y_2)$ has a left adjoint, which is also an integral transform
$\Phi_{K^\ell}\colon D_{\operatorname{qc}}(Y_2)\to D_{\operatorname{qc}}(Y_1)$, where $K^\ell :=
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (K, (p_1)^! \mathcal{O}_{Y_1})$ is bounded
pseudocoherent. -/
theorem lem_left_adjoint (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : DCAG.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₁ : IsRelPerfOverFst f₁ f₂ K.obj) (hp₁ : IsQcqsHom (pullback.fst f₁ f₂))
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q) :
    Nonempty (BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        hp₁.qc hp₁.qs (BaseChange.leftAdjointKernel f₁ f₂ hp₁ adj K) ⊣
      BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂.qc hp₂.qs K) ∧
      DbCoh _ (BaseChange.leftAdjointKernel f₁ f₂ hp₁ adj K).obj := by
  sorry

/-- **Proposition 9.6** (`prop:left_adjoint_pullback`): in the cube of Setup 2.20 let `t : T ⟶ S'`
be quasi-affine, `S'` and `T` Noetherian, and `f₁`, `f₂` proper and flat, and write $(-)_T$ for the
derived pullback to $(Y_1 \times_{S'} T) \times_T (Y_2 \times_{S'} T)$.  Let $K \in
D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ be pseudo-coherent and relatively perfect over `Y₁`, and
$K^\ell$ the kernel of Lemma 9.5.  Then $(K^\ell)_T \cong (K_T)^\ell$, this complex is bounded
pseudo-coherent, and $\Phi_{(K_T)^\ell}$ is left adjoint to $\Phi_{K_T}$ on $D_{\mathrm{qc}}$.

`Q` and `QT` are right adjoints of the inclusions of $D_{\mathrm{qc}}$ in $D(\mathcal{O})$, as in
Lemma 9.5.

Source statement: The formation of the left-adjoint kernel commutes with quasi-affine base change.
Precisely: Consider Setup 2.20 with $t$ quasi-affine.  Let $K\in D_{\operatorname{qc}}(Y_1\times_{S}
Y_2)$ be pseudocoherent and relatively perfect over $Y_1$.  Then $(K^\ell)_T\cong (K_T)^\ell$, and
this is a bounded pseudocoherent complex; let us denote it by $K_T^\ell$.  Therefore, we have
$\Phi_{K_T^\ell}\dashv \Phi_{K_T}$ on $D_{\operatorname{qc}}$. -/
theorem prop_left_adjoint_pullback {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hT : IsNoetherianSpace T) (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t)
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : DCAG.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₁ : IsRelPerfOverFst f₁ f₂ K.obj) (hp₁ : IsQcqsHom (pullback.fst f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q)
    (hq₁ : IsQcqsHom (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)))
    (hq₂ : IsQcqsHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)))
    {QT : D B S hS (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
      (Dqc (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
    (adjT : (Dqc (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT) :
    Nonempty ((pullQc (cubeMap f₁ f₂ t)).obj
        (BaseChange.leftAdjointKernel f₁ f₂ hp₁ adj K) ≅
      BaseChange.leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₁ adjT
        ((pullQc (cubeMap f₁ f₂ t)).obj K)) ∧
      DbCoh _ (BaseChange.leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₁
        adjT ((pullQc (cubeMap f₁ f₂ t)).obj K)).obj ∧
      Nonempty (BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁.qc hq₁.qs
          (BaseChange.leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₁ adjT
            ((pullQc (cubeMap f₁ f₂ t)).obj K)) ⊣
        BaseChange.transform (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂.qc hq₂.qs
          ((pullQc (cubeMap f₁ f₂ t)).obj K)) := by
  sorry

end Adjoints

/-! ### Section 10 -/

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`): in the cube of Lemma 6.11 let $p_1$
be flat and $p_2$, $q_2$, $t_1$, $t_2$ and $t'$ quasi-compact and quasi-separated, and let $K \in
D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$.  Then there is a natural isomorphism $\beta^K \colon \Phi_K
\circ \mathbf{R}(t_1)_* \to \mathbf{R}(t_2)_* \circ \Phi_{\mathbf{L}(t')^*K}$ on $D_{\mathrm{qc}}$,
whose component at `E` is the composite `transformPushMap` of flat base change, the projection
formula and pseudofunctoriality.

Source statement: Let $t\colon T \to S$, $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be
morphisms of algebraic spaces.  Consider the commutative diagram obtained by base change along $t$.
Suppose $p_1$ is flat, and $p_2$, $q_2$, $t_1$, $t_2$ and $t^\prime$ are quasi-compact and
quasi-separated.  [...]  Let $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$.  Then on
$D_{\operatorname{qc}}$ there is a natural isomorphism $\beta^K\colon \Phi_K \circ
\mathbf{R}(t_1)_\ast \to \mathbf{R}(t_2)_\ast \circ \Phi_{\mathbf{L}(t^\prime)^\ast K}$. -/
theorem lem_fm_cube_pullback_natural_isomorphism (hfl : IsFlatHom (pullback.fst f₁ f₂))
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (ht₁ : IsQuasiCompact B S hS (pullback.fst f₁ t).hom)
    (ht₁' : IsQuasiSeparated B S hS (pullback.fst f₁ t).hom)
    (ht₂ : IsQuasiCompact B S hS (pullback.fst f₂ t).hom)
    (ht₂' : IsQuasiSeparated B S hS (pullback.fst f₂ t).hom)
    (hc : IsQuasiCompact B S hS (cubeMap f₁ f₂ t).hom)
    (hc' : IsQuasiSeparated B S hS (cubeMap f₁ f₂ t).hom)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory) :
    ∃ β : pushQc (pullback.fst f₁ t) ht₁ ht₁' ⋙
        BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ≅
      BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⋙
        pushQc (pullback.fst f₂ t) ht₂ ht₂',
      ∀ E, (β.hom.app E).hom =
        BaseChange.transformPushMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj := by
  sorry

/-- **Lemma 10.2** (`lem:integral_transform_is_morphism_of_adjoints`): in the cube of Setup 2.20
(`S'` and `T` Noetherian, `f₁`, `f₂` proper and flat) let $K \in D_{\mathrm{qc}}(Y_1 \times_{S'}
Y_2)$, and let $\alpha^K$ and $\beta^K$ be the isomorphisms of Lemmas 6.11 and 10.1, that is,
natural isomorphisms with the components given there.  Then $\beta^K$ is the right mate of
$\alpha^K$, and $\alpha^K$ the left mate of $\beta^K$, with respect to $\mathbf{L}t_1^* \dashv
\mathbf{R}(t_1)_*$ and $\mathbf{L}t_2^* \dashv \mathbf{R}(t_2)_*$.

Here the adjunctions $\mathbf{L}t_i^* \dashv \mathbf{R}(t_i)_*$ of $D_{\mathrm{qc}}$ are those with
the counits of the adjunctions of $D(\mathcal{O})$ (`hadj₁`, `hadj₂`).  The morphisms are
quasi-compact and quasi-separated because the spaces are Noetherian.

Source statement: Consider Setup 2.20.  Let $K\in D_{\operatorname{qc}}(Y_1\times_SY_2)$.  The
isomorphisms $\alpha^K$ and $\beta^K$ of Lemmas 10.1 and 6.11 are respectively left and right mates
under the diagram: [the square of $\Phi_K$ and $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ with the
adjunctions $\mathbf{L}t_i^\ast \dashv \mathbf{R}(t_i)_\ast$]. -/
theorem lem_integral_transform_is_morphism_of_adjoints
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (ht₁ : IsQuasiCompact B S hS (pullback.fst f₁ t).hom)
    (ht₁' : IsQuasiSeparated B S hS (pullback.fst f₁ t).hom)
    (ht₂ : IsQuasiCompact B S hS (pullback.fst f₂ t).hom)
    (ht₂' : IsQuasiSeparated B S hS (pullback.fst f₂ t).hom)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (α : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⋙
        pullQc (pullback.fst f₂ t) ≅
      pullQc (pullback.fst f₁ t) ⋙ BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K))
    (hα : ∀ E, (α.hom.app E).hom =
        BaseChange.transformPullMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj)
    (β : pushQc (pullback.fst f₁ t) ht₁ ht₁' ⋙
        BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ≅
      BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⋙
        pushQc (pullback.fst f₂ t) ht₂ ht₂')
    (hβ : ∀ E, (β.hom.app E).hom =
        BaseChange.transformPushMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj)
    (adj₁ : pullQc (pullback.fst f₁ t) ⊣ pushQc (pullback.fst f₁ t) ht₁ ht₁')
    (hadj₁ : ∀ E, (adj₁.counit.app E).hom = (pullPushAdj (pullback.fst f₁ t)).counit.app E.obj)
    (adj₂ : pullQc (pullback.fst f₂ t) ⊣ pushQc (pullback.fst f₂ t) ht₂ ht₂')
    (hadj₂ : ∀ E, (adj₂.counit.app E).hom = (pullPushAdj (pullback.fst f₂ t)).counit.app E.obj) :
    mateEquiv adj₁ adj₂ α.hom = β.hom ∧ (mateEquiv adj₁ adj₂).symm β.hom = α.hom := by
  sorry

/-- **Remark 10.4**: in the cube of Setup 2.20 (`S'` and `T` Noetherian, `f₁`, `f₂` proper and flat)
let `K`, $\alpha^K$ and $\beta^K$ be as in Lemma 10.2, and let $\zeta^i$ be the unit of
$\mathbf{L}t_i^* \dashv \mathbf{R}(t_i)_*$.  Then $\mathbf{R}(t_2)_*(\alpha^K_E) \circ
\zeta^2_{\Phi_K(E)} = \beta^K_{\mathbf{L}t_1^*E} \circ \Phi_K(\zeta^1_E)$ for every `E` in
$D_{\mathrm{qc}}(Y_1)$.

As in Lemma 10.2, the adjunctions $\mathbf{L}t_i^* \dashv \mathbf{R}(t_i)_*$ of $D_{\mathrm{qc}}$
are those with the counits of the adjunctions of $D(\mathcal{O})$ (`hadj₁`, `hadj₂`).

Source statement: Assume the hypothesis of Lemma 10.2.  Denote by $\zeta^i$ the unit of $t_i^\ast
\dashv (t_i)_\ast$ if $i\in\{1,2\}$.  From Lemmas 7.4 and 10.2, we have that the following diagram
is commutative: [the square with sides $\zeta^2_{\Phi_K}\colon \Phi_K \to (t_2)_\ast t_2^\ast
\Phi_K$, $\Phi_K(\zeta^1)$, $(t_2)_\ast (\alpha^K)$ and $\beta^K_{t_1^\ast}$]. -/
theorem remark_10_4 (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (ht₁ : IsQuasiCompact B S hS (pullback.fst f₁ t).hom)
    (ht₁' : IsQuasiSeparated B S hS (pullback.fst f₁ t).hom)
    (ht₂ : IsQuasiCompact B S hS (pullback.fst f₂ t).hom)
    (ht₂' : IsQuasiSeparated B S hS (pullback.fst f₂ t).hom)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (α : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⋙
        pullQc (pullback.fst f₂ t) ≅
      pullQc (pullback.fst f₁ t) ⋙ BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K))
    (hα : ∀ E, (α.hom.app E).hom =
        BaseChange.transformPullMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj)
    (β : pushQc (pullback.fst f₁ t) ht₁ ht₁' ⋙
        BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ≅
      BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⋙
        pushQc (pullback.fst f₂ t) ht₂ ht₂')
    (hβ : ∀ E, (β.hom.app E).hom =
        BaseChange.transformPushMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj)
    (adj₁ : pullQc (pullback.fst f₁ t) ⊣ pushQc (pullback.fst f₁ t) ht₁ ht₁')
    (hadj₁ : ∀ E, (adj₁.counit.app E).hom = (pullPushAdj (pullback.fst f₁ t)).counit.app E.obj)
    (adj₂ : pullQc (pullback.fst f₂ t) ⊣ pushQc (pullback.fst f₂ t) ht₂ ht₂')
    (hadj₂ : ∀ E, (adj₂.counit.app E).hom = (pullPushAdj (pullback.fst f₂ t)).counit.app E.obj)
    (E : (Dqc Y₁).FullSubcategory) :
    adj₂.unit.app ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂ hp₂' K).obj E) ≫
        (pushQc (pullback.fst f₂ t) ht₂ ht₂').map (α.hom.app E) =
      (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K).map
          (adj₁.unit.app E) ≫
        β.hom.app ((pullQc (pullback.fst f₁ t)).obj E) := by
  sorry

/-- **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`): in the
cube of Setup 2.20 (`S'` and `T` Noetherian, `f₁`, `f₂` proper and flat) let `t` be quasi-affine,
and let $K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$ be relatively perfect over `Y₂`.  Let $K^r$
be the kernel of the right adjoint (Proposition 9.3), $\Phi_K \dashv \Phi_{K^r}$ and
$\Phi_{\mathbf{L}(t')^*K} \dashv \Phi_{\mathbf{L}(t')^*K^r}$ adjunctions on $D_{\mathrm{qc}}$, and
$\alpha^{K^r} \colon \mathbf{L}t_1^*\Phi_{K^r} \to \Phi_{\mathbf{L}(t')^*K^r}\mathbf{L}t_2^*$ the
isomorphism of Lemma 6.11 for $K^r$, with `Y₁` and `Y₂` exchanged.  Then its left mate $\lambda^K
\colon \Phi_{\mathbf{L}(t')^*K}\mathbf{L}t_1^* \to \mathbf{L}t_2^*\Phi_K$ is an isomorphism.

Source statement: Consider Setup 2.20 where $t$ is quasi-affine.  Let $K\in
D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$ be relatively perfect over $Y_2$.  Consider the following
diagram, which makes sense by Proposition 9.3: [the square of $\mathbf{L}t_1^\ast$,
$\mathbf{L}t_2^\ast$ with the adjunctions $\Phi_K \dashv \Phi_{K^r}$ and
$\Phi_{\mathbf{L}(t^\prime)^\ast K} \dashv \Phi_{\mathbf{L}(t^\prime)^\ast K^r}$].  Then, under this
diagram, the isomorphism coming from Lemma 6.11 $\alpha^{K^r}\colon \mathbf{L}t_1^\ast\Phi_{K^r} \to
\Phi_{\mathbf{L}(t^\prime)^\ast K^r} \mathbf{L}t_2^\ast$ has a left mate $\lambda^K\colon
\Phi_{\mathbf{L}(t^\prime)^\ast K} \mathbf{L}t_1^\ast \to \mathbf{L}t_2^\ast\Phi_K$ that is an
isomorphism. -/
theorem prop_pullbacks_is_a_morphism_of_adjoint_integral_transforms
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : DbCoh _ K.obj) (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q)
    (hp₁ : IsQuasiCompact B S hS (pullback.fst f₁ f₂).hom)
    (hp₁' : IsQuasiSeparated B S hS (pullback.fst f₁ f₂).hom)
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₁ : IsQuasiCompact B S hS (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₁' : IsQuasiSeparated B S hS (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (α : BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K) ⋙
        pullQc (pullback.fst f₁ t) ≅
      pullQc (pullback.fst f₂ t) ⋙
        BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj (BaseChange.rightAdjointKernel f₁ f₂ hp adj K)))
    (hα : ∀ A, (α.hom.app A).hom =
      BaseChange.transformPullMap (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K).obj A.obj)
    (adjK : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⊣
      BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))
    (adjT : BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⊣
      BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))) :
    IsIso ((mateEquiv adjK adjT).symm α.hom) := by
  sorry

/-- **Remark 10.7** (`rem:ff_descent`): in the cube of Setup 2.20 (`S'` and `T` Noetherian, `f₁`,
`f₂` proper and flat) let `t` be quasi-affine, and let $K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'}
Y_2)$ be relatively perfect over `Y₂`.  Let $K^r$ be the kernel of the right adjoint (Proposition
9.3), $\Phi_K \dashv \Phi_{K^r}$ and $\Phi_{\mathbf{L}(t')^*K} \dashv \Phi_{\mathbf{L}(t')^*K^r}$
adjunctions on $D_{\mathrm{qc}}$, and $\alpha^{K^r} \colon \mathbf{L}t_1^*\Phi_{K^r} \to
\Phi_{\mathbf{L}(t')^*K^r}\mathbf{L}t_2^*$ the isomorphism of Lemma 6.11 for $K^r$, with `Y₁` and
`Y₂` exchanged, with left mate $\lambda^K$.  Let `η`, `ε` and `η'`, `ε'` be the units and counits of
the two adjunctions.  Then $\Phi_{\mathbf{L}(t')^*K^r}(\lambda^K_E) \circ \eta'_{\mathbf{L}t_1^*E} =
\alpha^{K^r}_{\Phi_K(E)} \circ \mathbf{L}t_1^*(\eta_E)$ for `E` in $D_{\mathrm{qc}}(Y_1)$, and
$\mathbf{L}t_2^*(\varepsilon_A) \circ \lambda^K_{\Phi_{K^r}(A)} = \varepsilon'_{\mathbf{L}t_2^*A}
\circ \Phi_{\mathbf{L}(t')^*K}(\alpha^{K^r}_A)$ for `A` in $D_{\mathrm{qc}}(Y_2)$.

Source statement: Consider the situation as in Proposition 10.5.  Denote $\epsilon$ and
$\epsilon^\prime$ respectively for the counits of the adjunctions $\Phi_K\dashv\Phi_{K^r}$ and
$\Phi_{\mathbf{L}(t^\prime)^\ast K}\dashv\Phi_{\mathbf{L}(t^\prime)^\ast K^r}$.  By Lemma 7.4, it
follows that $\Phi_{\mathbf{L}(t^\prime)^\ast K^r} (\lambda^K) \circ \eta^\prime \mathbf{L}t^\ast_1
= \alpha^{K^r} \Phi_K \circ \mathbf{L}t^\ast_1 (\eta)$ and $\mathbf{L}t^\ast_2 (\epsilon) \circ
\lambda^K\Phi_{K^r} = \epsilon^\prime \mathbf{L}t_2^\ast \circ \Phi_{\mathbf{L}(t^\prime)^\ast K}
(\alpha^{K^r})$. -/
theorem rem_ff_descent (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : DbCoh _ K.obj) (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q)
    (hp₁ : IsQuasiCompact B S hS (pullback.fst f₁ f₂).hom)
    (hp₁' : IsQuasiSeparated B S hS (pullback.fst f₁ f₂).hom)
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₁ : IsQuasiCompact B S hS (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₁' : IsQuasiSeparated B S hS (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (α : BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K) ⋙
        pullQc (pullback.fst f₁ t) ≅
      pullQc (pullback.fst f₂ t) ⋙
        BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj (BaseChange.rightAdjointKernel f₁ f₂ hp adj K)))
    (hα : ∀ A, (α.hom.app A).hom =
      BaseChange.transformPullMap (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K).obj A.obj)
    (adjK : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⊣
      BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))
    (adjT : BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⊣
      BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))) :
    (∀ E : (Dqc Y₁).FullSubcategory,
      adjT.unit.app ((pullQc (pullback.fst f₁ t)).obj E) ≫
          (BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj
            (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))).map
            (((mateEquiv adjK adjT).symm α.hom).app E) =
        (pullQc (pullback.fst f₁ t)).map (adjK.unit.app E) ≫
          α.hom.app ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
            hp₂ hp₂' K).obj E)) ∧
      ∀ A : (Dqc Y₂).FullSubcategory,
        ((mateEquiv adjK adjT).symm α.hom).app
            ((BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K)).obj A) ≫
            (pullQc (pullback.fst f₂ t)).map (adjK.counit.app A) =
          (BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K)).map
              (α.hom.app A) ≫
            adjT.counit.app ((pullQc (pullback.fst f₂ t)).obj A) := by
  sorry

end Cube

/-- **Remark 10.8** (`rem:closed_point_finite_type`): every closed point of a Noetherian algebraic
space has a representative of finite type.

Source statement: On a Noetherian algebraic space, any closed point can be represented by a morphism
of finite type. -/
theorem rem_closed_point_finite_type {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (p : Pts X) (hp : IsClosedPt p) :
    ∃ t : Representative X, t.Represents p ∧ IsFiniteTypeHom t.hom := by
  sorry

section Descent

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 10.9** (`lem:equivalences_induced`): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'`, and let $K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$ be
relatively perfect over `Y₁` and `Y₂`.  The following are equivalent: `Φ_K` is fully faithful on
$D_{\mathrm{qc}}$; it restricts to a fully faithful functor on $D^b_{\mathrm{coh}}$; it restricts to
a fully faithful functor on `Perf`.  The same holds with "an equivalence" in place of "fully
faithful".

Source statement: Let $f_1\colon Y_1\to S$ and $f_2\colon Y_2\to S$ be proper flat morphisms of
Noetherian algebraic spaces.  Suppose $K\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$ is relatively
perfect over each $Y_i$.  Then the following are equivalent: (1) $\Phi_K$ is fully faithful (resp.\
an equivalence) on $D_{\operatorname{qc}}$ (2) $\Phi_K$ restricts to a fully faithful functor
(resp.\ an equivalence) on $D^b_{\operatorname{coh}}$ (3) $\Phi_K$ restricts to a fully faithful
functor (resp.\ an equivalence) on $\operatorname{Perf}$. -/
theorem lem_equivalences_induced (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
    (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] ∧
    List.TFAE
      [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] := by
  sorry

/-- **Lemma 10.9** (`lem:equivalences_induced`), the last sentence, in the form given at the end of
its proof: with `f₁`, `f₂` and `K` as in Lemma 10.9, let $\Phi_K \dashv R$ be an adjunction on
$D_{\mathrm{qc}}$ with unit `η` and counit `ε` (`R` is $\Phi_{K^r}$, Proposition 9.3), and let `G₁`,
`G₂` be compact generators of $D_{\mathrm{qc}}(Y_1)$ and $D_{\mathrm{qc}}(Y_2)$.  Then `Φ_K` is
fully faithful if and only if $\eta_{G_1}$ is an isomorphism, and an equivalence if and only if
$\eta_{G_1}$ and $\varepsilon_{G_2}$ are isomorphisms.

Source statement: In particular, these conditions for full faithfulness or equivalences can be
tested on a single compact generator (see proof for a precise statement).  [...]  Set $\eta\colon 1
\to \Phi_{K^r}\circ\Phi_K$ and $\epsilon\colon \Phi_K\circ \Phi_{K^r} \to 1$ respectively for the
unit and counit.  For $i=1,2$, choose a compact generator $G_i$ of $D_{\operatorname{qc}}(Y_i)$.  We
claim that $\Phi_K$ is fully faithful (resp.\ an equivalence) if, and only if, $\eta_{G_1}$ is an
isomorphism (resp.\ both $\eta_{G_1}$ and $\epsilon_{G_2}$ are isomorphisms). -/
theorem lem_equivalences_induced_generator (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory) (hK : DbCoh _ K.obj)
    (h₁ : IsRelPerfOverFst f₁ f₂ K.obj) (h₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (adj : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
      hp₂.qc hp₂.qs K ⊣ R)
    (G₁ : (Dqc Y₁).FullSubcategory) (hG₁ : IsCompactGeneratorQc G₁)
    (G₂ : (Dqc Y₂).FullSubcategory) (hG₂ : IsCompactGeneratorQc G₂) :
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).Full ∧
        (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).Faithful ↔
      IsIso (adj.unit.app G₁)) ∧
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).IsEquivalence ↔
      IsIso (adj.unit.app G₁) ∧ IsIso (adj.counit.app G₂)) := by
  sorry

/-- **Remark 10.10**: the equivalence case of Lemma 10.9 holds without relative perfectness.  Let
`f₁`, `f₂` be proper flat morphisms to a Noetherian algebraic space `S'`, and $K \in
D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  Then `Φ_K` is an equivalence on $D_{\mathrm{qc}}$ if and
only if it restricts to an equivalence on $D^b_{\mathrm{coh}}$, if and only if it restricts to an
equivalence on `Perf`.

Source statement: The equivalence case of Lemma 10.9 follows from Remark 2.6, even without relative
perfection assumptions on $K$. -/
theorem remark_10_10 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    List.TFAE
      [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] := by
  sorry

/-- **Proposition 10.11** (`prop:descent`), case (1): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'`, and $K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ pseudo-coherent
and relatively perfect over `Y₁` and `Y₂`.  Let `t : T ⟶ S'` be quasi-affine and faithfully flat
with `T` Noetherian.  If $\Phi_{\mathbf{L}(t')^*K}$ is fully faithful, or an equivalence, on
$D^b_{\mathrm{coh}}$, then so is `Φ_K`.

Source statement: Consider Setup 2.20.  Let $K\in D_{\operatorname{qc}}(Y_1 \times_{S}  Y_2 )$ be
pseudocoherent and relatively perfect over each $Y_i$.  If $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is
fully faithful (resp.\ an equivalence) on $D^b_{\operatorname{coh}}$ where $t$ is one of the
following: (1) $t$ is quasi-affine and faithfully flat (2) for every finite type representative
$t\colon \operatorname{Spec}(k)\to S$ of a closed point $p\in S$ then so is $\Phi_{K}$. -/
theorem prop_descent1 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hT : IsNoetherianSpace T)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t) (htfl : IsFlatHom t)
    (hts : IsSurjective B S hS t.hom) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) := by
  sorry

/-- **Proposition 10.11** (`prop:descent`), case (2): with `f₁`, `f₂` and `K` as in
`GL26.prop_descent1`, where the source statement is quoted, if $\Phi_{\mathbf{L}(t')^*K}$ is fully
faithful, or an equivalence, on $D^b_{\mathrm{coh}}$ for every representative `t : Spec k ⟶ S'` of
finite type of a closed point, then so is `Φ_K`. -/
theorem prop_descent2_closed (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    ((∀ t : Representative S', IsClosedPt t.point → IsFiniteTypeHom t.hom →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
          t.hom K)) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) ∧
    ((∀ t : Representative S', IsClosedPt t.point → IsFiniteTypeHom t.hom →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
          t.hom K)) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) := by
  sorry

/-- **Proposition 10.12** (`prop:ascending`): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'`, `t : T ⟶ S'` quasi-affine with `T` Noetherian, and $K \in
D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ pseudo-coherent and relatively perfect over `Y₁` and `Y₂`.  If
`Φ_K` is fully faithful, or an equivalence, on $D^b_{\mathrm{coh}}$, then so is
$\Phi_{\mathbf{L}(t')^*K}$.

Source statement: Consider Setup 2.20 where $t$ is quasi-affine.  Let $K\in
D_{\operatorname{qc}}(Y_1 \times_{S}  Y_2 )$ be pseudocoherent and relatively perfect over each
$Y_i$.  If $\Phi_K$ is fully faithful (resp.\ an equivalence) on $D^b_{\operatorname{coh}}$, then so
is $\Phi_{\mathbf{L}(t^\prime)^\ast K}$. -/
theorem prop_ascending (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hT : IsNoetherianSpace T)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t
          K)) ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t
          K)) := by
  sorry

/-- **Theorem 10.13** (`thm:descent_ascent`): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'`, and $K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ pseudo-coherent
and relatively perfect over `Y₁` and `Y₂`.  The following are equivalent: `Φ_K` is fully faithful on
$D^b_{\mathrm{coh}}$; $\Phi_{\mathbf{L}(t')^*K}$ is, for every quasi-affine `t : T ⟶ S'` with `T`
Noetherian; it is, for every `t : Spec k ⟶ S'` of finite type that represents a closed point; every
closed point of `|S'|` has a representative `t` for which it is.  The same holds with "an
equivalence" in place of "fully faithful".

Source statement: Consider Setup 2.20.  Let $K\in D_{\operatorname{qc}}(Y_1 \times_{S}  Y_2 )$ be
pseudocoherent and  relatively perfect over each $Y_i$.  Then the following are equivalent:
(1) $\Phi_{K}$ is fully faithful (resp.\ an equivalence) on $D^b_{\operatorname{coh}}$
(2) $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp.\ an equivalence) on
$D^b_{\operatorname{coh}}$ for any quasi-affine morphism $t$
(3) $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp.\ an equivalence) on
$D^b_{\operatorname{coh}}$ for every $t\colon \operatorname{Spec}(k)\to S$ of finite type that
represents any closed point $p\in |S|$ (4) for any closed point $p\in |S|$ there exists a
representative $t\colon \operatorname{Spec}(k)\to S$ of $p$ such that
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp.\ an equivalence) on
$D^b_{\operatorname{coh}}$. -/
theorem thm_descent_ascent (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          DCAG.AlgebraicSpace.IsQuasiAffineHom t → FullyFaithfulOn (DbCoh _) (DbCoh _)
            (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] ∧
    List.TFAE
      [IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          DCAG.AlgebraicSpace.IsQuasiAffineHom t → IsEquivalenceOn (DbCoh _) (DbCoh _)
            (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] := by
  sorry

end Descent

/-! ### Section 11: elliptic fibrations -/

/-- **Lemma 11.1** (`lem:ideal_sheaf_relatively_perfect`): let `f : Y ⟶ X` be a proper flat morphism
of algebraic spaces, and let `C` be a cone of the unit
$\mathcal{O}_{Y \times_X Y} \to \mathbf{R}(\Delta_f)_*\mathcal{O}_Y$, that is the third object of a
distinguished triangle on it.  Then `C` is relatively perfect for both projections
$Y \times_X Y \to Y$.

The printed statement is the case in which `Y` is quasi-compact and quasi-separated.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of algebraic spaces with $Y$
quasi-compact and quasi-separated.  Denote by $C_f$ the cone of the unit
$\mathcal{O}_{Y \times_{X} Y} \to \mathbf{R} (\Delta_f)_\ast \mathcal{O}_{Y}$ where
$\Delta_f\colon Y \to Y \times_{X} Y$ is the diagonal.  Set $p,q\colon Y \times_{X} Y \to Y$ the
canonical morphisms.  Then $C_f$ is relatively perfect for $p$ and $q$. -/
theorem lem_ideal_sheaf_relatively_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) (C : D B S hS (Limits.pullback f f))
    (v : (push (pullback.diagonal f)).obj (IntegralTransform.structureObj Y) ⟶ C)
    (w : C ⟶ (IntegralTransform.structureObj (Limits.pullback f f))⟦(1 : ℤ)⟧)
    (hC : Triangle.mk (structureUnit (pullback.diagonal f)) v w ∈
      distTriang (D B S hS (Limits.pullback f f))) :
    DCAG.RelativelyPerfect.IsRelativelyPerfect (pullback.fst f f) C ∧
      DCAG.RelativelyPerfect.IsRelativelyPerfect (pullback.snd f f) C := by
  sorry

/-- **Example 11.3** (`ex:elliptic_fibrations`), over a field: let `Y` be a proper geometrically
integral `1`-dimensional scheme of genus one over a field `k`, with trivial dualizing sheaf.  Then
the second projection $Y \times_k Y \to Y$ is an elliptic fibration.

`Spec k` is a scheme over the base scheme `S` of the site by any morphism `σ`.

Source statement: Let $k$ be a field.  Consider a proper geometrically integral $1$-dimensional
$k$-scheme $Y$ of genus one with trivial dualizing sheaf.  Then the canonical morphism $Y\times_k Y
\to Y$ is an elliptic fibration. -/
theorem ex_elliptic_fibrations {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (σ : Spec (.of k) ⟶ S) {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]
    (hf : IsGenusOneCurve f)
    (hω : AlgebraicGeometry.SheafOfModules.IsTrivial Y.presheaf Y.ringCatSheaf.2
      (DCAG.Duality.dualizingSheafOverField f)) :
    IsEllipticFibration (pullback.snd (Examples.overFieldHom hS hk σ f)
      (Examples.overFieldHom hS hk σ f)) := by
  sorry

/-- **Example 11.3** (`ex:elliptic_fibrations`), the fibres over a field: let `Y` be as in
`GL26.ex_elliptic_fibrations`, and `y : Spec L ⟶ Y` a morphism from the spectrum of a field.  The
base change `W ⟶ Spec L` of $Y \times_k Y \to Y$ along `y` is proper, with
$H^0(W, \mathcal{O}_W) = L$, Gorenstein, projective, geometrically integral of dimension one and
genus one, and has trivial dualizing sheaf.

Source statement: As $Y \times_k \operatorname{Spec}(L)$ is geometrically integral [...]
$H^0(Y \times_k \operatorname{Spec}(L), \mathcal{O}_{Y \times_k \operatorname{Spec}(L)}) = L$.
[...] From base change, we see that $Y \times_k \operatorname{Spec}(L)$ is proper and Gorenstein
over $L$.  [...]  Consequently, the base change of $Y\times_k Y$ over $\operatorname{Spec}(L)\to Y$
is projective, geometrically integral, of Krull dimension one, genus one, and with trivial dualizing
sheaf. -/
theorem ex_elliptic_fibrations_fibres {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (hf : IsGenusOneCurve f)
    (hω : AlgebraicGeometry.SheafOfModules.IsTrivial Y.presheaf Y.ringCatSheaf.2
      (DCAG.Duality.dualizingSheafOverField f)) {L : Type u} [Field L] {y : Spec (.of L) ⟶ Y}
    {W : Scheme.{u}} {q : W ⟶ Limits.pullback f f} {ρ : W ⟶ Spec (.of L)}
    (sq : IsPullback q ρ (pullback.snd f f) y) :
    ∃ _ : IsProper ρ, IsIso ((Scheme.ΓSpecIso (.of L)).inv ≫ ρ.appTop) ∧
      AlgebraicGeometry.IsGorenstein W ∧ IsProjectiveMorphism ρ ∧ IsGenusOneCurve ρ ∧
        AlgebraicGeometry.SheafOfModules.IsTrivial W.presheaf W.ringCatSheaf.2
          (DCAG.Duality.dualizingSheafOverField ρ) := by
  sorry

/-- **Example 11.3** (`ex:elliptic_fibrations`), self-products: if `f : Y ⟶ X` is an elliptic
fibration of algebraic spaces, so is the second projection $Y \times_X Y \to Y$.

Source statement: More generally, if $Y\to S$ is an elliptic fibration, then $Y\times_S Y\to Y$ is
an elliptic fibration. -/
theorem ex_elliptic_fibrations_self_product {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsEllipticFibration f) : IsEllipticFibration (pullback.snd f f) := by
  sorry

/-- **Example 11.3** (`ex:elliptic_fibrations`), products: if `g : X ⟶ S'` and `f : Y ⟶ S'` are
elliptic fibrations of algebraic spaces, so are both projections of $X \times_{S'} Y$.

Source statement: In fact, if $Y\to S$ and $X\to S$ are elliptic fibrations, then the natural
projections of $X\times_S Y$ to $X$ and $Y$ are elliptic fibrations. -/
theorem ex_elliptic_fibrations_product {S' X Y : AlgebraicSpaces B S hS} {g : X ⟶ S'} {f : Y ⟶ S'}
    (hg : IsEllipticFibration g) (hf : IsEllipticFibration f) :
    IsEllipticFibration (pullback.fst g f) ∧ IsEllipticFibration (pullback.snd g f) := by
  sorry

/-- **Proposition 11.4** (`prop:derived_pullback_ideal_sheaf`): let `f : Y ⟶ X` be a proper flat
morphism of algebraic spaces and `t : T ⟶ X` any morphism.  Then
$\mathbf{L}(t')^*\mathcal{I}_{\Delta_f} \cong \mathcal{I}_{\Delta_{f'}}$, where `f'` is the base
change of `f` to `T`.

Source statement: Let $X$ be an algebraic space.  Let $t\colon T\to X$ be a morphism of algebraic
spaces and $f\colon Y \to X$ a proper flat morphism of algebraic spaces.  Denote by
$\mathcal{I}_{\Delta_f}$ (resp.\ $\mathcal{I}_{\Delta_f^\prime}$) the ideal sheaf of the diagonal
morphism $\Delta_f\colon Y \to Y \times_X Y$ (resp.\
$\Delta_{f^\prime}\colon Y \times_X T \to Y \times_X Y\times_X T$).  Then
$\mathbf{L}(t^\prime)^\ast \mathcal{I}_{\Delta_f}\cong \mathcal{I}_{\Delta_f^\prime}$ where
$t^\prime\colon Y \times_X Y\times_X T \to Y \times_X Y$ is the canonical morphism. -/
theorem prop_derived_pullback_ideal_sheaf {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (DCAG.IntegralTransform.baseChangeKernel f f t (idealSheaf f) ≅ idealSheaf
      (pullback.snd f t)) := by
  sorry

/-! ### Section 12: openness of loci -/

section Loci

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`): let `f₁`, `f₂` be proper flat
morphisms to a Noetherian algebraic space `S'`, and let $K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$
be pseudo-coherent and relatively perfect over `Y₁` and `Y₂`.  For two representatives `x`, `y` of
the same point of `|S'|`, the transform of the base change of `K` along `x` is fully faithful on
$D_{\mathrm{qc}}$ if and only if that along `y` is, and likewise for "an equivalence".

Source statement: Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{\operatorname{qc}}(Y_1 \times_{S}  Y_2 )$ be pseudocoherent and relatively perfect over
each $Y_i$.  The condition that $\Phi_K$ is fully faithful (resp.\ an equivalence) at some $p\in
|S|$ is independent of the representative of $p$. -/
theorem lem_independence_for_rep_with_ff_or_eq (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    (x y : Representative S') (hxy : x.point = y.point) :
    (FullyFaithfulOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ x.hom K) ↔
        FullyFaithfulOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ y.hom
          K)) ∧
      (IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ x.hom K)
        ↔
        IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ y.hom
          K)) := by
  sorry

/-- **Theorem 12.3** (`thm:openness_for_equivalence_fullfaithful_dbcoh`): let `f₁`, `f₂` be proper
flat morphisms to a Noetherian algebraic space `S'`, and let
$K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ be pseudo-coherent and relatively perfect over `Y₁` and
`Y₂`.  Then `FM(K)` and `fm(K)` are open subsets of `|S'|`.

Source statement: Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{\operatorname{qc}}(Y_1 \times_{S}  Y_2 )$ be pseudocoherent and relatively perfect over
each $Y_i$.  Then the collection of $p\in |S|$, for which $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ along
some representative $t$ of $p$ is an equivalence (resp.\ fully faithful) on $D_{\operatorname{qc}}$,
is an open subset of $|S|$. -/
theorem thm_openness_for_equivalence_fullfaithful_dbcoh (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    IsOpen (FMLocus f₁ f₂ K) ∧ IsOpen (fmLocus f₁ f₂ K) := by
  sorry

/-- **Corollary 12.4** (`cor:deform`): let `f₁`, `f₂` be proper flat morphisms to a Noetherian
algebraic space `S'`, let `t : T ⟶ S'` be a morphism of algebraic spaces, and let
$K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ be pseudo-coherent and relatively perfect over `Y₁` and
`Y₂`.  Then $|t|^{-1}(\mathrm{fm}(K)) = \mathrm{fm}(\mathbf{L}(t')^*K)$ and
$|t|^{-1}(\mathrm{FM}(K)) = \mathrm{FM}(\mathbf{L}(t')^*K)$.

Source statement: Let $S$ be a Noetherian algebraic space,$f_1\colon Y_1 \to S$ and
$f_2\colon Y_2 \to S$ be proper flat morphisms of algebraic spaces.  Suppose $t\colon T \to S$ is a
morphism of algebraic spaces with induced morphism
$t^\prime\colon Y_1\times_S Y_2\times_S T \to Y_1\times_S Y_2$.  Choose
$K\in D_{\operatorname{qc}}(Y_1 \times_{S}  Y_2 )$ pseudocoherent and relatively perfect over each
$Y_i$.  Then $t^{-1}(\operatorname{fm}(K)) = \operatorname{fm}(\mathbf{L}(t^\prime)^\ast K)$ and
$t^{-1}(\operatorname{FM}(K)) = \operatorname{FM}(\mathbf{L}(t^\prime)^\ast K)$. -/
theorem cor_deform {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    ptsMap t ⁻¹' fmLocus f₁ f₂ K =
        fmLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K) ∧
      ptsMap t ⁻¹' FMLocus f₁ f₂ K =
        FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  sorry

/-- **Corollary 12.5** (1) (`cor:FM_partners_detects_surjectivity1`): let `f₁`, `f₂` be proper flat
morphisms to a Noetherian algebraic space `S'`, and `t : T ⟶ S'` a morphism from a Noetherian
algebraic space.  Let $K \in D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$ be pseudo-coherent and relatively
perfect over `Y₁` and `Y₂`.  If $\Phi_K$ is fully faithful on $D^b_{\mathrm{coh}}$, so is
$\Phi_{\mathbf{L}(t')^*K}$, and likewise for "an equivalence".  If `Y₁` and `Y₂` are Fourier–Mukai
`S'`-partners, then $Y_1 \times_{S'} T$ and $Y_2 \times_{S'} T$ are Fourier–Mukai `T`-partners.

Source statement: Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{\operatorname{qc}}(Y_1 \times_{S}  Y_2 )$ be pseudocoherent and relatively perfect over
each $Y_i$.  If $\Phi_K$ is fully faithful (resp.\ an equivalence) on
$D^b_{\operatorname{coh}}$, then so is $\Phi_{\mathbf{L}(t^\prime)^\ast K}$.  In particular, if
$Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners, then $Y_1\times_S T$ and $Y_2\times_S T$ are
Fourier--Mukai $T$-partners. -/
theorem cor_FM_partners_detects_surjectivity1 {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) :
    (∀ K : D B S hS (Limits.pullback f₁ f₂), Dqc _ K → DCAG.AlgebraicSpace.IsPseudoCoherent
      _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
        (FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
          FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t
            K)) ∧
        (IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
          IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t
            K))) ∧
      (Openness.AreFourierMukaiPartners f₁ f₂ →
        Openness.AreFourierMukaiPartners (pullback.snd f₁ t) (pullback.snd f₂ t)) := by
  sorry

/-- **Corollary 12.5** (2) (`cor:FM_partners_detects_surjectivity2`): in the situation of (1), let
`t` be surjective.  If $\Phi_{\mathbf{L}(t')^*K}$ is fully faithful on $D^b_{\mathrm{coh}}$, so is
$\Phi_K$, and likewise for "an equivalence".

Source statement: Consider \Cref{setup:fm_cube_pullback}. Let $K\in D_{\operatorname{qc}}(Y_1
\times_{S} Y_2 )$ be pseudocoherent and relatively perfect over each $Y_i$. [...] Suppose $t$ is
surjective. If $\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp.\ an equivalence) on
$D^b_{\operatorname{coh}}$, then so is $\Phi_K$. -/
theorem cor_FM_partners_detects_surjectivity2 {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsSurjective B S hS t.hom)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) ∧
      (IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K)
        →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) := by
  sorry

/-- **Lemma 12.7** (`lem:residue_cube_tor_independent`): let `f₁`, `f₂` be flat morphisms to an
algebraic space `S'`.  For every representative `x : Spec k ⟶ S'` of a point of `|S'|`, the six
faces of the cube obtained by base change along `x` are tor-independent squares.

The printed statement is about a point `p` of a Noetherian `S'` and proper `f₁`, `f₂`; its two
claims are the cases of the morphism from the residue field of `p`, which is a representative of
`p`, and of an arbitrary representative.

Source statement: If $f_1$ and $f_2$ are flat, then each face of the cube above is a
tor-independent square.  The same holds for the cube obtained by base change along any
representative $\operatorname{Spec}(k)\to S$ of $p$. -/
theorem lem_residue_cube_tor_independent (hfl₁ : IsFlatHom f₁) (hfl₂ : IsFlatHom f₂)
    (x : Representative S') : BaseChange.CubeFacesTorIndependent f₁ f₂ x.hom := by
  sorry

/-- **Proposition 12.8** (`prop:relatively_perfect_locus`): let `f₁`, `f₂` be proper morphisms to a
Noetherian algebraic space `S'`, and let $K \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  If `f₂`
is flat, the points `p` of `|S'|` with a representative `t : Spec k ⟶ S'` such that
$\mathbf{L}(t')^*K$ is relatively perfect over $Y_1 \times_{S'} \mathrm{Spec}(k)$ form an open
subset, and every representative of such a point has this property.  If `f₁` is flat, the same holds
for `Y₂` in place of `Y₁`.

The printed statement is about one representative of each point `p`, the morphism `t_p` from the
residue field of `p`; it follows, since the property does not depend on the representative.

Source statement: Let $S$ be a Noetherian algebraic space, $f_1\colon Y_1 \to S$ and
$f_2\colon Y_2 \to S$ be proper morphisms of algebraic spaces with $f_2$ (resp.\ $f_1$) flat, and
$K\in D^b_{\operatorname{coh}}(Y_1 \times_S Y_2)$.  Then the collection of $p\in |S|$ such that
$\mathbf{L}(t^\prime_p)^\ast K$ is relatively perfect over $Y_1^p$ (resp.\ $Y_2^p$) forms an open
subset. -/
theorem prop_relatively_perfect_locus (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    (IsFlatHom f₂ →
      IsOpen {p : Pts S' | ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)} ∧
        {p : Pts S' | ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)} =
        {p : Pts S' | ∀ x : Representative S', x.Represents p →
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)}) ∧
    (IsFlatHom f₁ →
      IsOpen {p : Pts S' | ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)} ∧
        {p : Pts S' | ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)} =
        {p : Pts S' | ∀ x : Representative S', x.Represents p →
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)}) := by
  sorry

/-- **Theorem 12.9** (1) (`thm:fm_locus_weak_approx1`): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'`, and $E \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  Then `FM(E)`
is an open subset of `|S'|`.

Source statement: Consider proper flat morphisms $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ of
Noetherian algebraic spaces.  Let $E\in D_{\operatorname{coh}}^b(Y_1 \times_{S}  Y_2 )$.  Then:
(1) $\operatorname{FM}(E)$ is an open subset of $|S|$ [...]. -/
theorem thm_fm_locus_weak_approx1 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (E : D B S hS (Limits.pullback f₁ f₂)) (hE : DbCoh _ E) :
    IsOpen (FMLocus f₁ f₂ E) := by
  sorry

/-- **Theorem 12.9** (2) (`thm:fm_locus_weak_approx2`): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'`, and $E \in D^b_{\mathrm{coh}}(Y_1 \times_{S'} Y_2)$.  Then
$|t|^{-1}(\mathrm{FM}(E)) = \mathrm{FM}(\mathbf{L}(t')^*E)$ for every morphism `t : T ⟶ S'` of
algebraic spaces.

Source statement: Consider proper flat morphisms $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ of
Noetherian algebraic spaces.  Let $E\in D_{\operatorname{coh}}^b(Y_1 \times_{S}  Y_2 )$.  Then:
[...] (2) $\operatorname{FM}(E)$ commutes with arbitrary base change: for every morphism
$t\colon T \to S$ of algebraic spaces, with induced map $t^\prime$ on the product,
$t^{-1}(\operatorname{FM}(E))=\operatorname{FM}(\mathbf{L}(t^\prime)^\ast E)$. -/
theorem thm_fm_locus_weak_approx2 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (E : D B S hS (Limits.pullback f₁ f₂)) (hE : DbCoh _ E)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ S') :
    ptsMap t ⁻¹' FMLocus f₁ f₂ E =
      FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t E) := by
  sorry

end Loci

open scoped Topology in
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Example 12.10** (`ex:fm_locus_counterexample`): let $S = \mathrm{Spec}(\mathbb{Z})$, the
terminal scheme, let $p_1 < p_2 < \cdots$ be prime numbers, `t n` the morphism
$\mathrm{Spec}(\mathbb{F}_{p_n}) \to S$, and $K = \mathcal{O}_S \oplus \bigoplus_{n \geq 1}
(t_n)_*\mathcal{O}[n]$; here `P` is a coproduct of the objects $(t_n)_*\mathcal{O}[n]$, and `K'` is
`K` as a kernel on $S \times_S S$, for $Y_1 = Y_2 = S$ and the identities.  Then:

* $K \in D^-_{\mathrm{coh}}(S)$;
* $\Phi_K(\mathcal{O}_S) \cong K$ is not bounded below, and $\Phi_K$ does not preserve
  $D^b_{\mathrm{coh}}$;
* for a representative $x \colon \mathrm{Spec}(k) \to S$ of a point other than the `p_n`,
  $\mathbf{L}x^*K \cong \mathcal{O}$ and the fibre of $\Phi_K$ at `x` is the identity;
* for a representative `x` of `p_n`, $\mathbf{L}x^*K \cong \mathcal{O} \oplus \mathcal{O}[n] \oplus
  \mathcal{O}[n+1]$, the fibre of $\Phi_K$ at `x` is $E \mapsto E \oplus E[n] \oplus E[n+1]$, and it
  is fully faithful neither on $D_{\mathrm{qc}}$ nor on $D^b_{\mathrm{coh}}$;
* $\mathrm{FM}(K) = \mathrm{fm}(K) = |S| \setminus \{p_1, p_2, \dots\}$, which is not open.

The hypothesis `h𝔽` holds for every site, since the prime fields are finite
(`AlgebraicGeometry.Space.contains_spec_of_countable`).

Source statement: Let $S=\operatorname{Spec}(\mathbb{Z})$.  Set $Y_1=Y_2=S$ with $f_1$ and $f_2$ the
identity.  Choose an infinite sequence of prime numbers $p_1 < p_2 < \cdots$.  For each $n\geq 1$,
denote by $t_n\colon \operatorname{Spec}(\mathbb{F}_{p_n}) \to S$ the associated closed immersion.
Consider $K := \mathcal{O}_S \oplus \bigoplus_{n\geq 1} (t_n)_\ast
\mathcal{O}_{\operatorname{Spec}(\mathbb{F}_{p_n})} [n] \in D^-_{\operatorname{coh}}(S)$.  Note that
$\Phi_K (\mathcal{O}_S)\cong K$ is not bounded below, and so $\Phi_K$ does not preserve
$D^b_{\operatorname{coh}}$.  Let $t\colon \operatorname{Spec}(k)\to S$ be a representative of a
point $p\in |S|$.  If $p\not\in \{p_1,p_2,\dots\}$, then $\mathbf{L}t^\ast K\cong
\mathcal{O}_{\operatorname{Spec}(k)}$, and so the fiber of $\Phi_K$ at $t$ is the identity.  If
$p=p_n$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)} \oplus
\mathcal{O}_{\operatorname{Spec}(k)}[n] \oplus \mathcal{O}_{\operatorname{Spec}(k)}[n+1]$, and so
the fiber of $\Phi_K$ at $t$ is the endofunctor $E\mapsto E\oplus E[n] \oplus E[n+1]$.  This
endofunctor is not fully faithful (e.g.\ compare the dimensions of the endomorphism algebras of
$\mathcal{O}_{\operatorname{Spec}(k)}$ and of its image).  Thus,
$\operatorname{FM}(K)=\operatorname{fm}(K)=|S|\setminus \{p_1,p_2,\dots\}$, which is not open. -/
theorem ex_fm_locus_counterexample (p : ℕ+ → ℕ)
    [∀ n, Fact (p n).Prime] (hp : StrictMono p)
    (h𝔽 : ∀ n, B.Contains (Spec (.of (ULift.{u} (ZMod (p n))))))
    (t : ∀ n, AlgebraicSpace.fieldSpace B.contains_terminal (h𝔽 n) (terminal.from _) ⟶
      AlgebraicGeometry.yonedaSpace B (⊤_ Scheme.{u}) B.contains_terminal
        (Over.mk (𝟙 (B.obj B.contains_terminal))))
    (P : Cofan fun n : ℕ+ ↦ ((push (t n)).obj (IntegralTransform.structureObj _))⟦(n : ℤ)⟧)
    (hP : IsColimit P) :
    letI Z := AlgebraicGeometry.yonedaSpace B (⊤_ Scheme.{u}) B.contains_terminal
      (Over.mk (𝟙 (B.obj B.contains_terminal)))
    letI K : D B _ B.contains_terminal Z := IntegralTransform.structureObj _ ⊞ P.pt
    letI K' : D B _ B.contains_terminal (Limits.pullback (𝟙 Z) (𝟙 Z)) :=
      (pull (pullback.fst _ _)).obj K
    letI U : Set (Pts Z) := (Set.range fun n ↦ (AlgebraicSpace.ofHom (t n)).point)ᶜ
    DminusCoh _ K ∧
      Nonempty ((transformOver (𝟙 Z) (𝟙 Z) K').obj (IntegralTransform.structureObj Z) ≅ K) ∧
      (¬ ∃ a : ℤ, K.IsGE a) ∧
      (¬ ∀ E, DbCoh Z E → DbCoh Z ((transformOver (𝟙 Z) (𝟙 Z) K').obj E)) ∧
      (∀ x : Representative Z,
        ((∀ n, ¬ x.Represents (AlgebraicSpace.ofHom (t n)).point) →
          Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space) ∧
            Nonempty (DCAG.IntegralTransform.fibreTransform (𝟙 Z) (𝟙 Z) x.hom K' ≅ 𝟭 _)) ∧
        (∀ n, x.Represents (AlgebraicSpace.ofHom (t n)).point →
          Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space ⊞
            ((IntegralTransform.structureObj x.space)⟦(n : ℤ)⟧ ⊞
              (IntegralTransform.structureObj x.space)⟦(n + 1 : ℤ)⟧)) ∧
            Nonempty (DCAG.IntegralTransform.fibreTransform (𝟙 Z) (𝟙 Z) x.hom K' ≅
              𝟭 _ ⊞ (shiftFunctor _ (n : ℤ) ⊞ shiftFunctor _ (n + 1 : ℤ))) ∧
            ¬ FullyFaithfulOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform (𝟙 Z)
              (𝟙 Z) x.hom K') ∧
            ¬ FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform
              (𝟙 Z) (𝟙 Z) x.hom K'))) ∧
      FMLocus (𝟙 Z) (𝟙 Z) K' = U ∧ fmLocus (𝟙 Z) (𝟙 Z) K' = U ∧
        ¬ IsOpen[instTopologicalSpacePts Z] U := by
  sorry

/-! ### Appendix A: preferred equivalence classes -/

section Gluing

open CategoryTheory.Triangulated DCAG.WeakApproximability

universe w vZ uZ vD uD vU uU

/-- **Lemma A.1** (`lem:BNP_weak_version_for_glueing`): consider a recollement of triangulated
categories $\mathcal{D}_Z \to \mathcal{D} \to \mathcal{D}_U$, a compact object `GU` of
$\mathcal{D}_U$ with the `t`-structure `tU` that it compactly generates, and a compact generator
`G'` of $\mathcal{D}$ with $j^*G' \in \mathcal{D}_U^{\leq m}$.  Then $G = G'[m] \oplus j_!G_U$ is a
compact generator of $\mathcal{D}$, and the `t`-structure `t` on $\mathcal{D}$ compactly generated
by `G` is the gluing of the `t`-structure `tZ` on $\mathcal{D}_Z$ compactly generated by $i^*G$ and
of `tU`; `t` is in the preferred equivalence class.

A `t`-structure is compactly generated by a compact object `G` if its aisle is
$\overline{\langle G\rangle}^{(-\infty,0]}$, here `Coprod (shiftTail G 0)`.  $\mathcal{D}$ has small
coproducts and is locally small; `w` is the universe of the index sets of the coproducts.

Source statement: Consider a recollement of triangulated categories [...] Let $G_U$ be a compact
object of $\mathcal{D}_U$.  Assume that $\mathcal{D}$ admits a compact generator $G^\prime$ such
that $j^\ast G^\prime\in \mathcal{D}_U^{\leq m}$ for some $m\in\mathbb{Z}$ (here,
$\mathcal{D}_U^{\leq 0}$ is the aisle of the $t$-structure on $\mathcal{D}_U$ compactly generated by
$G_U$).  There exists a compact generator $G\in \mathcal{D}$, which can be taken to be
$G^\prime[m] \oplus j_! G_U$, such that the $t$-structure on $\mathcal{D}$ compactly generated by
$G$ is the gluing of the $t$-structure on $\mathcal{D}_Z$ compactly generated by $i^\ast G$ and the
$t$-structure on $\mathcal{D}_U$ compactly generated by $G_U$.  In particular, the glued
$t$-structure is in the preferred equivalence class. -/
theorem lem_BNP_weak_version_for_glueing {DZ : Type uZ} {D : Type uD} {DU : Type uU}
    [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU] [Preadditive DZ] [Preadditive D]
    [Preadditive DU] [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU] [HasShift DZ ℤ]
    [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DZ n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
    [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
    [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
    [CategoryTheory.IsTriangulated DU] [LocallySmall.{w} D] [HasCoproducts.{w} D]
    (R : Recollement DZ D DU) (GU : DU) (hGU : IsCompactAb.{w} GU) (G' : D)
    (hG' : IsCompactAb.{w} G') (hG'g : IsZeroDetecting G') (tU : TStructure DU)
    (htU : tU.le 0 = Coprod.{w} (shiftTail GU 0)) (m : ℤ)
    (hm : tU.le m (R.jStar.obj G')) :
    IsCompactAb.{w} (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧
      IsZeroDetecting (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧
      ∃ (tZ : TStructure DZ) (t : TStructure D),
        tZ.le 0 = Coprod.{w}
          (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0) ∧
        t.le 0 = Coprod.{w} (shiftTail (G'⟦m⟧ ⊞ R.jShriek.obj GU) 0) ∧
        (∀ (n : ℤ) (E : D),
          (t.le n E ↔ tZ.le n (R.iStar.obj E) ∧ tU.le n (R.jStar.obj E)) ∧
            (t.ge n E ↔ tZ.ge n (R.iShriek.obj E) ∧ tU.ge n (R.jStar.obj E))) ∧
        InPreferredClass.{w} t := by
  sorry

end Gluing

/-- **Lemma A.2** (`lem:support_for_pullback`): for a morphism `f : Y ⟶ X` of algebraic spaces and a
closed `Z ⊆ |X|`, $\mathbf{L}f^*$ maps $D_{\mathrm{qc},Z}(X)$ to $D_{\mathrm{qc},f^{-1}(Z)}(Y)$.

Source statement: Let $f\colon Y \to X$ be a morphism of algebraic spaces.  Let $Z\subseteq |X|$ be
a closed subset.  Then
$\mathbf{L}f^\ast (D_{\operatorname{qc},Z}(X))\subseteq D_{\operatorname{qc},f^{-1}(Z)}(Y)$. -/
theorem lem_support_for_pullback {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (Z : Set (Pts X))
    (hZc : IsClosed Z) (E : D B S hS X) (hE : DqcSupported X Z E) :
    DqcSupported Y (ptsMap f ⁻¹' Z) ((pull f).obj E) := by
  sorry

/-- **Lemma A.3** (`lem:support_for_pushforward`): for a quasi-compact quasi-separated morphism
`f : Y ⟶ X` of algebraic spaces and a closed `Z ⊆ |X|`, $\mathbf{R}f_*$ maps
$D_{\mathrm{qc},f^{-1}(Z)}(Y)$ to $D_{\mathrm{qc},Z}(X)$.

Source statement: Let $f\colon Y \to X$ be a quasi-compact quasi-separated morphism of algebraic
spaces.  Let $Z\subseteq |X|$ be a closed subset.  Then
$\mathbf{R}f_\ast (D_{\operatorname{qc},f^{-1}(Z)}(Y))\subseteq D_{\operatorname{qc},Z}(X)$. -/
theorem lem_support_for_pushforward {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) (Z : Set (Pts X))
    (hZc : IsClosed Z) (E : D B S hS Y) (hE : DqcSupported Y (ptsMap f ⁻¹' Z) E) :
    DqcSupported X Z ((push f).obj E) := by
  sorry

section Supported

-- AxiomMath has several proofs of these properties; one is chosen here, so that the statements are
-- the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000]
  AlgebraicGeometry.Space.derivedCategoryB_isQuasicoherentOnSite_isStableUnderShift
  AlgebraicGeometry.Space.quasicoherentDerivedProperty_isTriangulated

/-- **Lemma A.4** (`lem:spacey_recollement`): let `X` be a quasi-compact quasi-separated algebraic
space, `j : U ⟶ X` a quasi-compact open immersion and $Z = |X| \setminus |U|$.  There is a
recollement of $D_{\mathrm{qc}}(X)$ by $\mathbf{R}j_* \colon D_{\mathrm{qc}}(U) \to
D_{\mathrm{qc}}(X)$ (`R.iLower`), its left adjoint $\mathbf{L}j^*$ (`R.iStar`), its right adjoint
$j^\times$ (`R.iShriek`), and the inclusion $i_* \colon D_{\mathrm{qc},Z}(X) \to
D_{\mathrm{qc}}(X)$ (`R.jShriek`) with its right adjoint $i^!$ (`R.jStar`) and the right adjoint
$i^*$ of $i^!$ (`R.jUpper`).  For a closed `W ⊆ |X|` with quasi-compact complement there is a
recollement of $D_{\mathrm{qc},W}(X)$ of the same form, by the restrictions of $\mathbf{R}j_*$ and
of $\mathbf{L}j^*$ and the inclusion of $D_{\mathrm{qc},W\cap Z}(X)$; the right adjoint $j^!_W$ of
the restriction of $\mathbf{R}j_*$ is `R.iShriek`.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Let $j\colon U\to X$
be a quasi-compact open immersion.  Let $Z:=|X|\setminus |U|$.  There exists a recollement [...]
where $i_\ast$ is the natural inclusion and $j^\times$ the right adjoint of $\mathbf{R}j_\ast$.
Additionally, given a closed $W\subseteq |X|$ subset with quasi-compact complement, there exists a
recollement [...] where $i_\ast$ is the natural inclusion. -/
theorem lem_spacey_recollement {U X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjq : IsQcqsHom j) :
    (∃ R : Recollement (Space.QuasicoherentDerivedCategory.{u, u} B S hS U.1 U.2)
        (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap j))ᶜ).FullSubcategory,
      Nonempty (R.iLower ⋙ (Dqc X).ι ≅ (Dqc U).ι ⋙ push j) ∧
        Nonempty (R.iStar ⋙ (Dqc U).ι ≅ (Dqc X).ι ⋙ pull j) ∧
        Nonempty (R.iShriek ≅ upperTimes j hjq) ∧
        Nonempty (R.jShriek ⋙ (Dqc X).ι ≅
          (quasicoherentDerivedSupportedOn X _).ι ⋙ (Dqc X).ι)) ∧
      ∀ W : Set (Pts X), IsClosed W → _root_.IsCompact Wᶜ →
        ∃ R : Recollement (quasicoherentDerivedSupportedOn U (ptsMap j ⁻¹' W)).FullSubcategory
            (quasicoherentDerivedSupportedOn X W).FullSubcategory
            (quasicoherentDerivedSupportedOn X (W ∩ (Set.range (ptsMap j))ᶜ)).FullSubcategory,
          Nonempty (R.iLower ⋙ (quasicoherentDerivedSupportedOn X W).ι ⋙ (Dqc X).ι ≅
            (quasicoherentDerivedSupportedOn U _).ι ⋙ (Dqc U).ι ⋙ push j) ∧
          Nonempty (R.iStar ⋙ (quasicoherentDerivedSupportedOn U _).ι ⋙ (Dqc U).ι ≅
            (quasicoherentDerivedSupportedOn X W).ι ⋙ (Dqc X).ι ⋙ pull j) ∧
          Nonempty (R.jShriek ⋙ (quasicoherentDerivedSupportedOn X W).ι ⋙ (Dqc X).ι ≅
            (quasicoherentDerivedSupportedOn X _).ι ⋙ (Dqc X).ι) := by
  sorry

/-- **Remark A.5** (`rmk:stacky_recollement_compacts_preserved_by_ishriek`): in every recollement
between the categories of the first or of the second recollement of Lemma A.4, $i^!$ (`R.jStar`)
preserves small coproducts and $i_*$ (`R.jShriek`) preserves compact objects.

Source statement: In Lemma A.4, $i^!$ preserves small coproducts, and so, $i_\ast$ preserves
compact objects [...]. -/
theorem rmk_stacky_recollement_compacts_preserved_by_ishriek {U X : AlgebraicSpaces B S hS}
    (j : U ⟶ X) :
    (∀ R : Recollement (Space.QuasicoherentDerivedCategory.{u, u} B S hS U.1 U.2)
        (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap j))ᶜ).FullSubcategory,
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) R.jStar) ∧
        ∀ M, IsCompactObject.{u} M → IsCompactObject.{u} (R.jShriek.obj M)) ∧
      ∀ (W : Set (Pts X))
        (R : Recollement (quasicoherentDerivedSupportedOn U (ptsMap j ⁻¹' W)).FullSubcategory
          (quasicoherentDerivedSupportedOn X W).FullSubcategory
          (quasicoherentDerivedSupportedOn X (W ∩ (Set.range (ptsMap j))ᶜ)).FullSubcategory),
        (∀ J : Type u, PreservesColimitsOfShape (Discrete J) R.jStar) ∧
          ∀ M, IsCompactObject.{u} M → IsCompactObject.{u} (R.jShriek.obj M) := by
  sorry

/-- **Lemma A.6** (`lem:etale_nbhd_preferred_class_equivalences`): let `U ⊆ X` and `f : V ⟶ X` be an
elementary distinguished square with `X` quasi-separated and `V` quasi-compact and quasi-separated,
and let `W ⊆ |X| ∖ |U|` be closed.  Then $\mathbf{L}f^*$ and $\mathbf{R}f_*$ map
$D_{\mathrm{qc},W}(X)$ and $D_{\mathrm{qc},f^{-1}(W)}(V)$ into each other, the unit and the counit
of the adjunction are isomorphisms there, both functors preserve the conditions
$D^{\leq n}$ and $D^{\geq n}$ for every `n`, and both preserve the bounded objects.  These are the
two `t`-exact equivalences.

Source statement: Consider an elementary distinguished square $j\colon U \to X$ and
$f\colon V \to X$ where $X$ is quasi-separated and $V$ is quasi-compact and quasi-separated.  Set
$Z:= |X|\setminus |U|$, and let $W\subseteq Z$ be a closed subset.  Then the restrictions of
$\mathbf{L}f^\ast$ and $\mathbf{R}f_\ast$ yield $t$-exact equivalences: (1)
$D_{\operatorname{qc},f^{-1}(W)}(V)$ and $D_{\operatorname{qc},W}(X)$ (2)
$D_{\operatorname{qc},f^{-1}(W)}^b(V)$ and $D_{\operatorname{qc},W}^b(X)$. -/
theorem lem_etale_nbhd_preferred_class_equivalences {X V : AlgebraicSpaces B S hS}
    {U : Subfunctor X.1} (f : V ⟶ X)
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 U f.hom)
    (hXqs : IsQuasiSeparatedSpace X) (hVqc : IsQuasiCompactSpace B S hS V.1)
    (hVqs : IsQuasiSeparatedSpace V) (W : Set (Pts X)) (hW : IsClosed W)
    (hWU : W ⊆ (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ) :
    (∀ E : D B S hS X, DqcSupported X W E →
        DqcSupported V (ptsMap f ⁻¹' W) ((pull f).obj E) ∧ IsIso ((pullPushAdj f).unit.app E) ∧
          (∀ n : ℤ, (E.IsLE n → ((pull f).obj E).IsLE n) ∧
            (E.IsGE n → ((pull f).obj E).IsGE n)) ∧
          (Dbqc X E → Dbqc V ((pull f).obj E))) ∧
      ∀ F : D B S hS V, DqcSupported V (ptsMap f ⁻¹' W) F →
        DqcSupported X W ((push f).obj F) ∧ IsIso ((pullPushAdj f).counit.app F) ∧
          (∀ n : ℤ, (F.IsLE n → ((push f).obj F).IsLE n) ∧
            (F.IsGE n → ((push f).obj F).IsGE n)) ∧
          (Dbqc V F → Dbqc X ((push f).obj F)) := by
  sorry

/-- **Lemma A.7** (`lem:pullback_compact_generator`): let `f : Y ⟶ X` be a quasi-affine morphism of
quasi-compact quasi-separated algebraic spaces and `W ⊆ |X|` a closed subset with quasi-compact
complement.  If `G` is a compact generator of $D_{\mathrm{qc},W}(X)$, then $\mathbf{L}f^*G$ is a
compact generator of $D_{\mathrm{qc},f^{-1}(W)}(Y)$.

Source statement: Let $f\colon Y\to X$ be a quasi-affine morphism of quasi-compact quasi-separated
algebraic spaces.  Fix a closed subset $W\subseteq |X|$ with quasi-compact complement.  Then
$\mathbf{L}f^\ast G$ compactly generates $D_{\operatorname{qc},f^{-1}(W)}(Y)$ whenever
$G\in D_{\operatorname{qc},W}(X)$ does such for $D_{\operatorname{qc},W}(X)$. -/
theorem lem_pullback_compact_generator {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hf : DCAG.AlgebraicSpace.IsQuasiAffineHom f) (W : Set (Pts X)) (hW : IsClosed W)
    (hWc : _root_.IsCompact Wᶜ)
    (G : (quasicoherentDerivedSupportedOn X W).FullSubcategory) (hG : IsCompactObject.{u} G)
    (hG' : IsZeroDetecting G) :
    ∃ (h : Dqc Y ((pull f).obj G.obj.obj))
      (h' : quasicoherentDerivedSupportedOn Y (ptsMap f ⁻¹' W) ⟨_, h⟩),
      IsCompactObject.{u} (⟨_, h'⟩ : (quasicoherentDerivedSupportedOn Y _).FullSubcategory) ∧
        IsZeroDetecting (⟨_, h'⟩ : (quasicoherentDerivedSupportedOn Y _).FullSubcategory) := by
  sorry

/-- **Lemma A.8** (`lem:etale_nbhd_preferred_class`): let `U ⊆ X` and `f : Y ⟶ X` be an elementary
distinguished square of quasi-compact quasi-separated algebraic spaces.  If `U` and `Y` satisfy
P.E.C., so does `X`.

P.E.C. for `X` is written out: for every quasi-compact open immersion `v : V ⟶ X` with complement
`Z`, there is a `t`-structure on $D_{\mathrm{qc},Z}(X)$ with aisles the objects of
$D^{\leq n}$ (the standard one) and it is in the preferred equivalence class.

Source statement: Consider an elementary distinguished square $j\colon U \to X$ and
$f\colon Y \to X$ of quasi-compact quasi-separated algebraic spaces.  If $U$ and $Y$ satisfy P.E.C.,
then so does $X$. -/
theorem lem_etale_nbhd_preferred_class {X Y : AlgebraicSpaces B S hS} {U : Subfunctor X.1}
    (f : Y ⟶ X) (hsq : IsElementaryDistinguishedSquare B S hS X.2 U f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hUqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal U.toFunctor)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hU : ∀ (V : AlgebraicSpaces B S hS) (v : V ⟶ edsOpen B S hS hsq),
      IsOpenImmersion B S hS v.hom → IsQuasiCompact B S hS v.hom →
      ∃ t : Triangulated.TStructure (quasicoherentDerivedSupportedOn (edsOpen B S hS hsq)
          (Set.range (ptsMap v))ᶜ).FullSubcategory,
        (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧
          DCAG.WeakApproximability.InPreferredClass.{u} t)
    (hY : ∀ (V : AlgebraicSpaces B S hS) (v : V ⟶ Y), IsOpenImmersion B S hS v.hom →
      IsQuasiCompact B S hS v.hom →
      ∃ t : Triangulated.TStructure
          (quasicoherentDerivedSupportedOn Y (Set.range (ptsMap v))ᶜ).FullSubcategory,
        (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧
          DCAG.WeakApproximability.InPreferredClass.{u} t)
    (V : AlgebraicSpaces B S hS) (v : V ⟶ X) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) :
    ∃ t : Triangulated.TStructure
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap v))ᶜ).FullSubcategory,
      (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧
        DCAG.WeakApproximability.InPreferredClass.{u} t := by
  sorry

/-- **Lemma A.9** (`lem:preferred_eq_class`): a quasi-compact quasi-separated algebraic space `X`
satisfies P.E.C.: for every quasi-compact open immersion `v : V ⟶ X` with complement `Z`, the
standard `t`-structure on $D_{\mathrm{qc},Z}(X)$ is in the preferred equivalence class.

Source statement: Any quasi-compact quasi-separated algebraic space satisfies P.E.C. -/
theorem lem_preferred_eq_class (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (V : AlgebraicSpaces B S hS) (v : V ⟶ X) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) :
    ∃ t : Triangulated.TStructure
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap v))ᶜ).FullSubcategory,
      (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧
        DCAG.WeakApproximability.InPreferredClass.{u} t := by
  sorry

end Supported

/-- **Example-Claim C.4** (`cmp:ex:unit`), the kernel $K$: for a smooth proper curve $X$ over a
field $k$, the kernel $K = \mathbf{R}\Delta_\ast\mathcal{O}_X \oplus
\mathbf{R}\Delta_\ast\mathcal{O}_X[1]$ on $X \times_k X$ is perfect, and $p_i$-perfect for the two
projections $p_i$.

Here `X` is an object of the site and `π : X ⟶ Spec k` a proper smooth curve over any field `k`,
and the algebraic space is the one represented by `X`.

Source statement: Since $X\times_k X$ is regular, $K$ is perfect.  Hence, by
\Cref{rmk:relative_perfects}\eqref{rmk:relative_perfects3}, $K$ is $p_i$-perfect for each canonical
projection $p_i\colon X\times_k X \to X$. -/
theorem cmp_ex_unit_perfect {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS} (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    Perf _ (IntegralTransform.diagSumKernel f 1) ∧ IsRelPerfOverFst f f
      (IntegralTransform.diagSumKernel f 1) ∧
      IsRelPerfOverSnd f f (IntegralTransform.diagSumKernel f 1) := by
  sorry

/-- **Example-Claim C.4** (`cmp:ex:unit`), the kernel $K^r$: for a smooth proper curve $X$ over a
field $k$, the right-adjoint kernel of Proposition 9.3 for $K = \mathbf{R}\Delta_\ast\mathcal{O}_X
\oplus \mathbf{R}\Delta_\ast\mathcal{O}_X[1]$ is isomorphic to $K^r =
\mathbf{R}\Delta_\ast\mathcal{O}_X \oplus \mathbf{R}\Delta_\ast\mathcal{O}_X[-1]$.

`X` and `π` are as in `cmp_ex_unit_perfect`.  The conclusion begins with the facts on which the
right-adjoint kernel depends: the second projection is a quasi-compact quasi-separated morphism
between quasi-compact quasi-separated spaces, and $K$ and $K^r$ have quasi-coherent cohomology.
`Q` is any right adjoint of the inclusion of $D_{\operatorname{qc}}$, with which the internal Hom
of $D_{\operatorname{qc}}(X \times_k X)$ is formed.

Source statement: The kernel $K^r$ is isomorphic to the right-adjoint kernel of
\Cref{prop:right_adjoint_pullback1}. -/
theorem cmp_ex_unit_right_adjoint_kernel {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS} (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (hp : IsQcqsHom (pullback.snd f f)) (hK : Dqc _ (diagSumKernel f 1))
      (hKr : Dqc _ (diagSumKernel f (-1))),
      ∀ {Q : D B S hS (Limits.pullback f f) ⥤ (Dqc (Limits.pullback f f)).FullSubcategory}
        (adj : (Dqc (Limits.pullback f f)).ι ⊣ Q),
        Nonempty (BaseChange.rightAdjointKernel f f hp adj ⟨_, hK⟩ ≅ ⟨_, hKr⟩) := by
  sorry

/-- **Example-Claim C.4** (`cmp:ex:unit`): let $X$ be a smooth proper curve over a field $k$, $K =
\mathbf{R}\Delta_\ast\mathcal{O}_X \oplus \mathbf{R}\Delta_\ast\mathcal{O}_X[1]$ and $K^r =
\mathbf{R}\Delta_\ast\mathcal{O}_X \oplus \mathbf{R}\Delta_\ast\mathcal{O}_X[-1]$.  There is an
adjunction $\Phi_K \dashv \Phi_{K^r}$ on $D^b_{\operatorname{coh}}(X)$ in $\mathbf{Triang}$ whose
unit is not induced by a morphism of kernels.

`X` and `π` are as in `cmp_ex_unit_perfect`.  The conclusion begins with the facts on which the
functors depend: $D^b_{\operatorname{coh}}(X)$ is stable under the shifts, and the transforms with
the kernels $K$, $K^r$ and $N$ (below) map it to itself.  An adjunction in $\mathbf{Triang}$ is an
adjunction of functors that commutes with the shifts.  The isomorphism `κ` is the identification
$\Phi_N \cong \Phi_{K^r} \circ \Phi_K$ of (`cmp:eq:composite`), where $N =
\mathbf{R}\Delta_\ast\mathcal{O}_X \oplus \mathbf{R}\Delta_\ast\mathcal{O}_X[1] \oplus
\mathbf{R}\Delta_\ast\mathcal{O}_X[-1] \oplus \mathbf{R}\Delta_\ast\mathcal{O}_X$: the equations of
`IsDiagCompositeIso` determine it.  The unit $\eta$ is induced by `u` if it is the
composite of the inverse of $\Phi_{\mathbf{R}\Delta_\ast\mathcal{O}_X} \cong \operatorname{id}$, of
$\Phi_u$ and of `κ`; the isomorphism with $\operatorname{id}$ is the map
`diagCounit`, by which the equation is multiplied.

Source statement: Let $k$ be an algebraically closed field.  Suppose $Y_1=Y_2=X$ is a smooth
projective curve over $S=\operatorname{Spec}(k)$.  We claim that there exists an endoadjunction
$\Phi_K\dashv\Phi_{K^r}$ on $D^b_{\operatorname{coh}}(X)$ in $\mathbf{Triang}$ whose unit is not
induced by a morphism of kernels. -/
theorem cmp_ex_unit {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS} (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (_ : (DbCoh (schemeSpace (hS := hS) X)).IsStableUnderShift ℤ)
      (hK : preservesDbCoh f f (diagSumKernel f 1))
      (hKr : preservesDbCoh f f (diagSumKernel f (-1)))
      (hN : preservesDbCoh f f (diagCompositeKernel f 1 (-1)))
      (κ : transformDb hN ≅ transformDb hK ⋙ transformDb hKr),
      NatTrans.CommShift κ.hom ℤ ∧ IsDiagCompositeIso f (by simp) κ ∧
      ∃ adj : transformDb hK ⊣ transformDb hKr, adj.CommShift ℤ ∧
        ∀ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
          ¬ ∀ A, diagCounit f A.obj ≫ (adj.unit.app A).hom =
            (transformOverMap f f u).app A.obj ≫ (κ.hom.app A).hom := by
  sorry

attribute [local instance 10000] DerivedCategory.instAdditiveShiftFunctorInt in
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Remark C.5** (`cmp:rem:enhanced`), the counit: with the notation of `cmp_ex_unit`, there are
a 2-morphism $\zeta\colon \operatorname{id} \Rightarrow [1]$ on $D^b_{\operatorname{coh}}(X)$ that
is not induced by a morphism of kernels $\mathbf{R}\Delta_\ast\mathcal{O}_X \to
\mathbf{R}\Delta_\ast\mathcal{O}_X[1]$ and an adjunction $\Phi_K \dashv \Phi_{K^r}$ in
$\mathbf{Triang}$ whose counit has the components $(1_A, -\zeta_{A[-1]}, 0, 1_A)$ under
$\Phi_K\Phi_{K^r} \cong \operatorname{id} \oplus [-1] \oplus [1] \oplus \operatorname{id}$.
Neither its unit nor its counit is induced by a morphism of kernels.

The statement begins with the same facts as `cmp_ex_unit`, and with the one for the transform with
kernel the sum for $\Phi_K\Phi_{K^r}$.  The isomorphisms `κ` and `κ'` are the identifications of
$\Phi_{K^r}\Phi_K$ and $\Phi_K\Phi_{K^r}$ with the transforms of the sums of the four kernels: the
equations of `IsDiagCompositeIso` determine them.  The maps
`diagCounit` and `diagShiftCounit` identify the transforms with
kernels $\mathbf{R}\Delta_\ast\mathcal{O}_X$ and $\mathbf{R}\Delta_\ast\mathcal{O}_X[n]$ with
$\operatorname{id}$ and $[n]$. A 2-morphism $\zeta\colon \operatorname{id} \Rightarrow [1]$ in
$\mathbf{Triang}$ is a natural transformation with $\zeta_A[1] = -\zeta_{A[1]}$; the sign is that of
the triangulated functor $[1]$.

Source statement: Additionally, the counit $\epsilon^\prime$ cannot be induced by a morphism of
kernels.  Under $\Phi_K\Phi_{K^r}\cong\operatorname{id}\oplus[-1]\oplus[1]\oplus\operatorname{id}$,
its components are $\epsilon^\prime_A=(1_A,-(\zeta_p)_{A[-1]},0,1_A)$.  A morphism of kernels
inducing $\epsilon^\prime$ would also induce the $2$-morphism with components $-(\zeta_p)_{A[-1]}$.
Applying $[1]$, it would induce $\zeta_p$ up to a sign, and hence this contradicts the choice of
$p$. -/
theorem cmp_rem_enhanced_counit_not_from_kernels {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS}
    (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (_ : (DbCoh (schemeSpace (hS := hS) X)).IsStableUnderShift ℤ)
      (hK : preservesDbCoh f f (diagSumKernel f 1))
      (hKr : preservesDbCoh f f (diagSumKernel f (-1)))
      (hN : preservesDbCoh f f (diagCompositeKernel f 1 (-1)))
      (hN' : preservesDbCoh f f (diagCompositeKernel f (-1) 1))
      (κ : transformDb hN ≅ transformDb hK ⋙ transformDb hKr),
      NatTrans.CommShift κ.hom ℤ ∧ IsDiagCompositeIso f (by simp) κ ∧
      ∃ κ' : transformDb hN' ≅ transformDb hKr ⋙ transformDb hK,
      NatTrans.CommShift κ'.hom ℤ ∧ IsDiagCompositeIso f (by simp) κ' ∧
      ∃ (ζ : 𝟭 (DbCoh (schemeSpace (hS := hS) X)).FullSubcategory ⟶
          shiftFunctor (DbCoh (schemeSpace (hS := hS) X)).FullSubcategory (1 : ℤ))
        (adj : transformDb hK ⊣ transformDb hKr),
        (∀ A, (ζ.app A)⟦(1 : ℤ)⟧' = -ζ.app (A⟦(1 : ℤ)⟧)) ∧ adj.CommShift ℤ ∧
        (∀ w : diagKernel f ⟶ (diagKernel f)⟦(1 : ℤ)⟧,
          ¬ ∀ A, diagCounit f A.obj ≫ (ζ.app A).hom =
            (transformOverMap f f w).app A.obj ≫ diagShiftCounit f 1 A.obj ≫
              ((DbCoh _).ι.commShiftIso (1 : ℤ)).inv.app A) ∧
        (∀ A, letI ε := (κ'.hom.app A).hom ≫ (adj.counit.app A).hom
          (transformOverMap f f (biprod.inl ≫ biprod.inl)).app A.obj ≫ ε =
              diagCounit f A.obj ∧
            (transformOverMap f f (biprod.inr ≫ biprod.inl)).app A.obj ≫ ε =
              -(diagShiftCounit f (-1) A.obj ≫
                ((DbCoh _).ι.commShiftIso (-1 : ℤ)).inv.app A ≫ (ζ.app (A⟦(-1 : ℤ)⟧) ≫
                  (shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).hom.app A).hom) ∧
            (transformOverMap f f (biprod.inl ≫ biprod.inr)).app A.obj ≫ ε = 0 ∧
            (transformOverMap f f (biprod.inr ≫ biprod.inr)).app A.obj ≫ ε =
              diagCounit f A.obj) ∧
        (∀ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
          ¬ ∀ A, diagCounit f A.obj ≫ (adj.unit.app A).hom =
            (transformOverMap f f u).app A.obj ≫ (κ.hom.app A).hom) ∧
        ∀ v : diagCompositeKernel f (-1) 1 ⟶ diagKernel f,
          ¬ ∀ A, (κ'.hom.app A).hom ≫ (adj.counit.app A).hom =
            (transformOverMap f f v).app A.obj ≫ diagCounit f A.obj := by
  sorry

/-- **Remark C.5** (`cmp:rem:enhanced`), the automorphism $\tau$: with the notation of
`cmp_ex_unit`, there are two adjunctions $\Phi_K \dashv \Phi_{K^r}$ in $\mathbf{Triang}$, with
units and counits $(\eta, \epsilon)$ and $(\eta', \epsilon')$, and an automorphism $\tau$ of
$\Phi_{K^r}$ in $\mathbf{Triang}$ with $\eta' = (\tau\Phi_K) \circ \eta$ and $\epsilon' = \epsilon
\circ (\Phi_K\tau^{-1})$, such that $\eta$ is induced by a morphism of kernels and $\eta'$ and
$\tau$ are not.

The facts at the beginning and `κ` are those of `cmp_ex_unit`.

Source statement: In $\mathbf{Triang}$, the adjunctions defined by $(\eta,\epsilon)$ and
$(\eta^\prime,\epsilon^\prime)$ are isomorphic.  Yet, the automorphism $\tau$ relating them is not
induced by a morphism of kernels. -/
theorem cmp_rem_enhanced_tau_not_from_kernels {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS}
    (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (_ : (DbCoh (schemeSpace (hS := hS) X)).IsStableUnderShift ℤ)
      (hK : preservesDbCoh f f (diagSumKernel f 1))
      (hKr : preservesDbCoh f f (diagSumKernel f (-1)))
      (hN : preservesDbCoh f f (diagCompositeKernel f 1 (-1)))
      (κ : transformDb hN ≅ transformDb hK ⋙ transformDb hKr),
      NatTrans.CommShift κ.hom ℤ ∧ IsDiagCompositeIso f (by simp) κ ∧
      ∃ (adj adj' : transformDb hK ⊣ transformDb hKr)
        (τ : transformDb hKr ≅ transformDb hKr),
        adj.CommShift ℤ ∧ adj'.CommShift ℤ ∧ NatTrans.CommShift τ.hom ℤ ∧
        adj'.unit = adj.unit ≫ Functor.whiskerLeft _ τ.hom ∧
        adj'.counit = Functor.whiskerRight τ.inv _ ≫ adj.counit ∧
        (∃ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
          ∀ A, diagCounit f A.obj ≫ (adj.unit.app A).hom =
            (transformOverMap f f u).app A.obj ≫ (κ.hom.app A).hom) ∧
        (∀ u : diagKernel f ⟶ diagCompositeKernel f 1 (-1),
          ¬ ∀ A, diagCounit f A.obj ≫ (adj'.unit.app A).hom =
            (transformOverMap f f u).app A.obj ≫ (κ.hom.app A).hom) ∧
        ∀ v : diagSumKernel f (-1) ⟶ diagSumKernel f (-1),
          ¬ ∀ A, (τ.hom.app A).hom = (transformOverMap f f v).app A.obj := by
  sorry

/-- **Remark C.5** (`cmp:rem:enhanced`), units, counits and mates: with the notation of
`cmp_ex_unit`, there are two adjunctions $\Phi_K \dashv \Phi_{K^r}$ in $\mathbf{Triang}$ with
different units and different counits, for which the mate of the identity of $\Phi_K$ is not the
one for the first adjunction alone.

Source statement: Moreover, kernels alone do not determine units, counits, or mates in
$\mathbf{Triang}$. -/
theorem cmp_rem_enhanced_kernels_do_not_determine {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : BigFppfOver B S hS}
    (π : X ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [Smooth (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map π)]
    [IsCurve k (X := (BigFppfOver.toScheme B S hS).obj X) ((BigFppfOver.toScheme B S hS).map π)] :
    letI f := schemeSpaceMap (hS := hS) π
    ∃ (_ : (DbCoh (schemeSpace (hS := hS) X)).IsStableUnderShift ℤ)
      (hK : preservesDbCoh f f (diagSumKernel f 1))
      (hKr : preservesDbCoh f f (diagSumKernel f (-1)))
      (adj adj' : transformDb hK ⊣ transformDb hKr),
      adj.CommShift ℤ ∧ adj'.CommShift ℤ ∧ adj.unit ≠ adj'.unit ∧ adj.counit ≠ adj'.counit ∧
        conjugateEquiv adj adj' (𝟙 _) ≠ conjugateEquiv adj adj (𝟙 _) := by
  sorry

/-- **Remark C.5** (`cmp:rem:enhanced`), independence of the adjunction data: let $L \dashv R$ be
adjoint functors between $D_{\operatorname{qc}}(Y_1)$ and $D_{\operatorname{qc}}(Y_2)$, for
algebraic spaces $Y_1$ and $Y_2$ over $S'$.  For two choices of the unit and the counit, the units
are both isomorphisms or both not, and so are the counits; and the cones of the two units at an
object have derived-fibre supports with the same image in $|S'|$, as have the cones of the two
counits.

The first two equivalences are the criteria for full faithfulness, and together the one for
equivalence.  The complements of the images are the loci in the proof of Theorem 12.3.

Source statement: Hence, the criteria for full faithfulness and equivalence, as well as
\Cref{thm:openness_for_equivalence_fullfaithful_dbcoh}, are independent of this choice. -/
theorem cmp_rem_enhanced_theorem_12_3_independent {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') {L : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory} (h h' : L ⊣ R) :
    (IsIso h.unit ↔ IsIso h'.unit) ∧ (IsIso h.counit ↔ IsIso h'.counit) ∧
      (∀ (G : (Dqc Y₁).FullSubcategory) {C C' : D B S hS Y₁} {v : (R.obj (L.obj G)).obj ⟶ C}
        {w : C ⟶ G.obj⟦(1 : ℤ)⟧} {v' : (R.obj (L.obj G)).obj ⟶ C'} {w' : C' ⟶ G.obj⟦(1 : ℤ)⟧},
        Triangle.mk (h.unit.app G).hom v w ∈ distTriang (D B S hS Y₁) →
        Triangle.mk (h'.unit.app G).hom v' w' ∈ distTriang (D B S hS Y₁) →
        ptsMap f₁ '' {p | ∃ x : Representative Y₁, x.Represents p ∧ ¬ IsZero ((pull x.hom).obj C)} =
          ptsMap f₁ '' {p | ∃ x : Representative Y₁, x.Represents p ∧
            ¬ IsZero ((pull x.hom).obj C')}) ∧
      ∀ (G : (Dqc Y₂).FullSubcategory) {C C' : D B S hS Y₂} {v : G.obj ⟶ C}
        {w : C ⟶ (L.obj (R.obj G)).obj⟦(1 : ℤ)⟧} {v' : G.obj ⟶ C'}
        {w' : C' ⟶ (L.obj (R.obj G)).obj⟦(1 : ℤ)⟧},
        Triangle.mk (h.counit.app G).hom v w ∈ distTriang (D B S hS Y₂) →
        Triangle.mk (h'.counit.app G).hom v' w' ∈ distTriang (D B S hS Y₂) →
        ptsMap f₂ '' {p | ∃ x : Representative Y₂, x.Represents p ∧ ¬ IsZero ((pull x.hom).obj C)} =
          ptsMap f₂ '' {p | ∃ x : Representative Y₂, x.Represents p ∧
            ¬ IsZero ((pull x.hom).obj C')} := by
  sorry

end

end GL26
