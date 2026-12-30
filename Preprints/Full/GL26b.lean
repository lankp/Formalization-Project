/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctor.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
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
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualizingComplexEtaleCharts
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
import SchemeTheory.Varieties.Geometrically.Regular
import Preliminaries.Categories.Monoidal.InvertibleObject

/-!
# The numbered results of [GL26b] proved in the third tier

Each numbered result of [GL26b] whose tagged declaration needs the modules of
`DerivedCategoriesAndAlgebraicGeometryFull`,
stated against the vocabulary of the `Defs.lean` files it imports and proved by `sorry`: the
challenge of Lake's comparator `comparator/Full/GL26b.json`, whose solution is
`test/Comparator/Full/GL26b.lean`.  A theorem is named after the label of its result.
The results not stated are listed, with the reason, in `Preprints/GL26b.todo`.

## Implementation notes

* The functor $f^!$ of a separated morphism of finite type is $\mathbf{L}j^* \circ p^\times$ for a
  Nagata compactification $f = p \circ j$, where $p^\times$ is right adjoint to $\mathbf{R}p_*$ on
  $D_{\mathrm{qc}}$.  The statements hold for every compactification and every right adjoint.  For a
  proper morphism, $f^!$ is the right adjoint of $\mathbf{R}f_*$.
* For a kernel of a Fourier–Mukai equivalence of proper morphisms to a Noetherian `S'`, the spaces
  `Y₁` and `Y₂` are Noetherian, because they are proper over `S'`.

* Several modules of AxiomMath declare a theorem of the same name, an instance without a name, with
  different proofs.  Two such modules are imported only so that Lean keeps the same proof here and
  in the solution.

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

namespace GL26b

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Space
open DCAG DCAG.AlgebraicSpace DCAG.Invariance
open DCAG.Duality DCAG.Examples DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

-- AxiomMath has several proofs of these properties; one is chosen here, so that the statements are
-- the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
  DerivedCategory.instAdditiveShiftFunctorInt

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The introduction -/

section Partners

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **Theorem 1.1** (`thm:smoothness`): let `f₁`, `f₂` be proper flat morphisms to a Noetherian
algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by `E`.  The
following are equivalent: `f₁` is smooth; `f₂` is smooth; `E` is perfect.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by a kernel
$E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then the following are equivalent: (1) $f_1$ is
smooth (2) $f_2$ is smooth (3) $E\in \operatorname{Perf}(Y_1\times_S Y_2)$. -/
theorem thm_smoothness (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    List.TFAE [IsSmoothHom f₁, IsSmoothHom f₂, Perf _ E] := by
  sorry

/-- **Theorem 1.3** (`thm:gorensteinness`): let `f₁`, `f₂` be proper flat morphisms to a Noetherian
algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by `E`.  Then
`f₁` is Gorenstein if and only if `f₂` is.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by a kernel
$E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then $f_1$ is Gorenstein if, and only if, $f_2$
is Gorenstein. -/
theorem thm_gorensteinness (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    Space.IsGorenstein B S hS f₁.hom ↔ Space.IsGorenstein B S hS f₂.hom := by
  sorry

end Partners

/-- **Example 1.2** (`ex:nonperfect_kernels_are_needed`), geometric regularity: a scheme locally of
finite type over a field is smooth if and only if it is geometrically regular.  The scheme need not
be proper or regular.

Source statement: Consider any regular scheme $Y$ proper over a field $k$ that is not smooth (i.e.
not geometrically regular). -/
theorem ex_nonperfect_kernels_are_needed_geometrically_regular {k : Type u} [Field k]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    Smooth f ↔ IsGeometricallyRegular f := by
  sorry

/-- **Example 1.2** (`ex:nonperfect_kernels_are_needed`), the kernel of the identity functor: for a
scheme `Y` proper over a field `k`, the integral transform with kernel the direct image of `𝒪_Y`
along the diagonal is isomorphic to the identity functor of $D_{\mathrm{qc}}(Y)$.

Source statement: For example, the pushforward of $\mathcal{O}_Y$ along the diagonal, i.e. the
kernel of the identity functor, is not perfect. -/
theorem ex_nonperfect_kernels_are_needed_identity_functor {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] :
    Nonempty ((Dqc _).ι ⋙ transformOver (overFieldHom hS hk σ f) (overFieldHom hS hk σ f)
        (diagKernel (overFieldHom hS hk σ f)) ≅ (Dqc _).ι) := by
  sorry

/-- **Example 1.2** (`ex:nonperfect_kernels_are_needed`), the claim for every scheme: let `Y` be a
scheme proper over a field `k` and not smooth.  If `E` defines an autoequivalence of
$D^b_{\mathrm{coh}}(Y)$, then `E` is not perfect; and the direct image of `𝒪_Y` along the diagonal
is not perfect.  The scheme `Y` need not be regular.

Source statement: Consider any regular scheme $Y$ proper over a field $k$ that is not smooth (i.e.
not geometrically regular).  [...]  By Proposition 5.10, any autoequivalence of the form $\Phi_E$ on
$D^b_{\operatorname{coh}}(Y)$ with $E\in D^b_{\operatorname{coh}}(Y\times_kY)$ satisfies
$E\not\in \operatorname{Perf}(Y\times_kY)$.  For example, the pushforward of $\mathcal{O}_Y$ along
the diagonal, i.e. the kernel of the identity functor, is not perfect. -/
theorem ex_nonperfect_kernels_are_needed_not_perfect {k : Type u} [Field k]
    (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (hf : ¬ Smooth f) :
    (∀ E, IsFourierMukaiKernel (overFieldHom hS hk σ f) (overFieldHom hS hk σ f) E → ¬ Perf _ E) ∧
      ¬ Perf _ (IntegralTransform.diagKernel (overFieldHom hS hk σ f)) := by
  sorry

/-- **Example 1.2** (`ex:nonperfect_kernels_are_needed`), the curve: let $k = \mathbb{F}_3(t)$.  The
plane cubic $y^2z + x^3 - tz^3 = 0$ over `k` is proper over `k`, regular and not smooth.
The hypothesis `hk` holds for every site, since `k` is countable
(`AlgebraicGeometry.Space.contains_spec_of_countable`).

Source statement: Consider any regular scheme $Y$ proper over a field $k$ that is not smooth (i.e.
not geometrically regular).  For instance, let $k:= \mathbb{F}_3 (t)$ be the rational function field
in one variable, and let $Y$ be the projective plane curve over $k$ given by the equation
$y^2 z + x^3 - t z^3 = 0$ [Kol11, Remark 16]. -/
theorem ex_nonperfect_kernels_are_needed_plane_cubic
    (hk : B.Contains (Spec (.of RatFuncThree.{u}))) (σ : Spec (.of RatFuncThree.{u}) ⟶ S) :
    ∃ _ : IsProper (negPlaneCubicHom RatFuncThree.t.{u}),
      IsProperHom (overFieldHom hS hk σ (negPlaneCubicHom RatFuncThree.t)) ∧
      IsRegularSpace (AlgebraicGeometry.yonedaSpace B S hS
        (overFieldObject hS hk σ (negPlaneCubicHom RatFuncThree.t))) ∧
      ¬ IsSmoothHom (overFieldHom hS hk σ (negPlaneCubicHom RatFuncThree.t)) := by
  sorry

/-! ### Sections 2 and 3 -/

/-- **Example 2.1** (`ex:regular_ring`): for an affine scheme `T` whose ring of functions is
regular, the structure sheaf generates $D^b_{\mathrm{coh}}(T)$: the smallest triangulated
subcategory closed under direct summands that contains it is $D^b_{\mathrm{coh}}(T)$.

Source statement: Let $X=\operatorname{Spec}(R)$ where $R$ is a regular ring.  Then
$\langle \mathcal{O}_X \rangle = D^b_{\operatorname{coh}}(X)$. -/
theorem ex_regular_ring (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsRegularRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] :
    (ObjectProperty.singleton (IntegralTransform.structureObj
      (AlgebraicGeometry.yonedaSpace B S hS T))).triangEnvelope =
      DbCoh (AlgebraicGeometry.yonedaSpace B S hS T) := by
  sorry

/-- **Lemma 3.1** (`lem:invertible_via_etale_presentation`): let `X` be a quasi-compact
quasi-separated algebraic space.  An object `E` of `D(X)` is invertible for the derived tensor
product if and only if there is an étale presentation `s : U ⟶ X`, a finitely presented étale
surjective morphism from a scheme, with $\mathbf{L}s^*E$ invertible.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Let $E\in D(X)$.
Then $E$ is invertible if, and only if, there exists an étale presentation $s\colon U \to X$ such
that $\mathbf{L}s^\ast E$ is invertible. -/
theorem lem_invertible_via_etale_presentation {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E : D B S hS X) :
    @IsInvertible _ _ (Mates.monoidalD X) E ↔
      ∃ (U : BigFppfOver B S hS) (s : yonedaSpace B S hS U ⟶ X),
        IsFinitePresentation B S hS s.hom ∧ IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
          @IsInvertible _ _ (Mates.monoidalD (yonedaSpace B S hS U)) ((pull s).obj E) := by
  sorry

/-- **Lemma 3.2** (`lem:upper_shriek_equals_pullback_for_etale`): for a separated étale morphism
`f : Y ⟶ X` of Noetherian algebraic spaces, $f^! \cong \mathbf{L}f^*$ on
$D_{\mathrm{qc}}(X)$.

Source statement: Let $f\colon Y \to X$ be a separated étale morphism of Noetherian algebraic
spaces.  Then $f^!$ is naturally isomorphic to $\mathbf{L}f^\ast$ on
$D_{\operatorname{qc}}(X)$. -/
theorem lem_upper_shriek_equals_pullback_for_etale {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X) (hsep : IsSeparated B S hS f.hom)
    (het : IsEtale B S hS f.hom) (c : DCAG.Duality.Compactification f)
    (hqc : IsQuasiCompact B S hS c.p.hom)
    (hqs : IsQuasiSeparated B S hS c.p.hom)
    (R : (Dqc X).FullSubcategory ⥤ (Dqc c.space).FullSubcategory)
    (adj : pushQc c.p hqc hqs ⊣ R) :
    Nonempty (R ⋙ pullQc c.j ≅ pullQc f) := by
  sorry

/-- **Lemma 3.3** (`lem:pullback_dualizing_complex`): for a separated morphism of finite type
`f : Y ⟶ X` between Noetherian algebraic spaces and a dualizing complex `K` on `X`, the complex
$f^!K$ is dualizing on `Y`.

Source statement: Let $f\colon Y \to X$ be a separated morphism of finite type between Noetherian
algebraic spaces.  If $K$ is a dualizing complex on $X$, then $f^! K$ is a dualizing complex on
$Y$. -/
theorem lem_pullback_dualizing_complex {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X) (hsep : IsSeparated B S hS f.hom)
    (hft : IsFiniteTypeHom f) (c : DCAG.Duality.Compactification f)
    (hqc : IsQuasiCompact B S hS c.p.hom)
    (hqs : IsQuasiSeparated B S hS c.p.hom)
    (R : (Dqc X).FullSubcategory ⥤ (Dqc c.space).FullSubcategory)
    (adj : pushQc c.p hqc hqs ⊣ R) (K : (Dqc X).FullSubcategory)
    (hK : IsDualizingComplexOnSpace B S hS X.1 X.2 hX.2.2 K) :
    IsDualizingComplexOnSpace B S hS Y.1 Y.2 hY.2.2 ((R ⋙ pullQc c.j).obj K) := by
  sorry

/-! ### Section 4 -/

/-- **Lemma 4.3** (`lem:Gorenstein_morphism_iff_invertible`): a proper flat morphism `f : Y ⟶ X` to
a Noetherian algebraic space is Gorenstein if and only if $f^!\mathcal{O}_X$ is invertible for the
derived tensor product.  The space `Y` is Noetherian because it is proper over `X`.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic spaces.
Then $f$ is Gorenstein if, and only if, $f^!\mathcal{O}_X$ is invertible. -/
theorem lem_Gorenstein_morphism_iff_invertible {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hfl : IsFlatHom f)
    (R : (Dqc X).FullSubcategory ⥤ (Dqc Y).FullSubcategory)
    (adj : pushQc f hf.2.1.2 (Space.isQuasiSeparated_of_isSeparated B S hS hf.1) ⊣ R) :
    Space.IsGorenstein B S hS f.hom ↔
      @IsInvertible _ _ (Mates.monoidalD Y) (R.obj (structureQcObj X)).obj := by
  sorry

/-- **Lemma 4.4** (`lem:Gorenstein_iff_serre_functor_relative`): for a proper flat morphism
`f : Y ⟶ X` to a Noetherian algebraic space, `Perf(Y)` has an `f`-Serre functor if and only if `f`
is Gorenstein.  The space `Y` is Noetherian because it is proper over `X`.  The internal Hom in the
definition of an `f`-Serre functor is that of `D(𝒪)`; it agrees with the one of $D_{\mathrm{qc}}$
there, the first argument being perfect or pseudo-coherent and the second bounded below.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic spaces.
Then $\operatorname{Perf}(Y)$ admits an $f$-Serre functor if, and only if, $f$ is Gorenstein. -/
theorem lem_Gorenstein_iff_serre_functor_relative {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (SerreFunctor f) ↔ Space.IsGorenstein B S hS f.hom := by
  sorry

section Partners

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **Lemma 4.5 (1)** (`lem:Gorenstein_alt_proof1`): let `f₁`, `f₂` be proper morphisms to a
Noetherian algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by
`K`.  There is an isomorphism $\mathbf{R}(f_1)_* \mathbf{R}\mathcal{H}om(P, Q) \cong
\mathbf{R}(f_2)_* \mathbf{R}\mathcal{H}om(\Phi_K(P), \Phi_K(Q))$, natural in the perfect objects
`P` and `Q` of $D(Y_1)$.  Flatness is not needed.  The internal Hom is that of `D(𝒪)`; it agrees
with the one of $D_{\mathrm{qc}}$ here, the first argument being perfect.

Source statement: Let $f_i\colon Y_i \to S$ be proper flat morphisms of Noetherian algebraic
spaces.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by
$B\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  There are natural isomorphisms for all
$P,Q\in \operatorname{Perf}(Y_1)$: (1) $\mathbf{R}(f_1)_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (P,Q) \cong \mathbf{R}(f_2)_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\Phi_B (P), \Phi_B (Q))$. -/
theorem lem_Gorenstein_alt_proof1_push (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (Limits.pullback f₁ f₂)}
    (hK : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ K) :
    Nonempty ((Perf Y₁).ι.op ⋙ pushSheafHom f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y₁).ι ≅
      ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ pushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K)) := by
  sorry

/-- **Lemma 4.5 (2)** (`lem:Gorenstein_alt_proof1`): in the situation of
`lem_Gorenstein_alt_proof1_push`, there is an isomorphism
$\mathbf{R}\mathcal{H}om(\mathbf{R}(f_1)_* \mathbf{R}\mathcal{H}om(P, Q), \mathcal{O}_{S'}) \cong
\mathbf{R}\mathcal{H}om(\mathbf{R}(f_2)_* \mathbf{R}\mathcal{H}om(\Phi_K(P), \Phi_K(Q)),
\mathcal{O}_{S'})$, natural in the perfect objects `P` and `Q`.  The internal Hom is that of `D(𝒪)`;
it agrees with the one of $D_{\mathrm{qc}}$ here, the first argument being perfect or
pseudo-coherent and the second bounded below.

Source statement: Let $f_i\colon Y_i \to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by $B\in
D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$. [...] (2) $\operatorname{\mathbf{R}\mathcal{H}\!
\mathit{om}} ( \mathbf{R}(f_1)_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (P,Q)
,\mathcal{O}_S) \cong \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\mathbf{R}(f_2)_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\Phi_B (P), \Phi_B (Q)), \mathcal{O}_S)$. -/
theorem lem_Gorenstein_alt_proof1_dual (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (Limits.pullback f₁ f₂)}
    (hK : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ K) :
    Nonempty ((Perf Y₁).ι.op ⋙ dualPushSheafHom f₁ ⋙
        (Functor.whiskeringLeft _ _ _).obj (Perf Y₁).ι ≅
      ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ dualPushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K)) := by
  sorry

/-- **Lemma 4.6** (`lem:Gorenstein_alt_proof2`): let `f₁`, `f₂` be proper morphisms to a Noetherian
algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by `K`, and let
`𝕊₁` be an `f₁`-Serre functor.  Let `R` be right adjoint to $\mathbf{R}(p_2)_*$ on
$D_{\mathrm{qc}}$, so that $R(\mathcal{O}_{Y_2}) = p_2^!\mathcal{O}_{Y_2}$, and let `Q` be right
adjoint to the inclusion of $D_{\mathrm{qc}}(Y_1 \times_{S'} Y_2)$, which gives the internal Hom of
$D_{\mathrm{qc}}$.  Then $\Phi_K$ and the integral transform $\Psi$ from $Y_2$ to $Y_1$ with kernel
$\mathbf{R}\mathcal{H}om(K, p_2^!\mathcal{O}_{Y_2})$ preserve perfect objects, and with
$\mathbb{S}_2 = \Phi_K \circ \mathbb{S}_1 \circ \Psi$ there is an isomorphism
$\mathbf{R}(f_1)_* \mathbf{R}\mathcal{H}om(Q', \mathbb{S}_1(P)) \cong
\mathbf{R}(f_2)_* \mathbf{R}\mathcal{H}om(\Phi_K(Q'), \mathbb{S}_2(\Phi_K(P)))$, natural in the
perfect objects `P` and `Q'` of $D(Y_1)$.  Flatness is not needed.

The internal Hom of $D_{\mathrm{qc}}$ used here is the right adjoint of the derived tensor product
([GL26, Lemma 2.11], `DCAG.AlgebraicSpace.tensorQcRightAdjointIsoQcHom`).  Because `K` is
pseudo-coherent and $p_2^!\mathcal{O}_{Y_2}$ is in $D^+_{\mathrm{qc}}$
(`DCAG.Duality.dplusQc_upperShriek`), it agrees with the one of `D(𝒪)`
(`DCAG.AlgebraicSpace.sheafHomObj_mem_Dqc_of_isPseudoCoherent`).

Source statement: Let $f_i\colon Y_i \to S$ be proper flat morphisms of Noetherian algebraic
spaces.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by
$B\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Denote by $p_i\colon Y_1\times_S Y_2 \to Y_i$
the projections.  If $\mathbb{S}_1$ is an $f_1$-Serre functor, then there are natural isomorphisms
for all $P,Q\in \operatorname{Perf}(Y_1)$: $\mathbf{R}(f_2)_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\Phi_B (Q), \mathbb{S}_2 (\Phi_B (P)))
\cong \mathbf{R}(f_1)_\ast \operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (Q,
\mathbb{S}_1 (P))$ where $\mathbb{S}_2 := \Phi_B \circ \mathbb{S}_1 \circ
\Phi_{\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(B,p_2^! \mathcal{O}_{Y_2})}$.  Here,
$\Phi_{\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(B,p_2^! \mathcal{O}_{Y_2})}$ denotes the
integral transform from $D_{\operatorname{qc}}(Y_2)$ to $D_{\operatorname{qc}}(Y_1)$, i.e. the roles
of $p_1$ and $p_2$ are interchanged. -/
theorem lem_Gorenstein_alt_proof2 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (Limits.pullback f₁ f₂)}
    (hK : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ K)
    (hqc : IsQuasiCompact B S hS (Limits.pullback.snd f₁ f₂).hom)
    (hqs : IsQuasiSeparated B S hS (Limits.pullback.snd f₁ f₂).hom)
    (R : (Dqc Y₂).FullSubcategory ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (adj : pushQc (Limits.pullback.snd f₁ f₂) hqc hqs ⊣ R)
    (Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (adjQ : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q) (𝕊₁ : SerreFunctor f₁) :
    ∃ (hΦ : ∀ P, Perf Y₁ P → Perf Y₂ ((transformOver f₁ f₂ K).obj P))
      (hΨ : ∀ P, Perf Y₂ P → Perf Y₁ ((spanTransform (Limits.pullback.snd f₁ f₂)
        (Limits.pullback.fst f₁ f₂)
        ((qcHom adjQ ⟨K, hK.dbCoh.1.2⟩).obj (R.obj (structureQcObj Y₂))).obj).obj P)),
      Nonempty ((Perf Y₁).ι.op ⋙ pushSheafHom f₁ ⋙
          (Functor.whiskeringLeft _ _ _).obj (𝕊₁.equivalence.functor ⋙ (Perf Y₁).ι) ≅
        (perfTransform f₁ f₂ hΦ).op ⋙ ((Perf Y₂).ι.op ⋙ pushSheafHom f₂ ⋙
          (Functor.whiskeringLeft _ _ _).obj
            ((((Perf Y₁).lift ((Perf Y₂).ι ⋙ spanTransform (Limits.pullback.snd f₁ f₂)
                (Limits.pullback.fst f₁ f₂)
                ((qcHom adjQ ⟨K, hK.dbCoh.1.2⟩).obj (R.obj (structureQcObj Y₂))).obj)
                fun P ↦ hΨ P.obj P.property) ⋙
              𝕊₁.equivalence.functor ⋙ perfTransform f₁ f₂ hΦ) ⋙ (Perf Y₂).ι)) ⋙
          (Functor.whiskeringLeft _ _ _).obj (perfTransform f₁ f₂ hΦ)) := by
  sorry

end Partners

/-! ### Section 5 -/

/-- **Lemma 5.6** (`lem:regular_iff_perfect_is_dbcoh`): a Noetherian algebraic space `X` is regular
if and only if $\operatorname{Perf}(X) = D^b_{\mathrm{coh}}(X)$.

Source statement: A Noetherian algebraic space $X$ is regular if, and only if,
$\operatorname{Perf}(X) = D^b_{\operatorname{coh}}(X)$. -/
theorem lem_regular_iff_perfect_is_dbcoh {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) : IsRegularSpace X ↔ Perf X = DbCoh X := by
  sorry

/-- **Lemma 5.9** (`lem:perf_by_fibers_of_morphism`): let `f : Y ⟶ X` be a finitely presented
morphism of algebraic spaces with `Y` Noetherian, and let `E` be in $D^b_{\mathrm{coh}}(Y)$.  If
every point of `|X|` has a representative `Spec k ⟶ X` such that the derived pullback of `E` to
`Y ×_X Spec k` is perfect, then `E` is perfect.  The morphism from the spectrum of the residue field
of a point is one of its representatives.

Source statement: Let $f\colon Y \to X$ be a finitely presented morphism of Noetherian algebraic
spaces.  For each $p\in |X|$, denote by $t_p\colon \operatorname{Spec}(\kappa(p)) \to X$ the
canonical morphism from the residue field of $p$, and by
$t^\prime_p\colon Y\times_X \operatorname{Spec}(\kappa(p)) \to Y$ the morphism obtained by base
change along $t_p$.  If $E\in D^b_{\operatorname{coh}}(Y)$ satisfies
$\mathbf{L}(t^\prime_p)^\ast E\in \operatorname{Perf}(Y\times_X \operatorname{Spec}(\kappa(p)))$ for
all $p\in |X|$, then $E\in \operatorname{Perf}(Y)$. -/
theorem lem_perf_by_fibers_of_morphism {X Y : AlgebraicSpaces B S hS}
    (hY : IsNoetherianSpace Y) (f : Y ⟶ X) (hf : IsFinitePresentation B S hS f.hom)
    {E : D B S hS Y} (hE : DbCoh Y E)
    (h : ∀ p : Pts X, ∃ x : Representative X, x.Represents p ∧
      Perf (Limits.pullback f x.hom) ((pull (Limits.pullback.fst f x.hom)).obj E)) :
    Perf Y E := by
  sorry

section Partners

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **Proposition 5.7** (`prop:smoothness`): let `f₁`, `f₂` be proper flat morphisms to a Noetherian
algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by `E`.  Then
`f₁` is smooth if and only if `f₂` is.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by a kernel
$E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then $f_1$ is smooth if, and only if, $f_2$ is
smooth. -/
theorem prop_smoothness (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    IsSmoothHom f₁ ↔ IsSmoothHom f₂ := by
  sorry

/-- **Lemma 5.8** (`lem:obstruction_to_singular_equivalence`): let `f₁`, `f₂` be proper morphisms to
a regular Noetherian algebraic space `S'`, with `f₁` flat, such that `Y₁` and `Y₂` are Fourier–Mukai
`S'`-partners given by `K`.  If `Y₁` is not regular, then `K` is not perfect.

Source statement: Let $f_1\colon Y_1 \to S$ and $f_2\colon Y_2 \to S$ be proper flat morphisms to a
regular Noetherian algebraic space.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given
by a kernel $B\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  If $Y_1$ is not regular, then
$B\not\in\operatorname{Perf}(Y_1\times_S Y_2)$. -/
theorem lem_obstruction_to_singular_equivalence (hS' : IsNoetherianSpace S')
    (hreg : IsRegularSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    {K : D B S hS (Limits.pullback f₁ f₂)}
    (hK : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ K)
    (hY₁ : ¬ IsRegularSpace Y₁) : ¬ Perf _ K := by
  sorry

/-- **Proposition 5.10** (`prop:kernel_smoothness`): let `f₁`, `f₂` be proper flat morphisms to a
Noetherian algebraic space `S'` such that `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners given by
`E`.  Then `f₁` is smooth if and only if `E` is perfect.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces.
Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $S$-partners given by a kernel
$E\in D^b_{\operatorname{coh}}(Y_1\times_S Y_2)$.  Then $f_1$ is smooth if, and only if,
$E\in\operatorname{Perf}(Y_1\times_S Y_2)$. -/
theorem prop_kernel_smoothness (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    {E : D B S hS (Limits.pullback f₁ f₂)}
    (hE : DCAG.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    IsSmoothHom f₁ ↔ Perf _ E := by
  sorry

end Partners

end

end GL26b
