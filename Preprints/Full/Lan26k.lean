/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.CohenMacaulay.Defs
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Triangulated.Defs
import FourierMukai.AlgebraicSpace.Dimension.Defs
import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
import FourierMukai.AlgebraicSpace.Points.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.Examples.PoincareBundle.Defs
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.Sup.Defs
import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.GroupScheme.PoincareSheaf.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.RepresentedModuleSingle.Defs
import FourierMukai.IntegralTransform.Defs
import FourierMukai.IntegralTransform.Kernels.Defs
import FourierMukai.Invariance.Defs
import FourierMukai.RelativelyPerfect.Defs
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.BoundedCoherentTriangulated
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemHom
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceChartEq
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentModules
import StacksFrontier.AlgebraicGeometry.Spaces.Dimension
import StacksFrontier.AlgebraicGeometry.Spaces.Finite
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Fibres.ConnectedNeighborhoods
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.EtaleLocalProperty
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.InfinitesimalNeighbourhoodImmersion
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyLinear
import StacksFrontier.Homology.Tor.Products

/-!
# The numbered results of [Lan26k] proved in the third tier

Each numbered result of [Lan26k] whose tagged declaration needs the modules of `FourierMukaiFull`,
stated against the vocabulary of the `Defs.lean` files it imports and proved by `sorry`: the
challenge of Lake's comparator `comparator/Full/Lan26k.json`, whose solution is
`FourierMukaiTest/Comparator/Full/Lan26k.lean`.  The results whose proofs need less are stated in
`Preprints/Lan26k.lean` and `Preprints/Spaces/Lan26k.lean`.  A theorem is named after the label of
its result.  The results not stated are listed, with the reason, in `Preprints/Lan26k.todo`.

## Implementation notes

* The spectrum of a field `k` is the algebraic space `fieldSpace hS hk σ`, for a structure morphism
  `σ : Spec k ⟶ S`.
* $f^!\mathcal{O}_{\operatorname{Spec}(k)}$, for `f` proper, is the value at the structure sheaf of
  any right adjoint of $\mathbf{R}f_*$ on $D_{\operatorname{qc}}$.
* In Example 5.3 an elliptic curve over `k` is an abelian variety `A` with `dim A = 1`.  It is
  identified with its dual by the principal polarization given by the origin, and the dual does not
  occur: `𝒫` is given on `A ×_k A` directly.
* An object of a full subcategory that a functor of the source takes values in is given with the
  membership as part of the conclusion.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*.
-/

namespace Lan26k

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Space
open FourierMukai.RelativelyPerfect
open FourierMukai.IntegralTransform FourierMukai.Invariance
open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries

universe u

-- The abelian structure on the modules of a ringed site and the choice of derived categories are
-- those of the library
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

-- AxiomMath has several proofs of these properties; one is chosen here, so that the statements are
-- the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
  DerivedCategory.instAdditiveShiftFunctorInt

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Section 2: Serre duality -/

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}
  {f₂ : Y₂ ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}

/-- **Lemma 2.5** (`lem:serre_duality`), Serre duality.  Let `f : X ⟶ Spec k` be a proper morphism
from an algebraic space to the spectrum of a field.  For $K \in D_{qc}(X)$ there is a `k`-linear
isomorphism from $\operatorname{Hom}(K, f^!\mathcal{O}_{\operatorname{Spec}(k)})$ to the dual of
$H^0(X_{\textrm{et}}, K)$, natural in `K`.

Source statement: For every $K\in D_{\operatorname{qc}}(X)$, there exists a natural isomorphism
$\operatorname{Hom}_X(K,f^!\mathcal{O}_{\operatorname{Spec}(k)})
\cong\operatorname{Hom}_k(H^0(X_{\textrm{et}},K),k)$.

In the source, 2.4, $f^!$ for `f` proper is naturally isomorphic to the right adjoint of
$\mathbf{R}f_*\colon D_{\operatorname{qc}}(X)\to D_{\operatorname{qc}}(\operatorname{Spec}(k))$; the
statement is for any right adjoint `R`. -/
theorem lem_serre_duality {X : AlgebraicSpaces B S hS}
    {f : X ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f) {hqc : IsQuasiCompact B S hS f.hom} {hqs : IsQuasiSeparated B S hS f.hom}
    {R : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc X).FullSubcategory}
    (adj : pushQc f hqc hqs ⊣ R) :
    let ω := (R.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj
    let H := cohomologyZero k (P := FourierMukai.AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    letI := modulesLinearOver (X := X) k (P := FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
      (𝟙 _) f
    ∃ e : ∀ K : (Dqc X).FullSubcategory, (K.obj ⟶ ω) ≃ₗ[k] Module.Dual k (H.obj K.obj),
      ∀ {K K' : (Dqc X).FullSubcategory} (a : K' ⟶ K) (g : K.obj ⟶ ω) (x : H.obj K'.obj),
        e K' (a.hom ≫ g) x = e K g ((H.map a.hom).hom x) := by
  sorry

/-- **Lemma 2.7** (`lem:dualizing_support`).  Let `f : X ⟶ Spec k` be a proper morphism from an
algebraic space to the spectrum of a field.  Then the support of
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is $|X|$.

Source statement: $\operatorname{Supp}(f^!\mathcal{O}_{\operatorname{Spec}(k)})=|X|$.

In the source, 2.4, $f^!$ for `f` proper is naturally isomorphic to the right adjoint of
$\mathbf{R}f_*\colon D_{\operatorname{qc}}(X)\to D_{\operatorname{qc}}(\operatorname{Spec}(k))$; the
statement is for any right adjoint `R`. -/
theorem lem_dualizing_support {X : AlgebraicSpaces B S hS}
    {f : X ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f) {hqc : IsQuasiCompact B S hS f.hom} {hqs : IsQuasiSeparated B S hS f.hom}
    {R : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc X).FullSubcategory}
    (adj : pushQc f hqc hqs ⊣ R) :
    supp X (R.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj =
      Set.univ := by
  sorry

/-- **Lemma 2.8** (`lem:transport_duality`).  Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be
proper morphisms of algebraic spaces with `k` a field and `F` a `k`-linear equivalence
$D^b_{\operatorname{coh}}(Y_1) \to D^b_{\operatorname{coh}}(Y_2)$ which preserves perfect complexes.
Then $F(P \otimes^{\mathbf{L}} f_1^!\mathcal{O}_{\operatorname{Spec}(k)}) \cong F(P)
\otimes^{\mathbf{L}} f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$, naturally in the perfect complex
`P`.

Source statement: Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Consider a $k$-linear exact equivalence $F\colon
D^b_{\operatorname{coh}}(Y_1)\to D^b_{\operatorname{coh}}(Y_2)$ which preserves perfect complexes.
Then for every $P\in\operatorname{Perf}(Y_1)$ there exists a natural isomorphism,
$F(P\otimes^{\mathbf{L}}f_1^!\mathcal{O}_{\operatorname{Spec}(k)}) \cong
F(P)\otimes^{\mathbf{L}}f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$.

In the source, 2.4, $f^!$ for `f` proper is naturally isomorphic to the right adjoint of
$\mathbf{R}f_*$ on $D_{\operatorname{qc}}$; the statement is for any right adjoints.  That
$-\otimes^{\mathbf{L}}f_i^!\mathcal{O}$ takes perfect complexes to $D^b_{\operatorname{coh}}(Y_i)$
is part of the conclusion.  The exactness of `F` is not needed. -/
theorem lem_transport_duality (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {hqc₁ : IsQuasiCompact B S hS f₁.hom} {hqs₁ : IsQuasiSeparated B S hS f₁.hom}
    {hqc₂ : IsQuasiCompact B S hS f₂.hom} {hqs₂ : IsQuasiSeparated B S hS f₂.hom}
    {R₁ : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc Y₁).FullSubcategory}
    {R₂ : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc Y₂).FullSubcategory}
    (adj₁ : pushQc f₁ hqc₁ hqs₁ ⊣ R₁) (adj₂ : pushQc f₂ hqc₂ hqs₂ ⊣ R₂)
    (F : (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory) [F.IsEquivalence] [F.Additive]
    (hF :
      letI := modulesLinearOver (X := Y₁) k (P := FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
        (𝟙 _) f₁
      letI := modulesLinearOver (X := Y₂) k (P := FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
        (𝟙 _) f₂
      F.Linear k)
    (hperf : ∀ P : (DbCoh Y₁).FullSubcategory, Perf Y₁ P.obj → Perf Y₂ (F.obj P).obj) :
    let ω₁ := (R₁.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj
    let ω₂ := (R₂.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj
    let perf₁ := (Perf Y₁).inverseImage (DbCoh Y₁).ι
    let perf₂ := (Perf Y₂).inverseImage (DbCoh Y₂).ι
    ∃ (h₁ : ∀ P : perf₁.FullSubcategory, DbCoh Y₁ (tensorObj P.obj.obj ω₁))
      (h₂ : ∀ P : perf₂.FullSubcategory, DbCoh Y₂ (tensorObj P.obj.obj ω₂)),
      Nonempty
        ((DbCoh Y₁).lift (perf₁.ι ⋙ (DbCoh Y₁).ι ⋙ (FourierMukai.AlgebraicSpace.tensor Y₁).flip.obj
          ω₁) h₁ ⋙ F ≅
        perf₂.lift (perf₁.ι ⋙ F) (fun P ↦ hperf _ P.property) ⋙
          (DbCoh Y₂).lift (perf₂.ι ⋙ (DbCoh Y₂).ι ⋙ (FourierMukai.AlgebraicSpace.tensor Y₂).flip.obj
            ω₂) h₂) := by
  sorry

/-! ### Section 3: suprema -/

/-- **Lemma 3.2** (`lem:top_tensor`).  Let `A` and `B` be nonzero objects of $D^-(R)$, for a local
ring `R`, whose cohomology in the top degrees `a` and `b` is finite.  Then the cohomology product
$H^a(A) \otimes_R H^b(B) \to H^{a+b}(A \otimes^{\mathbf L}_R B)$ is an isomorphism, $H^a(A)
\otimes_R H^b(B)$ is nonzero, and `a + b` is the top degree of $A \otimes^{\mathbf L}_R B$.

Source statement: Let $(R,\mathfrak{m})$ be a Noetherian local ring.  Pick nonzero $A,B\in
D^-_{\operatorname{coh}}(R)$.  If $a=\operatorname{sup}(A)$ and $b=\operatorname{sup}(B)$, then
$H^{a+b}(A\otimes^{\mathbf{L}}_R B)\cong H^a(A)\otimes_RH^b(B)\neq 0$ and
$\operatorname{sup}(A\otimes^{\mathbf{L}}_RB)=a+b$.

The ring is not assumed Noetherian, and only the two top cohomology modules are assumed finite, so
the statement implies the printed one. -/
theorem lem_top_tensor {R : Type u} [CommRing R] [IsLocalRing R]
    {A B : CochainComplex.DerivedTensor.DObj R} (hA : ¬ IsZero A)
    (hA' : DerivedCategory.TStructure.t.minus A) (hB : ¬ IsZero B)
    (hB' : DerivedCategory.TStructure.t.minus B)
    [Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) A.sup).obj A)]
    [Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) B.sup).obj B)] :
    IsIso (RingTheory.TorProducts.cohomologyTensorProduct A B A.sup B.sup).map ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) A.sup).obj A ⊗
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) B.sup).obj B) ∧
      (((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor R).obj A).obj B).sup =
        A.sup + B.sup := by
  sorry

/-- **Lemma 3.5** (`lem:local-sup-space`).  Let `g : X' ⟶ X` be a flat morphism of algebraic spaces,
and let `x'` be a point of `X'` with image `x`.  For étale morphisms `a : U ⟶ X` and `a' : U' ⟶ X'`
from schemes, points `u` above `x` and `u'` above `x'`, and `K` with quasi-coherent cohomology,
$\mathcal{H}^i(\mathbf{L}a^*K)_u = 0$ if and only if
$\mathcal{H}^i(\mathbf{L}(a')^*\mathbf{L}g^*K)_{u'} = 0$.

Source statement: Let $g\colon X^\prime\to X$ be a flat morphism of quasi-separated locally
Noetherian algebraic spaces.  Choose $x^\prime\in|X^\prime|$ with image $x\in|X|$.  Consider étale
germs $a\colon(U,u)\to(X,x)$ and $a^\prime\colon(U^\prime,u^\prime)\to(X^\prime,x^\prime)$.  Pick
$K\in D^-_{\operatorname{coh}}(X)$ and $i\in\mathbb{Z}$.  Then
$\mathcal{H}^i(\mathbf{L}a^{\ast}K)_u=0$ if, and only if,
$\mathcal{H}^i(\mathbf{L}(a^\prime)^{\ast}\mathbf{L}g^{\ast}K)_{u^\prime}=0$.

The spaces are arbitrary, and `K` only has quasi-coherent cohomology, so the statement implies the
printed one. -/
theorem lem_local_sup_space {X X' : AlgebraicSpaces B S hS} {g : X' ⟶ X}
    (hg : IsFlatHom g) {x : Pts X} {x' : Pts X'} (hx : ptsMap g x' = x) {U U' : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a.hom u x)
    {a' : yonedaSpace B S hS U' ⟶ X'} (ha' : Space.IsEtale B S hS a'.hom)
    {u' : (BigFppfOver.toScheme B S hS).obj U'} (hu' : ChartPoint B S hS U' a'.hom u' x')
    {K : D B S hS X} (hK : Dqc X K) (i : ℤ) :
    IsZero (cohomologyStalk ((pull a).obj K) i u) ↔
      IsZero (cohomologyStalk ((pull a').obj ((pull g).obj K)) i u') := by
  sorry

variable {X : AlgebraicSpaces B S hS}

/-- **Remark/Definition 3.6** (`def:pointwise_sup`): the degrees of nonzero cohomology at a point
are computed on every étale germ.  For `K` with quasi-coherent cohomology, an étale morphism `a : U
⟶ X` from a scheme and a point `u` above `x`, the degrees `i` of `cohomologyDegrees K x`, whose
supremum is $\operatorname{sup}_x(K)$, are those with $\mathcal{H}^i(\mathbf{L}a^*K)_u \neq 0$.

Source statement: Let $X$ be a locally Noetherian quasi-separated algebraic space.  Choose $K\in
D^-_{\operatorname{coh}}(X)$ and $x\in|X|$.  By Lemma 3.5 applied to the identity of $X$, the set
$\{i\in\mathbb{Z}:\mathcal{H}^i(\mathbf{L}a^{\ast}K)_u\neq 0\}$, does not depend on the choice of
étale germ $a\colon(U,u)\to(X,x)$.  [...] Define
$\operatorname{sup}_x(K):=\max\{i\in\mathbb{Z}:\mathcal{H}^i(\mathbf{L}a^{\ast}K)_u\neq0\}$.

The space is arbitrary, and `K` only has quasi-coherent cohomology, so the statement implies the
printed one. -/
theorem def_pointwise_sup {x : Pts X} {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a.hom u x)
    {K : D B S hS X} (hK : Dqc X K) (i : ℤ) :
    i ∈ cohomologyDegrees K x ↔ ¬ IsZero (cohomologyStalk ((pull a).obj K) i u) := by
  sorry

/-- **Remark/Definition 3.6** (`def:pointwise_sup`), the maximum.  For a bounded above object `K` of
$D(\mathcal{O}_X)$ and a point `x`, the set of degrees of nonzero cohomology of `K` at `x` is
nonempty exactly when `x` is in the support of `K`, and then it is bounded above and
$\operatorname{sup}_x(K)$ is its maximum.

Source statement: Let $X$ be a locally Noetherian quasi-separated algebraic space. Choose $K\in
D^-_{\operatorname{coh}}(X)$ and $x\in|X|$. [...] The support $\operatorname{Supp}(K)$ consists of
the points for which this set is nonempty (which agrees with that of [the section on supports]). If
$x\in\operatorname{Supp}(K)$, then the set of integers of nonvanishing of cohomology is bounded
above. Define
$\operatorname{sup}_x(K):=\max\{i\in\mathbb{Z}:\mathcal{H}^i(\mathbf{L}a^{\ast}K)_u\neq0\}$.

The space is arbitrary, and `K` need not have coherent cohomology, so the statement implies the
printed one. -/
theorem def_pointwise_sup_maximum {K : D B S hS X} (hK : DerivedCategory.TStructure.t.minus K)
    (x : Pts X) :
    ((cohomologyDegrees K x).Nonempty ↔ x ∈ supp X K) ∧
      (x ∈ supp X K → BddAbove (cohomologyDegrees K x) ∧
        IsGreatest (cohomologyDegrees K x) (supAt K x)) := by
  sorry

/-- **Corollary 3.7** (`cor:flat_pullback_sup`), flat pullback.  Let `g : X' ⟶ X` be a flat morphism
of algebraic spaces, `K` an object of $D(\mathcal{O}_X)$ with quasi-coherent cohomology and `x'` a
point of `X'` with image `x`.  Then `x'` is in the support of $\mathbf{L}g^*K$ if and only if `x` is
in the support of `K`, and $\operatorname{sup}_{x'}(\mathbf{L}g^*K) = \operatorname{sup}_x(K)$.

Source statement: Let $X$ be a Noetherian algebraic space and $K\in D^-_{\operatorname{coh}}(X)$.
Suppose $g\colon X^\prime\to X$ is a flat morphism from a Noetherian algebraic space.  Choose
$x^\prime\in|X^\prime|$ which maps to $x\in|X|$.  Then
$x^\prime\in\operatorname{Supp}(\mathbf{L}g^{\ast}K)$ if, and only if, $x\in\operatorname{Supp}(K)$.
If these conditions hold, then
$\operatorname{sup}_{x^\prime}(\mathbf{L}g^{\ast}K)=\operatorname{sup}_x(K)$.

The spaces are arbitrary, `K` only has quasi-coherent cohomology, and the equality needs no
condition on the support, so the statement implies the printed one. -/
theorem cor_flat_pullback_sup_flat_pullback
    {X' : AlgebraicSpaces B S hS} {g : X' ⟶ X} (hg : IsFlatHom g)
    {K : D B S hS X} (hK : Dqc X K) {x : Pts X} {x' : Pts X'} (hx : ptsMap g x' = x) :
    (x' ∈ supp X' ((pull g).obj K) ↔ x ∈ supp X K) ∧ supAt ((pull g).obj K) x' = supAt K x := by
  sorry

/-- **Corollary 3.7** (`cor:flat_pullback_sup`), the last claim.  For a nonzero bounded above object
`K` of $D(\mathcal{O}_X)$, the supremum of `K` is the largest of the pointwise suprema of `K` at the
points of its support.

Source statement: Let $X$ be a Noetherian algebraic space and $K\in D^-_{\operatorname{coh}}(X)$.
Suppose $g\colon X^\prime\to X$ is a flat morphism from a Noetherian algebraic space. Choose
$x^\prime\in|X^\prime|$ which maps to $x\in|X|$. [...] Moreover, if $K\in
D^b_{\operatorname{coh}}(X)$ is nonzero, then
$\operatorname{sup}(K)=\max\{\operatorname{sup}_x(K):x\in\operatorname{Supp}(K)\}$. (Note that
$D^-_{\operatorname{coh}}(X) \subseteq D^-(\mathcal{O}_X)$, and so we are applying Definition 3.1.)

The space is arbitrary, and `K` need not have bounded or coherent cohomology, so the statement
implies the printed one. -/
theorem cor_flat_pullback_sup_last_claim {K : D B S hS X} (hK : ¬ IsZero K)
    (hK' : DerivedCategory.TStructure.t.minus K) :
    IsGreatest (supAt K '' supp X K) (DerivedCategory.sup K) := by
  sorry

/-- **Lemma 3.8** (`lem:pointwise_tensor`).  Let `X` be a locally Noetherian algebraic space, and
let `K` and `L` be objects of $D^-_{\operatorname{coh}}(X)$.  Then $K \otimes^{\mathbf L} L$ is in
$D^-_{\operatorname{coh}}(X)$, its support is the intersection of the supports of `K` and `L`, and
at every point of the intersection its pointwise supremum is the sum of those of `K` and `L`.

Source statement: Let $X$ be a Noetherian algebraic space.  Choose $K,L\in
D^-_{\operatorname{coh}}(X)$.  Then $K\otimes^{\mathbf{L}}_{\mathcal{O}_X}L \in
D^-_{\operatorname{coh}}(X)$, and $\operatorname{Supp}(K\otimes^{\mathbf{L}}_{\mathcal{O}_X}L)
=\operatorname{Supp}(K)\cap\operatorname{Supp}(L)$.  Moreover, for every point $x$ in this
intersection, $\operatorname{sup}_x(K\otimes^{\mathbf{L}}_{\mathcal{O}_X}L)
=\operatorname{sup}_x(K)+\operatorname{sup}_x(L)$.

A Noetherian algebraic space is locally Noetherian, so the statement implies the printed one. -/
theorem lem_pointwise_tensor
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {K L : D B S hS X} (hK : DminusCoh X K) (hL : DminusCoh X L) :
    DminusCoh X (tensorObj K L) ∧ supp X (tensorObj K L) = supp X K ∩ supp X L ∧
      ∀ x ∈ supp X K ∩ supp X L, supAt (tensorObj K L) x = supAt K x + supAt L x := by
  sorry

/-! ### Section 4: closed points and perfect complexes -/

variable {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **Lemma 4.1** (`lem:point_perfect`), the existence.  For every closed point `x` of a Noetherian
algebraic space `X` there is a perfect object `P` with `Supp(P) = {x}`.

Source statement: Let $X$ be a Noetherian algebraic space.  For every closed point $x\in|X|$, there
exists $P_x\in\operatorname{Perf}(X)$ such that $\operatorname{Supp}(P_x)=\{x\}$. -/
theorem lem_point_perfect1 (hX : IsNoetherianSpace hZ X) {x : Pts X} (hx : IsClosedPt x) :
    ∃ P : D B S hS X, Perf X P ∧ supp X P = {x} := by
  sorry

/-- **Lemma 4.1** (`lem:point_perfect`), the test at a point.  Let `x` be a closed point of a
Noetherian algebraic space `X` and `P` a perfect object with `Supp(P) = {x}`.  A bounded complex `Q`
with coherent cohomology has `x` in its support if and only if there is a nonzero morphism `P ⟶
Q[i]` for some `i`.

Source statement: Let $x\in|X|$ be a closed point.  Choose $P_x\in\operatorname{Perf}(X)$ satisfying
$\operatorname{Supp}(P_x)=\{x\}$.  Then, for every $Q\in D^b_{\operatorname{coh}}(X)$,
$x\in\operatorname{Supp}(Q)\Longleftrightarrow\operatorname{Hom}_X(P_x,Q[i])\neq 0$ for some
$i\in\mathbb{Z}$. -/
theorem lem_point_perfect2 (hX : IsNoetherianSpace hZ X) {x : Pts X}
    (hx : IsClosedPt x) {P : D B S hS X} (hP : Perf X P) (hPx : supp X P = {x})
    {Q : D B S hS X} (hQ : DbCoh X Q) :
    x ∈ supp X Q ↔ ∃ (i : ℤ) (f : P ⟶ Q⟦i⟧), f ≠ 0 := by
  sorry

/-- **Lemma 4.1** (`lem:point_perfect`), detection of nonzero complexes.  Let `P x` be a perfect
object with support `{x}` for every closed point `x` of a Noetherian algebraic space `X`.  For every
nonzero bounded complex `Q` with coherent cohomology there are a closed point `x`, an integer `i`
and a nonzero morphism `P x ⟶ Q[i]`.

Source statement: Let $X$ be a Noetherian algebraic space. [...] Choose $P_x$ as in (2) for every
closed point $x\in|X|$. If $Q\in D^b_{\operatorname{coh}}(X)$ is nonzero, then
$\operatorname{Hom}_X(P_x,Q[i])\neq 0$ for some closed point $x\in|X|$ and some $i\in\mathbb{Z}$. -/
theorem lem_point_perfect3 (hX : IsNoetherianSpace hZ X)
    (P : Pts X → D B S hS X)
    (hP : ∀ x, IsClosedPt x → Perf X (P x)) (hPx : ∀ x, IsClosedPt x → supp X (P x) = {x})
    {Q : D B S hS X} (hQ : DbCoh X Q) (hQ0 : ¬ IsZero Q) :
    ∃ x, IsClosedPt x ∧ ∃ (i : ℤ) (f : P x ⟶ Q⟦i⟧), f ≠ 0 := by
  sorry

/-- **Lemma 4.2** (`lem:rouquier_thickening_spaces`).  Let `i : Z ⟶ X` be a closed immersion into a
Noetherian algebraic space, with ideal sheaf `I`, and let `C` be an object of `Dᵇ_coh(X)` supported
on `|Z|`.  Then there are `n` and an object `Cₙ` of `Dᵇ_coh(Zₙ)` with `C ≅ R(iₙ)_* Cₙ`, where `iₙ :
Zₙ ⟶ X` is the closed immersion of the `n`-th infinitesimal neighbourhood of `Z`.

Source statement: Let $X$ be a Noetherian algebraic space.  Suppose $i\colon Z\to X$ is a closed
immersion defined by an ideal sheaf $\mathcal{I}\subseteq\mathcal{O}_X$.  For every integer
$n\geq1$, let $i_n\colon Z_n=V(\mathcal{I}^n)\to X$ denote the corresponding closed immersion.  Then
for every $C\in D^b_{\operatorname{coh},|i|(|Z|)}(X)$ there exist an integer $n\geq1$ and an object
$C_n\in D^b_{\operatorname{coh}}(Z_n)$ such that $C\cong\mathbf{R}(i_n)_{\ast}C_n$ in
$D^b_{\operatorname{coh}}(X)$.

AxiomMath's `Space.nthOrderNeighbourhood` of order `n` is cut out by `Iⁿ⁺¹`, so `n ≥ 0` here is the
printed `n ≥ 1`. -/
theorem lem_rouquier_thickening_spaces (hX : IsNoetherianSpace hZ X)
    {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    {C : D B S hS X} (hC : DbCohSupported X (Set.range (ptsMap i)) C) :
    ∃ (n : ℕ) (Cn : D B S hS (closedSubspaceSpace B S hS X
        (nthOrderNeighbourhood B S hS X (closedSubspaceOfIsClosedImmersion B S hS i hi) n))),
      DbCoh _ Cn ∧ Nonempty (C ≅ (push (nthOrderNeighbourhoodInclusion B S hS X
        (closedSubspaceOfIsClosedImmersion B S hS i hi) n)).obj Cn) := by
  sorry

variable {V T W : AlgebraicSpaces B S hS} {q : V ⟶ T} {p : W ⟶ V}

/-- **Lemma 4.3** (`lem:finite_support_exact`), the cohomology sheaves.  Let `q : V ⟶ T` be a proper
morphism of Noetherian algebraic spaces and `p : W ⟶ V` a closed immersion with `p ≫ q` finite.  For
`C` in `Dᵇ_coh(V)` supported on `|W|`, `Hʲ(Rq_* C) ≅ q_* Hʲ(C)` for every `j`.

Source statement: Let $q\colon V\to T$ be a proper morphism of Noetherian algebraic spaces.  Suppose
$p\colon W\to V$ is a closed immersion such that $q \circ p$ is finite.  Then for every $C\in
D^b_{\operatorname{coh},|p|(|W|)}(V)$ there exist isomorphisms $\mathcal{H}^j(\mathbf{R}q_{\ast}C)
\cong q_{\ast}\mathcal{H}^j(C)$ for every $j\in\mathbb{Z}$. Moreover, if $M$ is a coherent sheaf on
$V$ supported on $|W|$, then $q_{\ast}M=0$ if, and only if, $M=0$.  Consequently, for every nonzero
$C\in D^b_{\operatorname{coh},|p|(|W|)}(V)$, $\operatorname{sup}(\mathbf{R}q_{\ast}C) =
\operatorname{sup}(C)$.

Only `T` is assumed Noetherian; `V` is then Noetherian, `q` being proper. -/
theorem lem_finite_support_exact_cohomology_sheaves
    (hT : IsNoetherianSpace hZ T) (hq : IsProperHom q)
    (hp : IsClosedImmersion B S hS p.hom) (hqp : IsFinite B S hS (p ≫ q).hom)
    {C : D B S hS V}
    (hC : DbCohSupported V (Set.range (ptsMap p)) C) (j : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS T.1 T.2) j).obj
        ((push q).obj C) ≅
      (modulePushforward B S hS q).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) j).obj C)) := by
  sorry

/-- **Lemma 4.3** (`lem:finite_support_exact`), the vanishing of the direct image.  Let `q : V ⟶ T`
be a proper morphism of Noetherian algebraic spaces and `p : W ⟶ V` a closed immersion with `p ≫ q`
finite.  A coherent module `M` on `V` supported on `|W|` is zero if and only if `q_* M` is zero.

Source statement: Let $q\colon V\to T$ be a proper morphism of Noetherian algebraic spaces.  Suppose
$p\colon W\to V$ is a closed immersion such that $q \circ p$ is finite.  Then [...] if $M$ is a
coherent sheaf on $V$ supported on $|W|$, then $q_{\ast}M=0$ if, and only if, $M=0$. -/
theorem lem_finite_support_exact_vanishing (hT : IsNoetherianSpace hZ T) (hq : IsProperHom q)
    (hp : IsClosedImmersion B S hS p.hom) (hqp : IsFinite B S hS (p ≫ q).hom)
    {M : Space.Modules.{u, u} B S hS V.1 V.2}
    (hM : IsCoherent B S hS V.1 V.2 M)
    (hMp : supportOfSheaf B S hS V.1 ((SheafOfModules.toSheaf _).obj M) ⊆ Set.range (ptsMap p)) :
    IsZero ((modulePushforward B S hS q).obj M) ↔ IsZero M := by
  sorry

/-- **Lemma 4.3** (`lem:finite_support_exact`), the top degree.  Let `q : V ⟶ T` be a proper
morphism of Noetherian algebraic spaces and `p : W ⟶ V` a closed immersion with `p ≫ q` finite.  For
`C` in `Dᵇ_coh(V)` supported on `|W|`, `sup(Rq_* C) = sup(C)`.

Source statement: Let $q\colon V\to T$ be a proper morphism of Noetherian algebraic spaces.  Suppose
$p\colon W\to V$ is a closed immersion such that $q \circ p$ is finite.  Then [...] for every
nonzero $C\in D^b_{\operatorname{coh},|p|(|W|)}(V)$, $\operatorname{sup}(\mathbf{R}q_{\ast}C) =
\operatorname{sup}(C)$.

For `C = 0` both sides are the value of `DerivedCategory.sup` at zero. -/
theorem lem_finite_support_exact_supremum (hT : IsNoetherianSpace hZ T) (hq : IsProperHom q)
    (hp : IsClosedImmersion B S hS p.hom) (hqp : IsFinite B S hS (p ≫ q).hom)
    {C : D B S hS V}
    (hC : DbCohSupported V (Set.range (ptsMap p)) C) : ((push q).obj C).sup = C.sup := by
  sorry

/-! ### Section 5: depth at closed points -/

/-- **Lemma 5.1** (`lem:point_tensor_comparison`).  Let $f_i \colon Y_i \to \operatorname{Spec}(k)$
be proper morphisms of algebraic spaces with `k` a field,
$E \in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ relatively perfect over $Y_1$, `x` a closed point
of $Y_1$ and $P_x$ a perfect complex with $\operatorname{Supp}(P_x) = \{x\}$.  If `y` is in the
support of $\Phi_E(P_x)$, it is in the support of
$\Phi_E(P_x \otimes^{\mathbf L} f_1^!\mathcal{O}_{\operatorname{Spec}(k)})$, and
$$\operatorname{sup}_y(\Phi_E(P_x \otimes^{\mathbf L} f_1^!\mathcal{O}_{\operatorname{Spec}(k)}))
= \operatorname{sup}_y(\Phi_E(P_x)) +
\operatorname{sup}_x(f_1^!\mathcal{O}_{\operatorname{Spec}(k)}).$$

Source statement: Consider proper morphisms of algebraic spaces $f_i \colon Y_i \to
\operatorname{Spec}(k)$ where $k$ is a field. Let $x\in|Y_1|$ be a closed point, $y\in|Y_2|$, and
$E\in D^b_{\operatorname{coh}}(Y_1\times_k Y_2)$ be relatively perfect over $Y_1$. Choose
$P_x\in\operatorname{Perf}(Y_1)$ such that $\operatorname{Supp}(P_x)=\{x\}$. Assume
$y\in\operatorname{Supp}(\Phi_E(P_x))$. Then $y\in\operatorname{Supp}(\Phi_E(P_x\otimes^{\mathbf{L}}
f_1^!\mathcal{O}_{\operatorname{Spec}(k)}))$, and
$\operatorname{sup}_y(\Phi_E(P_x\otimes^{\mathbf{L}} f_1^!\mathcal{O}_{\operatorname{Spec}(k)}))
=\operatorname{sup}_y(\Phi_E(P_x))
+\operatorname{sup}_x(f_1^!\mathcal{O}_{\operatorname{Spec}(k)})$.

In the source, 2.4, $f^!$ for `f` proper is naturally isomorphic to the right adjoint of
$\mathbf{R}f_*\colon D_{\operatorname{qc}}(X)\to D_{\operatorname{qc}}(\operatorname{Spec}(k))$; the
statement is for any right adjoint `R`. -/
theorem lem_point_tensor_comparison (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {hqc : IsQuasiCompact B S hS f₁.hom} {hqs : IsQuasiSeparated B S hS f₁.hom}
    {R : (Dqc (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤
      (Dqc Y₁).FullSubcategory}
    (adj : pushQc f₁ hqc hqs ⊣ R) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hE₁ : IsRelPerfOverFst f₁ f₂ E) {x : Pts Y₁} (hx : IsClosedPt x) {y : Pts Y₂}
    {P : D B S hS Y₁} (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x})
    (hy : y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P)) :
    let ω := (R.obj (structureQcObj (FourierMukai.AlgebraicSpace.fieldSpace hS hk σ))).obj
    y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj (tensorObj P ω)) ∧
      supAt ((transformOver f₁ f₂ E).obj (tensorObj P ω)) y =
        supAt ((transformOver f₁ f₂ E).obj P) y + supAt ω x := by
  sorry

/-- **Theorem 5.2** (`thm:depth_correspondence`), the depth at a closed point of the support.  Let
$f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic spaces with `k` a field
and `E` in $D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ a kernel whose transform $\Phi_E$ is an
equivalence on $D^b_{\operatorname{coh}}$.  Let `P` be a perfect complex with support `{x}` for a
closed point `x` of `Y₁`.  Then $\operatorname{depth}_x(Y_1) = \operatorname{depth}_y(Y_2)$ for
every closed point `y` in the support of $\Phi_E(P)$.

Source statement: Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $k$-partners given by $E\in
D^b_{\operatorname{coh}}(Y_1\times_k  Y_2)$.  For any closed point $x\in|Y_1|$, pick
$P_x\in\operatorname{Perf}(Y_1)$ with $\operatorname{Supp}(P_x)=\{x\}$.  Then for every closed point
$y\in\operatorname{Supp}(\Phi_E(P_x))$, $\operatorname{depth}_x(Y_1)=\operatorname{depth}_y(Y_2)$.
Furthermore, for every closed point $x\in|Y_1|$, the support of $\Phi_E(P_x)$ contains a closed
point, every closed point of $Y_2$ lies in $\operatorname{Supp}(\Phi_E(P_x))$ for some closed point
$x\in|Y_1|$, and $\{\operatorname{depth}_x(Y_1):x\in |Y_1|\textrm{ closed}\}
=\{\operatorname{depth}_y(Y_2):y\in |Y_2|\textrm{ closed}\}$.

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem thm_depth_correspondence_depth_at_a_point_of_the_support (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E)
    {x : Pts Y₁}
    (hx : IsClosedPt x) {P : D B S hS Y₁} (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x}) {y : Pts Y₂}
    (hy : y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P)) (hyc : IsClosedPt y) :
    AlgebraicGeometry.Space.localRingDepth B S hS x = AlgebraicGeometry.Space.localRingDepth B S hS
      y := by
  sorry

/-- **Theorem 5.2** (`thm:depth_correspondence`), a closed point in the support.  Let `E` be the
kernel of Fourier–Mukai partners `Y₁` and `Y₂` proper over a field; the support of $\Phi_E(P)$
contains a closed point of `Y₂`.

Source statement: Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $k$-partners given by $E\in
D^b_{\operatorname{coh}}(Y_1\times_k  Y_2)$.  [...] For any closed point $x\in|Y_1|$, pick
$P_x\in\operatorname{Perf}(Y_1)$ with $\operatorname{Supp}(P_x)=\{x\}$.  [...] Furthermore, for
every closed point $x\in|Y_1|$, the support of $\Phi_E(P_x)$ contains a closed point.

The point `x` is closed, being the support of a perfect complex.

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem thm_depth_correspondence_a_closed_point_in_the_support (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E)
    {x : Pts Y₁}
    {P : D B S hS Y₁} (hP : Perf Y₁ P) (hPx : supp Y₁ P = {x}) :
    ∃ y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj P), IsClosedPt y := by
  sorry

/-- **Theorem 5.2** (`thm:depth_correspondence`), every closed point is reached.  Let `E` be the
kernel of Fourier–Mukai partners `Y₁` and `Y₂` proper over a field; let `P x` be a perfect complex
with support `{x}` for every closed point `x` of `Y₁`.  Then every closed point of `Y₂` lies in the
support of $\Phi_E(P_x)$ for some closed point `x` of `Y₁`.

Source statement: Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $k$-partners given by $E\in
D^b_{\operatorname{coh}}(Y_1\times_k  Y_2)$.  [...] For any closed point $x\in|Y_1|$, pick
$P_x\in\operatorname{Perf}(Y_1)$ with $\operatorname{Supp}(P_x)=\{x\}$.  [...] every closed point of
$Y_2$ lies in $\operatorname{Supp}(\Phi_E(P_x))$ for some closed point $x\in|Y_1|$.

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem thm_depth_correspondence_every_closed_point_is_reached (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E)
    (P : Pts Y₁ → D B S hS Y₁) (hP : ∀ x, IsClosedPt x → Perf Y₁ (P x))
    (hPx : ∀ x, IsClosedPt x → supp Y₁ (P x) = {x}) {y : Pts Y₂} (hy : IsClosedPt y) :
    ∃ x, IsClosedPt x ∧ y ∈ supp Y₂ ((transformOver f₁ f₂ E).obj (P x)) := by
  sorry

/-- **Theorem 5.2** (`thm:depth_correspondence`), the sets of depths.  Let `E` be the kernel of
Fourier–Mukai partners `Y₁` and `Y₂` proper over a field.  Then the depths of `Y₁` at its closed
points and the depths of `Y₂` at its closed points form the same set.

Source statement: Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field.  Suppose $Y_1$ and $Y_2$ are Fourier--Mukai $k$-partners given by $E\in
D^b_{\operatorname{coh}}(Y_1\times_k  Y_2)$.  [...] Furthermore, [...]
$\{\operatorname{depth}_x(Y_1):x\in |Y_1|\textrm{ closed}\} =\{\operatorname{depth}_y(Y_2):y\in
|Y_2|\textrm{ closed}\}$.

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem thm_depth_correspondence_the_sets_of_depths (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    {d | ∃ x : Pts Y₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
      {d | ∃ y : Pts Y₂, IsClosedPt y ∧ AlgebraicGeometry.Space.localRingDepth B S hS y = d} := by
  sorry

section Poincare

open CartesianMonoidalCategory FourierMukai.Examples
open scoped CategoryTheory.MonObj

variable (hS) (hk) (σ) (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A]

/-- **Example 5.3** (`exm:poincare`), the bundle.  Let `A` be an elliptic curve over a field `k`,
that is, an abelian variety with `dim A = 1`, and `o` its unit.  The Poincaré sheaf `𝒫` on `A ×_k A`
is invertible; it is normalized, that is, trivial on `{o} × A` and on `A × {o}`; and for a rational
point `a` its restriction to `{a} × A` is `t_a^*𝒪(o) ⊗ 𝒪(-o)`, for the translation `t_a` by `a`.

Source statement: Suppose $A$ is an elliptic curve over $k$. Identify $A$ with its dual abelian
variety via the principal polarization given by the origin. Denote by $\mathcal{P}$ the normalized
Poincaré bundle on $A\times_kA$.

The dual abelian variety does not occur: `𝒫` is given on `A ×_k A` directly, as
`m^*𝒪(o) ⊗ p₁^*𝒪(-o) ⊗ p₂^*𝒪(-o)`.  The principal polarization given by the origin sends `a` to
`t_a^*𝒪(o) ⊗ 𝒪(-o)`, so the last claim is the identification of `A` with its dual. -/
theorem exm_poincare_bundle (hA : topologicalKrullDim A.left = 1) :
    Stacks.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
        (Stacks.Groupoids.poincareSheaf A) ∧
      Stacks.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
        (Stacks.Groupoids.pullbackOver (lift (1 : A ⟶ A) (𝟙 A))
          (Stacks.Groupoids.poincareSheaf A)) ∧
      Stacks.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
        (Stacks.Groupoids.pullbackOver (lift (𝟙 A) (1 : A ⟶ A))
          (Stacks.Groupoids.poincareSheaf A)) ∧
      ∀ a : 𝟙_ (Over (Spec (.of k))) ⟶ A,
        Nonempty (Stacks.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
            (Stacks.Groupoids.poincareSheaf A) ≅
          Stacks.SheafOfModules.schemeTensor A.left
            (Stacks.Groupoids.pullbackOver (Stacks.Groupoids.translate a)
              (Stacks.Divisors.invertibleSheaf' (Stacks.Groupoids.unitIdeal A)))
            (Stacks.Divisors.negativeTwist' (Stacks.Groupoids.unitIdeal A))) := by
  sorry

/-- **Example 5.3** (`exm:poincare`), the equivalence: for an elliptic curve `A` over an
algebraically closed field, the transform `Φ_𝒫` maps `D^b_coh(A)` into itself and is an equivalence
there.

Source statement: Let $k$ be an algebraically closed field. Suppose $A$ is an elliptic curve over
$k$. [...] By [Mukai, 1981],
$\Phi_{\mathcal{P}}\colon D^b_{\operatorname{coh}}(A)\to D^b_{\operatorname{coh}}(A)$ is an
equivalence. -/
theorem exm_poincare_equivalence [IsAlgClosed k] (hA : topologicalKrullDim A.left = 1) :
    IsEquivalenceOn (DbCoh (schemeSpace (overObject hS hk σ A)))
      (DbCoh (schemeSpace (overObject hS hk σ A)))
      (transformOver (schemeSpaceMap (overHom hS hk σ A)) (schemeSpaceMap (overHom hS hk σ A))
        (poincareKernel hS hk σ A)) := by
  sorry

/-- **Example 5.3** (`exm:poincare`), regularity: an abelian variety over a field is regular, as an
algebraic space.

Source statement: Indeed, $A$ is regular. -/
theorem exm_poincare_regularity : IsRegularSpace (schemeSpace (overObject hS hk σ A)) := by
  sorry

/-- **Example 5.3** (`exm:poincare`), closed points: over an algebraically closed field the closed
points of `|A|` are the rational points `a : Spec k ⟶ A`.

Source statement: For a closed point $a\in A$ [...].

This is the dictionary between closed points and rational points that the following statements use:
they speak of a rational point `a` and of its point `spacePoint` of `|A|`. -/
theorem exm_poincare_closed_points [IsAlgClosed k]
    (p : Pts (schemeSpace (overObject hS hk σ A))) :
    IsClosedPt p ↔ ∃ a : 𝟙_ (Over (Spec (.of k))) ⟶ A, spacePoint hS hk σ a = p := by
  sorry

variable {A} (a : 𝟙_ (Over (Spec (.of k))) ⟶ A)

/-- **Example 5.3** (`exm:poincare`), the sheaf of a point: for a rational point `a` of an abelian
variety `A`, the sheaf `𝒪_a` is perfect and its support is `{a}`.

Source statement: For a closed point $a\in A$, the skyscraper sheaf $\mathcal{O}_a$ is perfect.
Indeed, [...] $\operatorname{Supp}(\mathcal{O}_a)=\{a\}$. -/
theorem exm_poincare_sheaf_of_a_point :
    Perf _ (pointSheaf hS hk σ a) ∧ supp _ (pointSheaf hS hk σ a) = {spacePoint hS hk σ a} := by
  sorry

/-- **Example 5.3** (`exm:poincare`), the transform of a point: `Φ_𝒫(𝒪_a)` is the restriction of `𝒫`
to `{a} × A ≅ A`, in degree zero, and this restriction is an invertible sheaf.

Source statement: Moreover, its transform $\Phi_{\mathcal{P}}(\mathcal{O}_a)$ is the restriction of
$\mathcal{P}$ to $\{a\}\times_kA\cong A$, which is an invertible sheaf.

The restriction is the inverse image under `(a, 1) : A ⟶ A ×_k A`. -/
theorem exm_poincare_transform_of_a_point [IsAlgClosed k] (hA : topologicalKrullDim A.left = 1) :
    Nonempty (((transformOver (schemeSpaceMap (overHom hS hk σ A))
      (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
        (pointSheaf hS hk σ a)) ≅
      representedModuleSingle (overObject hS hk σ A)
        (Stacks.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
          (Stacks.Groupoids.poincareSheaf A))) ∧
    Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf
      (Stacks.Groupoids.pullbackOver (lift (toUnit A ≫ a) (𝟙 A))
        (Stacks.Groupoids.poincareSheaf A)) := by
  sorry

/-- **Example 5.3** (`exm:poincare`), the support of the transform: `Supp(Φ_𝒫(𝒪_a)) = |A|`.

Source statement: In particular, $\operatorname{Supp}(\Phi_{\mathcal{P}}(\mathcal{O}_a))=|A|$. -/
theorem exm_poincare_support [IsAlgClosed k] (hA : topologicalKrullDim A.left = 1) :
    supp _ ((transformOver (schemeSpaceMap (overHom hS hk σ A))
      (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
        (pointSheaf hS hk σ a)) = Set.univ := by
  sorry

/-- **Example 5.3** (`exm:poincare`), the depth: every closed point of an elliptic curve has depth
one.

Source statement: Here every closed point of $A$ has depth $1$. -/
theorem exm_poincare_depth (hA : topologicalKrullDim A.left = 1)
    {p : Pts (schemeSpace (overObject hS hk σ A))} (hp : IsClosedPt p) :
    AlgebraicGeometry.Space.localRingDepth B S hS p = 1 := by
  sorry

/-- **Example 5.3** (`exm:poincare`), the conclusion: the support of the transform of the perfect
complex `𝒪_a`, whose support is the closed point `a`, contains infinitely many closed points.

Source statement: Thus, the support appearing in Theorem 5.2 need not be finite. -/
theorem exm_poincare_infinite_support [IsAlgClosed k] (hA : topologicalKrullDim A.left = 1) :
    {p | IsClosedPt p ∧ p ∈ supp _ ((transformOver (schemeSpaceMap (overHom hS hk σ A))
      (schemeSpaceMap (overHom hS hk σ A)) (poincareKernel hS hk σ A)).obj
        (pointSheaf hS hk σ a))}.Infinite := by
  sorry

end Poincare

/-! ### Section 6: dimension, components and Cohen–Macaulayness -/

/-- **Corollary 6.5** (`cor:dimension_invariance`): the Krull dimension is a Fourier–Mukai
invariant.

Source statement: "Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai partners given by some $E\in
D^b_{\operatorname{coh}}(Y_1\times_k Y_2)$. Then $\dim Y_1=\dim Y_2$."

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem cor_dimension_invariance (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    dimension B S hS Y₁.1 Y₁.2 = dimension B S hS Y₂.1 Y₂.2 := by
  sorry

/-- **Lemma 6.9** (`lem:connected_components`), (1): the connected components of a Noetherian
algebraic space.

Source statement: "Let $X$ be a Noetherian algebraic space. (1) $|X|$ has finitely many connected
components, and each of them is open and closed in $|X|$." -/
theorem lem_connected_components1 (hX : IsNoetherianSpace hZ X) :
    Finite (ConnectedComponents (Pts X)) ∧ ∀ x : Pts X, IsClopen (connectedComponent x) := by
  sorry

variable {X' : AlgebraicSpaces B S hS} {j : X' ⟶ X}

/-- **Lemma 6.9** (`lem:connected_components`), (2), first assertion: an open and closed subspace of
a Noetherian algebraic space is Noetherian.

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (2) Let $j\colon X' \to X$ be an
open immersion such that $|j|(|X'|)$ is closed in $|X|$. Then $X'$ is Noetherian [...]." -/
theorem lem_connected_components2_noetherian (hX : IsNoetherianSpace hZ X)
    (hj : IsOpenImmersion B S hS j.hom) (hc : IsClosed (Set.range (ptsMap j))) :
    IsNoetherianSpace hZ X' := by
  sorry

/-- **Lemma 6.9** (`lem:connected_components`), (2), second assertion: the counit.

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (2) Let $j\colon X' \to X$ be an
open immersion such that $|j|(|X'|)$ is closed in $|X|$. Then [...] the counit
$\mathbf{L}j^*\mathbf{R}j_*A \to A$ is an isomorphism for every $A \in D_{\mathrm{qc}}(X')$ [...]."

Here $X$ need not be Noetherian and $A$ is any object of $D(X')$. -/
theorem lem_connected_components2_counit (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) (A : D B S hS X') :
    IsIso ((pullPushAdj j).counit.app A) := by
  sorry

/-- **Lemma 6.9** (`lem:connected_components`), (2), third assertion: $\mathbf{R}j_*$ on
$D^b_{\mathrm{coh}}$.

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (2) Let $j\colon X' \to X$ be an
open immersion such that $|j|(|X'|)$ is closed in $|X|$. Then [...] $\mathbf{R}j_*$ restricts to a
fully faithful exact functor $D^b_{\mathrm{coh}}(X') \to D^b_{\mathrm{coh}}(X)$."

That $\mathbf{R}j_*$ takes $D^b_{\mathrm{coh}}(X')$ to $D^b_{\mathrm{coh}}(X)$ is part of the
conclusion; $X$ need not be Noetherian. -/
theorem lem_connected_components2_full_faithfulness (hj : IsOpenImmersion B S hS j.hom)
    (hc : IsClosed (Set.range (ptsMap j))) :
    ∃ h : ∀ A : (DbCoh X').FullSubcategory, DbCoh X ((push j).obj A.obj),
      ((DbCoh X).lift ((DbCoh X').ι ⋙ push j) h).Full ∧
        ((DbCoh X).lift ((DbCoh X').ι ⋙ push j) h).Faithful ∧
        ((DbCoh X).lift ((DbCoh X').ι ⋙ push j) h).IsTriangulated := by
  sorry

/-- **Lemma 6.9** (`lem:connected_components`), (3): the orthogonal decomposition given by the
connected components.

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (3) For each connected component
of $|X|$, consider the essential image of the functor in (2) associated to the corresponding open
subspace of $X$. These essential images form an orthogonal decomposition of
$D^b_{\mathrm{coh}}(X)$."

The open subspaces of the connected components are given by open immersions `j c` whose images they
are, and the essential image of $\mathbf{R}(j_c)_*$ by its objects.  That there are finitely many
components is part of the conclusion. -/
theorem lem_connected_components3 (hX : IsNoetherianSpace hZ X)
    {C : ConnectedComponents (Pts X) → AlgebraicSpaces B S hS} (j : ∀ c, C c ⟶ X)
    (hj : ∀ c, IsOpenImmersion B S hS (j c).hom)
    (hr : ∀ c, Set.range (ptsMap (j c)) = ConnectedComponents.mk ⁻¹' {c}) :
    ∃ _ : Finite (ConnectedComponents (Pts X)),
      ObjectProperty.IsOrthogonalDecomposition fun c (E : (DbCoh X).FullSubcategory) ↦
        ∃ A, DbCoh (C c) A ∧ Nonempty (E.obj ≅ (push (j c)).obj A) := by
  sorry

/-- **Lemma 6.9** (`lem:connected_components`), (4).

Source statement: "Let $X$ be a Noetherian algebraic space. [...] (4) If $|X|$ is nonempty and
connected, then $D^b_{\mathrm{coh}}(X)$ is indecomposable." -/
theorem lem_connected_components4 (hX : IsNoetherianSpace hZ X)
    (hc : ConnectedPoints B S hS X.1) : IsIndecomposable (DbCoh X).FullSubcategory := by
  sorry

/-- **Lemma 6.10** (`lem:transform_restriction`): the restriction of an integral transform to open
and closed subspaces.

Source statement: "Let $f_i\colon Y_i\to\operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Suppose that $j_C\colon C\to Y_1$ and $j_D\colon D\to Y_2$ are open
immersions such that $|j_C|(|C|)$ and $|j_D|(|D|)$ are closed. Then $C$ and $D$ are proper over $k$.
Moreover, for every $E\in D_{\operatorname{qc}}(Y_1\times_kY_2)$ and $A\in
D^b_{\operatorname{coh}}(C)$, there exists a natural isomorphism
$\mathbf{L}(j_D)^\ast\Phi_E(\mathbf{R}(j_C)_\ast A) \cong\Phi_{\mathbf{L}(j_C\times_k j_D)^\ast
E}(A)$, where the right-hand side is the integral transform with kernel $\mathbf{L}(j_C\times_k
j_D)^\ast E\in D_{\operatorname{qc}}(C\times_kD)$."

The isomorphism is natural in $A \in D_{\mathrm{qc}}(C)$. -/
theorem lem_transform_restriction (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {C D' : AlgebraicSpaces B S hS} {j₁ : C ⟶ Y₁} {j₂ : D' ⟶ Y₂}
    (hj₁ : IsOpenImmersion B S hS j₁.hom) (hj₂ : IsOpenImmersion B S hS j₂.hom)
    (hc₁ : IsClosed (Set.range (ptsMap j₁))) (hc₂ : IsClosed (Set.range (ptsMap j₂))) :
    let j := pullback.map (j₁ ≫ f₁) (j₂ ≫ f₂) f₁ f₂ j₁ j₂ (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)
    IsProperHom (j₁ ≫ f₁) ∧ IsProperHom (j₂ ≫ f₂) ∧ ∀ E : D B S hS (pullback f₁ f₂), Dqc _ E →
      Dqc _ ((pull j).obj E) ∧
      Nonempty ((Dqc C).ι ⋙ push j₁ ⋙ transformOver f₁ f₂ E ⋙ pull j₂ ≅
        (Dqc C).ι ⋙ transformOver (j₁ ≫ f₁) (j₂ ≫ f₂) ((pull j).obj E)) := by
  sorry

/-- **Corollary 6.11** (`cor:components_categorical`): an exact equivalence of the categories
$D^b_{\mathrm{coh}}$ matches the connected components.

Source statement: "Let $X_1$ and $X_2$ be Noetherian algebraic spaces and let $F\colon
D^b_{\operatorname{coh}}(X_1)\to D^b_{\operatorname{coh}}(X_2)$ be an exact equivalence. Then there
exists a unique bijection between the connected components of $|X_1|$ and those of $|X_2|$ such
that, for matched components $X_1^\prime$ and $X_2^\prime$, the equivalence $F$ restricts, under the
identifications of Lemma 6.9 (3), to an equivalence $D^b_{\operatorname{coh}}(X_1^\prime)\to
D^b_{\operatorname{coh}}(X_2^\prime)$."

The open subspaces of the connected components are given by open immersions `j c` whose images they
are, and the essential image of $\mathbf{R}(j_c)_*$ by its objects. -/
theorem cor_components_categorical {X₁ X₂ : AlgebraicSpaces B S hS}
    (hX₁ : IsNoetherianSpace hZ X₁) (hX₂ : IsNoetherianSpace hZ X₂)
    {C₁ : ConnectedComponents (Pts X₁) → AlgebraicSpaces B S hS} (j₁ : ∀ c, C₁ c ⟶ X₁)
    (hj₁ : ∀ c, IsOpenImmersion B S hS (j₁ c).hom)
    (hr₁ : ∀ c, Set.range (ptsMap (j₁ c)) = ConnectedComponents.mk ⁻¹' {c})
    {C₂ : ConnectedComponents (Pts X₂) → AlgebraicSpaces B S hS} (j₂ : ∀ c, C₂ c ⟶ X₂)
    (hj₂ : ∀ c, IsOpenImmersion B S hS (j₂ c).hom)
    (hr₂ : ∀ c, Set.range (ptsMap (j₂ c)) = ConnectedComponents.mk ⁻¹' {c})
    (F : (DbCoh X₁).FullSubcategory ⥤ (DbCoh X₂).FullSubcategory) [F.CommShift ℤ]
    [F.IsTriangulated] [F.IsEquivalence] :
    ∃! e : ConnectedComponents (Pts X₁) ≃ ConnectedComponents (Pts X₂),
      ∀ c, IsEquivalenceOn
        (fun E ↦ ∃ A, DbCoh (C₁ c) A ∧ Nonempty (E.obj ≅ (push (j₁ c)).obj A))
        (fun E ↦ ∃ A, DbCoh (C₂ (e c)) A ∧ Nonempty (E.obj ≅ (push (j₂ (e c))).obj A)) F := by
  sorry

/-- **Proposition 6.12** (`prop:connected_components`): the connected components of Fourier–Mukai
partners.

Source statement: "Let $f_i\colon Y_i\to\operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai partners given by $E\in
D^b_{\operatorname{coh}}(Y_1\times_kY_2)$. Then there exists a bijection between the connected
components of $|Y_1|$ and those of $|Y_2|$ with the following property: If $j_C\colon C\to Y_1$ and
$j_D\colon D\to Y_2$ are the open immersions of the open subspaces corresponding to matched
connected components, then $C$ and $D$ are proper over $k$, they are Fourier–Mukai partners given by
$\mathbf{L}(j_C\times_k j_D)^\ast E$, and $\dim C=\dim D$,
$\{\operatorname{depth}_c(C):c\in|C|\textrm{ closed}\} =\{\operatorname{depth}_d(D):d\in|D|\textrm{
closed}\}$."

A connected component is given by any open immersion whose image it is.

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem prop_connected_components (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    ∃ e : ConnectedComponents (Pts Y₁) ≃ ConnectedComponents (Pts Y₂),
      ∀ (c : ConnectedComponents (Pts Y₁)) {C D' : AlgebraicSpaces B S hS} (j₁ : C ⟶ Y₁)
        (j₂ : D' ⟶ Y₂), IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
          IsProperHom (j₁ ≫ f₁) ∧ IsProperHom (j₂ ≫ f₂) ∧
          FourierMukai.Invariance.IsFourierMukaiKernel (j₁ ≫ f₁) (j₂ ≫ f₂)
            ((pull (pullback.map (j₁ ≫ f₁) (j₂ ≫ f₂) f₁ f₂ j₁ j₂ (𝟙 _)
              (Category.comp_id _) (Category.comp_id _))).obj E) ∧
          dimension B S hS C.1 C.2 = dimension B S hS D'.1 D'.2 ∧
          {d | ∃ x : Pts C, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
            {d | ∃ x : Pts D', IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x =
              d} := by
  sorry

/-- **Proposition 6.15** (`prop:cm_invariance`), first claim: being Cohen–Macaulay is a
Fourier–Mukai invariant.

Source statement: "Let $f_i\colon Y_i\to\operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai partners given by some $E\in
D^b_{\operatorname{coh}}(Y_1\times_k Y_2)$. Then $Y_1$ is Cohen–Macaulay if, and only if, $Y_2$ is
Cohen–Macaulay."

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem prop_cm_invariance_cohen_macaulay (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ↔ FourierMukai.AlgebraicSpace.IsCohenMacaulay
      Y₂ := by
  sorry

/-- **Proposition 6.15** (`prop:cm_invariance`), second claim: being Cohen–Macaulay and
equidimensional is a Fourier–Mukai invariant.

Source statement: "Let $f_i\colon Y_i\to\operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai partners given by some $E\in
D^b_{\operatorname{coh}}(Y_1\times_k Y_2)$. [...] Moreover, $Y_1$ is Cohen–Macaulay and
equidimensional if, and only if, $Y_2$ is such."

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem prop_cm_invariance_equidimensional (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)}
    (hE : FourierMukai.Invariance.IsFourierMukaiKernel f₁ f₂ E) :
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ∧ IsEquidimensional Y₁) ↔
      (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₂ ∧ IsEquidimensional Y₂) := by
  sorry

/-! ### Section 1: the main theorem and the relative case -/

/-- **Theorem 1.2** (`introthm:main`): invariants of proper algebraic spaces over a field under
Fourier–Mukai partnership.

Source statement: "Let $Y_1$ and $Y_2$ be proper algebraic spaces over a field $k$ which are
Fourier–Mukai partners. Then $\dim Y_1=\dim Y_2$. Moreover, there exists a bijection between the
connected components of $|Y_1|$ and $|Y_2|$ such that corresponding components are Fourier–Mukai
partners, have the same Krull dimension, and have the same set of depths at closed points.
Furthermore, $Y_1$ is Cohen–Macaulay if, and only if, $Y_2$ is Cohen–Macaulay. In fact, the same
holds for being Cohen–Macaulay and equidimensional."

A connected component is given by any open immersion whose image it is.

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem introthm_main (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : IsFourierMukaiKernel f₁ f₂ E) :
    dimension B S hS Y₁.1 Y₁.2 = dimension B S hS Y₂.1 Y₂.2 ∧
    (∃ e : ConnectedComponents (Pts Y₁) ≃ ConnectedComponents (Pts Y₂),
      ∀ (c : ConnectedComponents (Pts Y₁)) {C₁ C₂ : AlgebraicSpaces B S hS} (j₁ : C₁ ⟶ Y₁)
        (j₂ : C₂ ⟶ Y₂), IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
        (∃ F, IsFourierMukaiKernel (j₁ ≫ f₁) (j₂ ≫ f₂) F) ∧
        dimension B S hS C₁.1 C₁.2 = dimension B S hS C₂.1 C₂.2 ∧
        {d | ∃ x : Pts C₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
          {d | ∃ x : Pts C₂, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d}) ∧
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ↔ FourierMukai.AlgebraicSpace.IsCohenMacaulay
      Y₂) ∧
    ((FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₁ ∧ IsEquidimensional Y₁) ↔
      (FourierMukai.AlgebraicSpace.IsCohenMacaulay Y₂ ∧ IsEquidimensional Y₂)) := by
  sorry

/-- **Corollary 1.3** (`cor:intro_projective`): the conclusions of `introthm_main` for
projective schemes over a field `k` with an exact `k`-linear equivalence
`D^b_coh(X₁) ⥤ D^b_coh(X₂)`.

Source statement: "Let $Y_1$ and $Y_2$ be projective schemes over a field $k$. Suppose there exists
an exact $k$-linear equivalence $D^b_{\operatorname{coh}}(Y_1)\to D^b_{\operatorname{coh}}(Y_2)$.
Then the conclusions of Theorem 1.2 hold for $Y_1$ and $Y_2$. In particular, $\dim Y_1=\dim Y_2$."

The schemes are objects of a big fppf site, which can be chosen to contain two given schemes
(`AlgebraicGeometry.BigFppfSite.exists_containing`), and the conclusions are those for the algebraic
spaces they represent. -/
theorem cor_intro_projective {X₁ X₂ : BigFppfOver B S hS}
    (p₁ : X₁ ⟶ FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
    (p₂ : X₂ ⟶ FourierMukai.AlgebraicSpace.fieldObject hS hk σ)
    (hp₁ : IsProjective ((BigFppfOver.toScheme B S hS).map p₁))
    (hp₂ : IsProjective ((BigFppfOver.toScheme B S hS).map p₂))
    (Φ : BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj X₁) ⥤
      BoundedCoherentDerived ((BigFppfOver.toScheme B S hS).obj X₂))
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k ((BigFppfOver.toScheme B S hS).map p₁)
      letI := modulesLinearOverField k ((BigFppfOver.toScheme B S hS).map p₂)
      Φ.Linear k) :
    dimension B S hS (schemeSpace X₁).1 (schemeSpace X₁).2 =
      dimension B S hS (schemeSpace X₂).1 (schemeSpace X₂).2 ∧
    (∃ e : ConnectedComponents (Pts (schemeSpace X₁)) ≃ ConnectedComponents (Pts (schemeSpace X₂)),
      ∀ (c : ConnectedComponents (Pts (schemeSpace X₁))) {C₁ C₂ : AlgebraicSpaces B S hS}
        (j₁ : C₁ ⟶ schemeSpace X₁) (j₂ : C₂ ⟶ schemeSpace X₂),
        IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
        (∃ F, IsFourierMukaiKernel (j₁ ≫ schemeSpaceMap p₁) (j₂ ≫ schemeSpaceMap p₂) F) ∧
        dimension B S hS C₁.1 C₁.2 = dimension B S hS C₂.1 C₂.2 ∧
        {d | ∃ x : Pts C₁, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
          {d | ∃ x : Pts C₂, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d}) ∧
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₁) ↔
      FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₂)) ∧
    ((FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₁) ∧ IsEquidimensional
      (schemeSpace X₁)) ↔
      (FourierMukai.AlgebraicSpace.IsCohenMacaulay (schemeSpace X₂) ∧ IsEquidimensional
        (schemeSpace X₂))) := by
  sorry

variable {S' Z₁ Z₂ : AlgebraicSpaces B S hS} {g₁ : Z₁ ⟶ S'} {g₂ : Z₂ ⟶ S'}

/-- **Corollary 1.4** (`cor:intro_relative`), (1): the fibres of Fourier–Mukai partners have the
same Krull dimension.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose $f_i\colon Y_i\to
S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai
$S$-partners. For every $s\in|S|$, write $(Y_i)_s=Y_i\times_S\operatorname{Spec}(\kappa(s))$. (1)
$\dim (Y_1)_s=\dim (Y_2)_s$ for every $s\in|S|$".

It holds for the fibres over every morphism from the spectrum of a field to $S$; the printed case is
the one of the residue field $\operatorname{Spec}(\kappa(s)) \to S$ of a point, which is
`FourierMukai.Openness.residueRepresentative`.

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem cor_intro_relative1 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (s : Representative S') :
    dimension B S hS (pullback g₁ s.hom).1 (pullback g₁ s.hom).2 =
      dimension B S hS (pullback g₂ s.hom).1 (pullback g₂ s.hom).2 := by
  sorry

/-- **Corollary 1.4** (`cor:intro_relative`), (2): the fibres of Fourier–Mukai partners are
Cohen–Macaulay, respectively Cohen–Macaulay and equidimensional, at the same time.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose $f_i\colon Y_i\to
S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai
$S$-partners. For every $s\in|S|$, write $(Y_i)_s=Y_i\times_S\operatorname{Spec}(\kappa(s))$. [...]
(2) $(Y_1)_s$ is Cohen–Macaulay if, and only if, $(Y_2)_s$ is Cohen–Macaulay; the same holds for
being Cohen–Macaulay and equidimensional".

It holds for the fibres over every morphism from the spectrum of a field to $S$; the printed case is
the one of the residue field $\operatorname{Spec}(\kappa(s)) \to S$ of a point, which is
`FourierMukai.Openness.residueRepresentative`.

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem cor_intro_relative2 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (s : Representative S') :
    (FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₁ s.hom) ↔
      FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₂ s.hom)) ∧
      ((FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₁ s.hom) ∧ IsEquidimensional
        (pullback g₁ s.hom)) ↔
        (FourierMukai.AlgebraicSpace.IsCohenMacaulay (pullback g₂ s.hom) ∧ IsEquidimensional
          (pullback g₂ s.hom))) := by
  sorry

/-- **Corollary 1.4** (`cor:intro_relative`), (3): Fourier–Mukai partners have relative dimension
$\leq d$ at the same time.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose $f_i\colon Y_i\to
S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai
$S$-partners. [...] (3) $f_1$ has relative dimension $\leq d$ if, and only if, $f_2$ has relative
dimension $\leq d$ (see [Stacks, Tag 04NH])."

Relative dimension $\leq d$ is AxiomMath's `AlgebraicGeometry.Space.HasRelativeDimensionLE` (Stacks,
Tag 06LR).

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem cor_intro_relative3 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E)
    (d : ℕ) :
    HasRelativeDimensionLE d B S hS g₁.hom ↔ HasRelativeDimensionLE d B S hS g₂.hom := by
  sorry

/-- **Corollary 1.4** (`cor:intro_relative`), (4): the Krull dimension of the total spaces of
Fourier–Mukai partners.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose $f_i\colon Y_i\to
S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai
$S$-partners. [...] (4) $\dim Y_1=\dim Y_2$".

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem cor_intro_relative4 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E) :
    dimension B S hS Z₁.1 Z₁.2 = dimension B S hS Z₂.1 Z₂.2 := by
  sorry

/-- **Corollary 1.4** (`cor:intro_relative`), (5): Cohen–Macaulayness of the total spaces of
Fourier–Mukai partners.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose $f_i\colon Y_i\to
S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai
$S$-partners. [...] (5) $Y_1$ is Cohen–Macaulay if, and only if, $Y_2$ is Cohen–Macaulay."

Being Fourier–Mukai partners given by `E` is `IsFourierMukaiKernel`. -/
theorem cor_intro_relative5 (hS' : IsNoetherianSpace hZ S') (hg₁ : IsProperHom g₁)
    (hg₁' : IsFlatHom g₁) (hg₂ : IsProperHom g₂) (hg₂' : IsFlatHom g₂)
    {E : D B S hS (pullback g₁ g₂)} (hE : FourierMukai.Invariance.IsFourierMukaiKernel g₁ g₂ E) :
    FourierMukai.AlgebraicSpace.IsCohenMacaulay Z₁ ↔ FourierMukai.AlgebraicSpace.IsCohenMacaulay
      Z₂ := by
  sorry

end

end Lan26k
