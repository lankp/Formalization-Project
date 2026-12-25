/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.Defs
import FourierMukai.ForMathlib.CategoryTheory.Linear.ExtGrowth.Defs
import FourierMukai.ForMathlib.Order.PolynomialGrowth.Defs
import FourierMukai.ForMathlib.RingTheory.LocalRing.BettiNumber.Defs
import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
import StacksFrontier.AlgebraicGeometry.DerivedGlobalSections
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.BoundedCoherentTriangulated
import StacksFrontier.AlgebraicGeometry.Duality.ExtensionZeroCoherent.DeligneSystemHom
import StacksFrontier.AlgebraicGeometry.UnboundedDerivedDirectImage.QuasiCoherence
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyLinear
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.ExtSheaves

/-!
# The numbered results of [Lan26l] proved in the third tier

Each numbered result of [Lan26l] whose tagged declaration needs the modules of `FourierMukaiFull`,
stated against the vocabulary of the `Defs.lean` files it imports and proved by `sorry`: the
challenge of Lake's comparator `comparator/Full/Lan26l.json`, whose solution is
`FourierMukaiTest/Comparator/Full/Lan26l.lean`.  A theorem is named after the label of its result.
The results not stated are listed, with the reason, in `Preprints/Lan26l.todo`.

## Implementation notes

$D^b_{\mathrm{coh}}(X)$ is AxiomMath's `AlgebraicGeometry.boundedCoherentDerived`, as a category
`AlgebraicGeometry.BoundedCoherentDerived`, with the `k`-linear structure induced by
`AlgebraicGeometry.modulesLinearOverField`.  An exact functor is one with
`CategoryTheory.Functor.CommShift` and `CategoryTheory.Functor.IsTriangulated`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*.
-/

namespace Lan26l

section

open CategoryTheory AlgebraicGeometry Filter Asymptotics

universe u

attribute [local instance 10000] HasDerivedCategory.standard
-- AxiomMath has several proofs of these properties of sheaves of modules; one is chosen here, so
-- that the statements are the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000] Stacks.SheafOfModules.coefficientSheafification
  Stacks.SheafOfModules.coefficientLocallyBijective
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.hasMapBifunctor_sheafTensor

variable (k : Type u) [Field k]

variable {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁]
  [IsProper f₂]

/-- **Theorem 1.2** (`thm:lci`): for proper schemes `Y₁`, `Y₂` over a field `k` and an exact
`k`-linear equivalence $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$, `Y₁` is a local
complete intersection if and only if `Y₂` is.

Source statement: Let $k$ be a field.  Consider proper $k$-schemes $Y_1$ and $Y_2$.  Suppose there
exists an exact $k$-linear equivalence $D^b_{\operatorname{coh}}(Y_1)\to
D^b_{\operatorname{coh}}(Y_2)$.  Then $Y_1$ is a local complete intersection if, and only if, $Y_2$
is such. -/
theorem thm_lci (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂) [Φ.CommShift ℤ]
    [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection := by
  sorry

/-- **Proposition 1.3** (`prop:criterion`): for a proper scheme `X` over a field `k`, the following
are equivalent: `X` is a local complete intersection; for every `E` in $D^b_{\mathrm{coh}}(X)$ the
sequence $\dim_k \operatorname{Hom}(E, E[n])$, $n \geq 0$, has polynomial growth; the same holds
for $E = \mathbf{R}(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, for every closed point `x`.

Source statement: Let $X$ be a proper scheme over a field $k$.  The following are equivalent.
(1) $X$ is a local complete intersection.  (2) For every $E\in D^b_{\operatorname{coh}}(X)$, the
sequence $\{\dim_k\operatorname{Hom}(E,E[n])\}_{n\geq 0}$ has polynomial growth.  (3) For every
closed point $x\in X$, with closed immersion $i_x\colon \operatorname{Spec}(\kappa(x))\to X$, the
sequence $\dim_k\operatorname{Hom}(\mathbf{R}(i_x)_\ast\mathcal{O}_{\operatorname{Spec}(\kappa(x))},
\mathbf{R}(i_x)_\ast\mathcal{O}_{\operatorname{Spec}(\kappa(x))}[n])$ indexed by $n\geq 0$ has
polynomial growth.

Polynomial growth of the dimensions contains that the vector spaces are finite-dimensional. -/
theorem prop_criterion {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f
    letI := modulesLinearOverField k f
    List.TFAE [X.IsLocalCompleteIntersection,
      ∀ E : DerivedCategory X.Modules, boundedCoherentDerived X E → HasPolynomialExtGrowth k E E,
      ∀ x : X, IsClosed {x} →
        HasPolynomialExtGrowth k (FourierMukai.CompleteIntersection.skyscraperObj X x)
          (FourierMukai.CompleteIntersection.skyscraperObj X x)] := by
  sorry

/-- **Corollary 1.4** (`cor:lci_visitor`): for proper schemes `Y₁`, `Y₂` over a field `k` and an
exact fully faithful `k`-linear functor $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$, if
`Y₂` is a local complete intersection, then so is `Y₁`.

Source statement: Let $k$ be a field.  Consider proper $k$-schemes $Y_1$ and $Y_2$.  Suppose there
exists an exact fully faithful $k$-linear functor $D^b_{\operatorname{coh}}(Y_1)\to
D^b_{\operatorname{coh}}(Y_2)$.  If $Y_2$ is a local complete intersection, then so is $Y_1$. -/
theorem cor_lci_visitor (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂)
    [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.Full] [Φ.Faithful]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
      Y₂.IsLocalCompleteIntersection) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    Y₁.IsLocalCompleteIntersection := by
  sorry

/-- **Corollary 1.5** (`cor:syntomic`): for proper flat morphisms `f₁`, `f₂` to a Noetherian scheme
`S` that are Fourier–Mukai `S`-partners, `f₁` is syntomic if and only if `f₂` is.

Source statement: Let $S$ be a Noetherian scheme.  Consider proper flat morphisms
$f_i\colon Y_i \to S$ of schemes which are Fourier--Mukai $S$-partners.  Then $f_1$ is syntomic if,
and only if, $f_2$ is such. -/
theorem cor_syntomic {S Y₁ Y₂ : Scheme.{u}} [IsNoetherian S] (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
    [IsProper f₁] [Flat f₁] [IsProper f₂] [Flat f₂]
    (h : FourierMukai.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    Syntomic f₁ ↔ Syntomic f₂ := by
  sorry

/-- **Lemma 2.1** (`lem:gulliksen`): a Noetherian local ring is a complete intersection if and only
if the Betti numbers of its residue field have polynomial growth.

Source statement: A Noetherian local ring $R$ with residue field $\kappa$ is a complete
intersection if, and only if, the Betti numbers of $\kappa$ over $R$ have polynomial growth. -/
theorem lem_gulliksen (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    LocalCompleteIntersection.IsCompleteIntersectionRing R ↔
      HasPolynomialGrowth (IsLocalRing.bettiNumber R (IsLocalRing.ResidueField R)) := by
  sorry

/-- **Lemma 3.1** (`lem:skyscraper`), the isomorphism: for a scheme `X` of finite type over a field
`k`, a closed point `x` and $S = \mathbf{R}(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$,
there is a `k`-linear isomorphism between $\operatorname{Hom}(S, S[n])$ and
$\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$, the morphisms
$\kappa(x) \to \kappa(x)[n]$ of $D(\mathcal{O}_{X,x})$, for every integer `n`.

Source statement: Let $k$ be a field.  Suppose $X$ is a finitely presented $k$-scheme.  Choose a
closed point $x\in |X|$ with corresponding closed immersion $i_x\colon
\operatorname{Spec}(\kappa(x))\to X$.  For every $n\in\mathbb{Z}$, there exists a natural
isomorphism $\operatorname{Hom}(\mathbf{R}(i_x)_\ast\mathcal{O}_{\operatorname{Spec}(\kappa(x))},
\mathbf{R}(i_x)_\ast\mathcal{O}_{\operatorname{Spec}(\kappa(x))}[n]) \cong
\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x),\kappa(x))$ where the right-hand side is computed
in $D(\mathcal{O}_{X,x})$. -/
theorem lem_skyscraper_isomorphism {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X)) (n : ℤ) :
    letI := modulesLinearOverField k f
    letI := Module.compHom
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)
      (Scheme.stalkStructureMap k f x)
    Nonempty ((FourierMukai.CompleteIntersection.skyscraperObj X x ⟶
        (FourierMukai.CompleteIntersection.skyscraperObj X x)⟦n⟧) ≃ₗ[k]
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)) := by
  sorry

/-- **Lemma 3.1** (`lem:skyscraper`), the dimension: in the situation of
`lem_skyscraper_isomorphism`, for every `n ≥ 0` the `k`-vector space $\operatorname{Hom}(S, S[n])$
is finite-dimensional, of dimension $[\kappa(x) : k]$ times the `n`-th Betti number of $\kappa(x)$
over $\mathcal{O}_{X,x}$.

Source statement: In particular, for every $n\geq 0$, the $k$-dimension of the left-hand side is
$[\kappa(x):k]$ times the $n$-th Betti number of $\kappa(x)$ over $\mathcal{O}_{X,x}$. -/
theorem lem_skyscraper_dimension {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X)) (n : ℕ) :
    letI := modulesLinearOverField k f
    letI := Scheme.residueFieldAlgebraOfStalkStructureMap k f x
    Module.Finite k (FourierMukai.CompleteIntersection.skyscraperObj X x ⟶
        (FourierMukai.CompleteIntersection.skyscraperObj X x)⟦(n : ℤ)⟧) ∧
      Module.finrank k (FourierMukai.CompleteIntersection.skyscraperObj X x ⟶
          (FourierMukai.CompleteIntersection.skyscraperObj X x)⟦(n : ℤ)⟧) =
        Module.finrank k (X.residueField x) *
          IsLocalRing.bettiNumber (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x)) n := by
  sorry

/-- **Lemma 5.2** (`lem:global_hoch`), the first claim: for a proper scheme `X` over a field `k`
with diagonal $\Delta$, the module
$\mathcal{V} = \Delta^*\mathcal{E}xt^2(\mathbf{R}\Delta_*\mathcal{O}_X,
\mathbf{R}\Delta_*\mathcal{O}_X)$ is coherent, the adjunction morphism from this Ext sheaf to
$\Delta_*\mathcal{V}$ is an isomorphism, and $\mathbf{R}\Delta_*\mathcal{V}$ is isomorphic to the
Ext sheaf in degree zero.

Source statement: Let $X$ be a proper $k$-scheme.  Denote by $\Delta\colon X\to X\times_k X$ the
diagonal.  There exists a coherent $\mathcal{O}_X$-module $\mathcal{V}$ together with a canonical
isomorphism $\mathbf{R}\Delta_\ast\mathcal{V} \cong\operatorname{\mathcal{E}\! \mathit{xt}}^2
(\mathbf{R}\Delta_\ast\mathcal{O}_X,\mathbf{R}\Delta_\ast\mathcal{O}_X)$. -/
theorem lem_global_hoch_coherent_module {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    (FourierMukai.CompleteIntersection.hochschildSheaf f).IsCoherent ∧
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (Limits.pullback.diagonal f)).unit.app
      (Stacks.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
        (FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf
          (Limits.pullback.diagonal f))
        (FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf
          (Limits.pullback.diagonal f)) 2)) ∧
    Nonempty ((derivedPushforwardModules (Limits.pullback.diagonal f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (FourierMukai.CompleteIntersection.hochschildSheaf f)) ≅
      (DerivedCategory.singleFunctor (Limits.pullback f f).Modules 0).obj
        (Stacks.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
          (FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf
            (Limits.pullback.diagonal f))
          (FourierMukai.CompleteIntersection.derivedPushforwardStructureSheaf
            (Limits.pullback.diagonal f)) 2)) := by
  sorry

/-- **Lemma 5.4** (`lem:proper_field_estimates_cohomology`): for a proper scheme `X` over a field
`k`, an invertible module `L` and `E` in $D^b_{\mathrm{coh}}(X)$ with
$\dim\operatorname{Supp}(E) \leq d$, the dimension of $H^i(X, E \otimes^{\mathbf{L}} L^{\otimes
m})$ is $O(m^d)$ as $m \to \infty$, for every integer `i`.

Source statement: Consider a proper $k$-scheme $X$.  Suppose $\mathcal{L}$ is an invertible
$\mathcal{O}_X$-module and $E\in D^b_{\operatorname{coh}}(X)$ satisfies
$\dim\operatorname{Supp}(E)\leq d$ for some integer $d\geq 0$.  Then, for every $i\in\mathbb{Z}$,
$\dim_k H^i(X,E\otimes_{\mathcal{O}_X}^{\mathbf{L}}\mathcal{L}^{\otimes m}) =O(m^d)$ as
$m\to\infty$. -/
theorem lem_proper_field_estimates_cohomology {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (d : ℕ)
    (E : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hd : topologicalKrullDim (Scheme.Modules.derivedSupp E) ≤ (d : WithBot ℕ∞)) (i : ℤ) :
    (fun m : ℕ ↦ (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver f).obj
        (((Stacks.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (Stacks.Ample.tensorPowModule X L m))))) : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ d := by
  sorry

/-- **Theorem 5.5** (`thm:global_growth`): for a proper scheme `X` over a field `k` and `E`, `F` in
$D^b_{\mathrm{coh}}(X)$ such that $\mathcal{O}_{X,x}$ is a complete intersection for every closed
point `x` of $\operatorname{Supp}(E)$, the dimensions of $\operatorname{Hom}(E, F[n])$, $n \geq 0$,
have polynomial growth.

Source statement: Let $X$ be a proper scheme over $k$.  Choose
$E,F\in D^b_{\operatorname{coh}}(X)$.  Suppose that $\mathcal{O}_{X,x}$ is a complete intersection
for every closed point $x$ of $\operatorname{Supp}(E)$.  Then
$\{\dim_k\operatorname{Hom}(E,F[n])\}_{n\geq 0}$ has polynomial growth.

Polynomial growth of the dimensions contains that the vector spaces are finite-dimensional. -/
theorem thm_global_growth {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (E F : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hF : boundedCoherentDerived X F)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f
      ∀ x ∈ Scheme.Modules.derivedSupp E, IsClosed {x} →
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)) :
    letI := modulesLinearOverField k f
    HasPolynomialExtGrowth k E F := by
  sorry

/-- **Remark 6.1** (`rmk:general`), the first sentence: for schemes `Y₁`, `Y₂` over a field `k`
which are Fourier–Mukai partners over `k`, there is a kernel whose integral transform induces an
exact `k`-linear equivalence $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$.

Source statement: If $Y_1$ and $Y_2$ are Fourier--Mukai partners over $k$, the corresponding
integral transform induces an exact $k$-linear equivalence on the bounded derived categories with
coherent cohomology. -/
theorem rmk_general_equivalence {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) (h : FourierMukai.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    ∃ E : DerivedCategory (Limits.pullback f₁ f₂).Modules, boundedCoherentDerived _ E ∧
      ∃ hE : ∀ M : BoundedCoherentDerived Y₁,
        boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj),
        (fourierMukaiOn f₁ f₂ E _ _ hE).IsTriangulated ∧
          (fourierMukaiOn f₁ f₂ E _ _ hE).IsEquivalence ∧
          (letI := modulesLinearOverField k f₁
           letI := modulesLinearOverField k f₂
           (fourierMukaiOn f₁ f₂ E _ _ hE).Linear k) := by
  sorry

/-- **Remark 6.1** (`rmk:general`), the second sentence: for proper schemes `Y₁`, `Y₂` over a field
`k` which are Fourier–Mukai partners over `k`, `Y₁` is a local complete intersection if and only if
`Y₂` is.

Source statement: If $Y_1$ and $Y_2$ are Fourier--Mukai partners over $k$, the corresponding
integral transform induces an exact $k$-linear equivalence on the bounded derived categories with
coherent cohomology.  Hence, Theorem 1.2 applies, answering Question 1.1 positively. -/
theorem rmk_general (h : FourierMukai.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection := by
  sorry

end

end Lan26l
