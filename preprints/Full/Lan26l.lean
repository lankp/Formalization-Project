/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalConnectingHom.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalAction.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChange.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SectionsRestriction.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtGradedModule.Defs
import SchemeTheory.Schemes.SectionsAlgebra.Defs
import TriangulatedCategories.Linear.ExtGrowth.Defs
import Preliminaries.CommutativeAlgebra.PolynomialGrowth.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumber.Defs
import Preliminaries.ModulesOnSites.DoubleDegrees.Defs
import SchemeTheory.Schemes.Modules.GradedModuleOfOperators.Defs
import Preliminaries.ModulesOnSites.Sheaf.GradedFiniteType
import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalarEquivalence
import Preliminaries.DerivedCategories.DerivedGlobalSections
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
import SchemeTheory.Varieties.EulerChar.CohomologyLinear
import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Preliminaries.SitesAndSheaves.CechComplex
import Preliminaries.Tags.StacksAttribute
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.SectionsOnASubsingletonSpace
import Preliminaries.CohomologyOfSheaves.InternalHom.ExtSheaves

/-!
# The numbered results of [Lan26l] proved in the third tier

Each numbered result of [Lan26l] whose tagged declaration needs the modules of
`DerivedCategoriesAndAlgebraicGeometryFull`,
stated against the vocabulary of the `Defs.lean` files it imports and proved by `sorry`: the
challenge of Lake's comparator `comparator/Full/Lan26l.json`, whose solution is
`test/Comparator/Full/Lan26l.lean`.  A theorem is named after the label of its result.
The results not stated are listed, with the reason, in `preprints/Lan26l.todo`.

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
attribute [local instance 10000] DCAG.SheafOfModules.coefficientSheafification
  DCAG.SheafOfModules.coefficientLocallyBijective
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
        HasPolynomialExtGrowth k (DCAG.CompleteIntersection.skyscraperObj X x)
          (DCAG.CompleteIntersection.skyscraperObj X x)] := by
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
    (h : DCAG.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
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
`k`, a closed point `x`, $S = \mathbf{R}(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ and an
integer `n`, the `k`-linear isomorphism between $\operatorname{Hom}(S, S[n])$ and
$\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$, the morphisms
$\kappa(x) \to \kappa(x)[n]$ of $D(\mathcal{O}_{X,x})$, which is given by passing to the stalk at
`x`.  Here $S_x \cong \kappa(x)$ comes from an isomorphism `σ` of `S` with the sheaf
$\mathcal{O} = (i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ in degree zero and the
isomorphism `ε` of $\mathcal{O}_x$ with $\kappa(x)$ which sends the germ of the section $1$ to $1$.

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
    let O : X.Modules := (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
      (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf)
    let T := DCAG.ModuleSkyscraper.modulesStalkFunctor X x
    ∃ (σ : DCAG.CompleteIntersection.skyscraperObj X x ≅
        (DerivedCategory.singleFunctor X.Modules 0).obj O)
      (ε : T.obj O ≅
        ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x)))
      (φ : (DCAG.CompleteIntersection.skyscraperObj X x ⟶
          (DCAG.CompleteIntersection.skyscraperObj X x)⟦n⟧) ≃ₗ[k]
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
            (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
          ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
            (ModuleCat.of (X.presheaf.stalk x)
              (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)),
      ε.hom (O.presheaf.germ ⊤ x trivial (1 : Γ(Spec (X.residueField x), ⊤))) = 1 ∧
      let e := T.mapDerivedCategory.mapIso σ ≪≫ (T.mapDerivedCategorySingleFunctor 0).app O ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso ε
      ∀ u, φ u = e.inv ≫ T.mapDerivedCategory.map u ≫
        (T.mapDerivedCategory.commShiftIso n).hom.app _ ≫ e.hom⟦n⟧' := by
  sorry

/-- **Lemma 3.1** (`lem:skyscraper`), the dimension: in the situation of
`lem_skyscraper_isomorphism`, for every `n ≥ 0` the `k`-vector space $\operatorname{Hom}(S, S[n])$
is finite-dimensional, of dimension $[\kappa(x) : k]$ times the `n`-th Betti number of $\kappa(x)$
over $\mathcal{O}_{X,x}$.

Source statement: Let $k$ be a field. Suppose $X$ is a finitely presented $k$-scheme. Choose a
closed point $x\in |X|$ with corresponding closed immersion $i_x\colon
\operatorname{Spec}(\kappa(x))\to X$. [...] In particular, for every $n\geq 0$, the $k$-dimension of
the left-hand side is $[\kappa(x):k]$ times the $n$-th Betti number of $\kappa(x)$ over
$\mathcal{O}_{X,x}$. -/
theorem lem_skyscraper_dimension {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X)) (n : ℕ) :
    letI := modulesLinearOverField k f
    letI := Scheme.residueFieldAlgebraOfStalkStructureMap k f x
    Module.Finite k (DCAG.CompleteIntersection.skyscraperObj X x ⟶
        (DCAG.CompleteIntersection.skyscraperObj X x)⟦(n : ℤ)⟧) ∧
      Module.finrank k (DCAG.CompleteIntersection.skyscraperObj X x ⟶
          (DCAG.CompleteIntersection.skyscraperObj X x)⟦(n : ℤ)⟧) =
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
(\mathbf{R}\Delta_\ast\mathcal{O}_X,\mathbf{R}\Delta_\ast\mathcal{O}_X)$.  Here the right-hand side
is formed with the internal Hom of $D(X\times_k X)$. -/
theorem lem_global_hoch_coherent_module {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    (DCAG.CompleteIntersection.hochschildSheaf f).IsCoherent ∧
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (Limits.pullback.diagonal f)).unit.app
      (DCAG.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
        (DCAG.CompleteIntersection.derivedPushforwardStructureSheaf
          (Limits.pullback.diagonal f))
        (DCAG.CompleteIntersection.derivedPushforwardStructureSheaf
          (Limits.pullback.diagonal f)) 2)) ∧
    Nonempty ((derivedPushforwardModules (Limits.pullback.diagonal f)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (DCAG.CompleteIntersection.hochschildSheaf f)) ≅
      (DerivedCategory.singleFunctor (Limits.pullback f f).Modules 0).obj
        (DCAG.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
          (DCAG.CompleteIntersection.derivedPushforwardStructureSheaf
            (Limits.pullback.diagonal f))
          (DCAG.CompleteIntersection.derivedPushforwardStructureSheaf
            (Limits.pullback.diagonal f)) 2)) := by
  sorry

section Global

open Opposite DCAG.CompleteIntersection ModuleCat.Algebra

-- the instances that the challenge and its solution must choose in the same way
attribute [local instance 10000] SheafOfModules.instAbelian
  DCAG.Cohomology.SubsingletonSections.preservesFiniteLimits_restrictScalars
  DCAG.Cohomology.SubsingletonSections.preservesFiniteColimits_restrictScalars

/-- **Lemma 5.2** (`lem:global_hoch`), the isomorphism (5.1) (`eq:local_hoch`) and its restriction.

Source statement: Let $X$ be a proper $k$-scheme. Denote by $\Delta\colon X\to X\times_k X$ the
diagonal. [...] For every affine open $U=\operatorname{Spec}(R)$ of $X$, there exists an isomorphism
$\Gamma(U,\mathcal{V})\cong\operatorname{Ext}_{R\otimes_k R}^2(R,R)$ which is compatible with
restriction to principal open subsets.

Here $\mathcal{V}$ is `hochschildSheaf f`, for which `lem_global_hoch_coherent_module` states the
first claim of the lemma, and $R = \Gamma(U, \mathcal{O}_X)$.  For $s \in R$ let $\xi$ and
$\xi'$ be the classes of $v \in \Gamma(U, \mathcal{V})$ and of its restriction to $D(s)$.
Compatibility says that $q[2] \circ \xi = \xi' \circ q$ in $D(R \otimes_k R)$ for the map
$q \colon R \to R_s$, which is `diagonalSquareMap`: under the extension of scalars
$R \otimes_k R \to R_s \otimes_k R_s$ the class $\xi$ becomes $\xi'$. -/
theorem lem_global_hoch_sections {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∃ e : ∀ {U : X.Opens}, IsAffineOpen U →
        letI := Scheme.sectionsAlgebra k f U
        Γ(hochschildSheaf f, U) ≃ₗ[Γ(X, U)]
          Abelian.Ext (DCAG.CompleteIntersection.diagonalModule k Γ(X, U))
            (DCAG.CompleteIntersection.diagonalModule k Γ(X, U)) 2,
      ∀ {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) (v : Γ(hochschildSheaf f, U)),
        letI := Scheme.sectionsAlgebra k f U
        letI := Scheme.sectionsAlgebra k f (X.basicOpen s)
        letI := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
        haveI := Scheme.isScalarTower_sectionsAlgebra k f (X.basicOpen_le s)
        (e hU v).hom ≫ (diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s))⟦(2 : ℤ)⟧' =
          diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s) ≫
            (tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.map
              (e (hU.basicOpen s) ((hochschildSheaf f).presheaf.map
                (homOfLE (X.basicOpen_le s)).op v)).hom ≫
              ((tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.commShiftIso
                (2 : ℤ)).hom.app _ := by
  sorry

/-- **Lemma 5.2** (`lem:global_hoch`), the graded module over $\operatorname{Sym}(\mathcal{V})$.

Source statement: Let $X$ be a proper $k$-scheme. Denote by $\Delta\colon X\to X\times_k X$ the
diagonal. [...] For every $E,F\in D^b_{\operatorname{coh}}(X)$, the graded $\mathcal{O}_X$-module
$\oplus_{q\in\mathbb{Z}}\operatorname{\mathcal{E}\! \mathit{xt}}^q(E,F)$ is a graded module over
$\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$ where $\mathcal{V}$ is placed in degree two.

The proof in the source defines the action over an affine open subset $U = \operatorname{Spec}(R)$
by Lemma 4.2, through (5.1) and the isomorphisms
$\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Ext}^q_R(E_U, F_U)$ of (2.3).  This is stated
here: `e` is the isomorphism (5.1), and `ε` are the isomorphisms (2.3), both compatible with
restriction to principal open subsets.  For `ε` this says that the morphisms $E_U \to F_U[q]$ of
$x$ and $E_{D(s)} \to F_{D(s)}[q]$ of its restriction commute with the restrictions
$E_U \to E_{D(s)}$ and $F_U \to F_{D(s)}$ (`derivedSectionsChartRestrict`), that is, that the
second is the localization of the first. Then there is a graded module `M` with pieces
$\mathcal{E}xt^q(E, F)$ in which a section $v$ of $\mathcal{V}$ over $U$ acts by $u \mapsto u[2]
\circ (\xi \otimes^{\mathbf L}_R E_U)$, for the class $\xi$ of $v$. Graded modules are
AxiomMath's, which are right modules; the algebra is commutative.
$\operatorname{Sym}(\mathcal{V})$ with $\mathcal{V}$ in degree two is AxiomMath's symmetric
algebra with its degrees doubled, and `symmetricAlgebraGenTwo` is the inclusion of $\mathcal{V}$. -/
theorem lem_global_hoch_graded_module {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∃ e : ∀ {U : X.Opens}, IsAffineOpen U →
        letI := Scheme.sectionsAlgebra k f U
        Γ(hochschildSheaf f, U) ≃ₗ[Γ(X, U)]
          Abelian.Ext (DCAG.CompleteIntersection.diagonalModule k Γ(X, U))
            (DCAG.CompleteIntersection.diagonalModule k Γ(X, U)) 2,
      (∀ {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) (v : Γ(hochschildSheaf f, U)),
        letI := Scheme.sectionsAlgebra k f U
        letI := Scheme.sectionsAlgebra k f (X.basicOpen s)
        letI := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
        haveI := Scheme.isScalarTower_sectionsAlgebra k f (X.basicOpen_le s)
        (e hU v).hom ≫ (diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s))⟦(2 : ℤ)⟧' =
          diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s) ≫
            (tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.map
              (e (hU.basicOpen s) ((hochschildSheaf f).presheaf.map
                (homOfLE (X.basicOpen_le s)).op v)).hom ≫
              ((tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.commShiftIso
                (2 : ℤ)).hom.app _) ∧
      ∀ E F : DerivedCategory X.Modules, boundedCoherentDerived X E → boundedCoherentDerived X F →
        ∃ (ε : ∀ {U : X.Opens} (hU : IsAffineOpen U) (q : ℤ),
            Γ(sheafExtModule E F q, U) ≃ₗ[Γ(X, U)]
              ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj E ⟶
                ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj
                  F)⟦q⟧))
          (M : SheafOfModules.GradedModule.{u, u, u}
            (Scheme.Modules.symmetricAlgebra X (hochschildSheaf f)).doubleDegrees)
          (μ : ∀ q, M.piece q ≅ sheafExtModule E F q),
          (∀ (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U))
              (x : Γ(sheafExtModule E F q, U)),
            let r := restrictionHom (X.basicOpen_le s)
            have hr := hU.map_fromSpec (hU.basicOpen s) (homOfLE (X.basicOpen_le s)).op
            let G := (ModuleCat.restrictScalars.{u, u, u} r.hom).mapDerivedCategory
            ε hU q x ≫ (derivedSectionsChartRestrict
                (DCAG.CompleteIntersection.affineChart hU)
                  (DCAG.CompleteIntersection.affineChart (hU.basicOpen s)) r hr F)⟦q⟧' =
              derivedSectionsChartRestrict (DCAG.CompleteIntersection.affineChart hU)
                (DCAG.CompleteIntersection.affineChart (hU.basicOpen s)) r hr E ≫
                G.map (ε (hU.basicOpen s) q ((sheafExtModule E F q).presheaf.map
                  (homOfLE (X.basicOpen_le s)).op x)) ≫ (G.commShiftIso q).hom.app _) ∧
          ∀ (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U) (v : Γ(hochschildSheaf f, U))
              (x : (M.piece q).val.obj (op U)),
            letI := Scheme.sectionsAlgebra k f U
            ε hU (q + 2) ((μ (q + 2)).hom.val.app (op U) (M.smul q 2 (op U) x
                ((symmetricAlgebraGenTwo (hochschildSheaf f)).val.app (op U) v))) =
              diagonalExtOperator (e hU v)
                ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj E) ≫
                (ε hU q ((μ q).hom.val.app (op U) x))⟦(2 : ℤ)⟧' ≫
                  (shiftFunctorAdd' _ q 2 (q + 2) rfl).inv.app
                    ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj
                      F) := by
  sorry

/-- **Proposition 5.3** (`prop:coherent_over_sym`): the graded module of Lemma 5.2 is locally
finitely generated.

Source statement: Let $X$ be a proper $k$-scheme.  Denote by $\mathcal{V}$ the coherent
$\mathcal{O}_X$-module of Lemma 5.2.  Pick $E,F\in D^b_{\operatorname{coh}}(X)$.  Suppose that
$\mathcal{O}_{X,x}$ is a complete intersection for every closed point $x$ of
$\operatorname{Supp}(E)$.  Then
$\oplus_{q\in\mathbb{Z}}\operatorname{\mathcal{E}\! \mathit{xt}}^q(E,F)$ is locally finitely
generated over $\operatorname{Sym}_{\mathcal{O}_X}(\mathcal{V})$ where $\mathcal{V}$ is placed in
degree two.

The graded module `M` is described as in `lem_global_hoch_graded_module`, and
`SheafOfModules.GradedModule.IsFiniteType` is AxiomMath's local finite generation. -/
theorem prop_coherent_over_sym {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (E F : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hF : boundedCoherentDerived X F)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f
      ∀ x ∈ Scheme.Modules.derivedSupp E, IsClosed {x} →
      LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x)) :
    ∃ e : ∀ {U : X.Opens}, IsAffineOpen U →
        letI := Scheme.sectionsAlgebra k f U
        Γ(hochschildSheaf f, U) ≃ₗ[Γ(X, U)]
          Abelian.Ext (DCAG.CompleteIntersection.diagonalModule k Γ(X, U))
            (DCAG.CompleteIntersection.diagonalModule k Γ(X, U)) 2,
      (∀ {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U)) (v : Γ(hochschildSheaf f, U)),
        letI := Scheme.sectionsAlgebra k f U
        letI := Scheme.sectionsAlgebra k f (X.basicOpen s)
        letI := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
        haveI := Scheme.isScalarTower_sectionsAlgebra k f (X.basicOpen_le s)
        (e hU v).hom ≫ (diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s))⟦(2 : ℤ)⟧' =
          diagonalSquareMap k Γ(X, U) Γ(X, X.basicOpen s) ≫
            (tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.map
              (e (hU.basicOpen s) ((hochschildSheaf f).presheaf.map
                (homOfLE (X.basicOpen_le s)).op v)).hom ≫
              ((tensorRestrict k Γ(X, U) Γ(X, X.basicOpen s)).mapDerivedCategory.commShiftIso
                (2 : ℤ)).hom.app _) ∧
      ∃ (ε : ∀ {U : X.Opens} (hU : IsAffineOpen U) (q : ℤ),
          Γ(sheafExtModule E F q, U) ≃ₗ[Γ(X, U)]
            ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj E ⟶
              ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj F)⟦q⟧))
        (M : SheafOfModules.GradedModule.{u, u, u}
          (Scheme.Modules.symmetricAlgebra X (hochschildSheaf f)).doubleDegrees)
        (μ : ∀ q, M.piece q ≅ sheafExtModule E F q),
        M.IsFiniteType ∧
        (∀ (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(X, U))
            (x : Γ(sheafExtModule E F q, U)),
          let r := restrictionHom (X.basicOpen_le s)
          have hr := hU.map_fromSpec (hU.basicOpen s) (homOfLE (X.basicOpen_le s)).op
          let G := (ModuleCat.restrictScalars.{u, u, u} r.hom).mapDerivedCategory
          ε hU q x ≫ (derivedSectionsChartRestrict
              (DCAG.CompleteIntersection.affineChart hU)
                (DCAG.CompleteIntersection.affineChart (hU.basicOpen s)) r hr F)⟦q⟧' =
            derivedSectionsChartRestrict (DCAG.CompleteIntersection.affineChart hU)
              (DCAG.CompleteIntersection.affineChart (hU.basicOpen s)) r hr E ≫
              G.map (ε (hU.basicOpen s) q ((sheafExtModule E F q).presheaf.map
                (homOfLE (X.basicOpen_le s)).op x)) ≫ (G.commShiftIso q).hom.app _) ∧
        ∀ (q : ℤ) {U : X.Opens} (hU : IsAffineOpen U) (v : Γ(hochschildSheaf f, U))
            (x : (M.piece q).val.obj (op U)),
          letI := Scheme.sectionsAlgebra k f U
          ε hU (q + 2) ((μ (q + 2)).hom.val.app (op U) (M.smul q 2 (op U) x
              ((symmetricAlgebraGenTwo (hochschildSheaf f)).val.app (op U) v))) =
            diagonalExtOperator (e hU v)
              ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj E) ≫
              (ε hU q ((μ q).hom.val.app (op U) x))⟦(2 : ℤ)⟧' ≫
                (shiftFunctorAdd' _ q 2 (q + 2) rfl).inv.app
                  ((derivedSectionsChart (DCAG.CompleteIntersection.affineChart hU)).obj
                    F) := by
  sorry

end Global

/-- **Lemma 5.4** (`lem:proper_field_estimates_cohomology`): for a proper scheme `X` over a field
`k`, an invertible module `L` and `E` in $D^b_{\mathrm{coh}}(X)$ with
$\dim\operatorname{Supp}(E) \leq d$, the spaces $H^i(X, E \otimes^{\mathbf{L}} L^{\otimes m})$ are
finite-dimensional, and their dimension is $O(m^d)$ as $m \to \infty$, for every integer `i`.

Source statement: Consider a proper $k$-scheme $X$.  Suppose $\mathcal{L}$ is an invertible
$\mathcal{O}_X$-module and $E\in D^b_{\operatorname{coh}}(X)$ satisfies
$\dim\operatorname{Supp}(E)\leq d$ for some integer $d\geq 0$.  Then, for every $i\in\mathbb{Z}$,
$\dim_k H^i(X,E\otimes_{\mathcal{O}_X}^{\mathbf{L}}\mathcal{L}^{\otimes m}) =O(m^d)$ as
$m\to\infty$. -/
theorem lem_proper_field_estimates_cohomology {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L] (d : ℕ)
    (E : DerivedCategory X.Modules) (hE : boundedCoherentDerived X E)
    (hd : topologicalKrullDim (Scheme.Modules.derivedSupp E) ≤ (d : WithBot ℕ∞)) (i : ℤ) :
    (∀ m : ℕ, Module.Finite k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver f).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (DCAG.Ample.tensorPowModule X L m)))))) ∧
    (fun m : ℕ ↦ (Module.finrank k ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) i).obj
      ((derivedGlobalSectionsOver f).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj E).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (DCAG.Ample.tensorPowModule X L m))))) : ℝ)) =O[atTop]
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
and every kernel `E` which makes them Fourier–Mukai partners over `k`, that is, `E` in
$D^b_{\mathrm{coh}}(Y_1 \times_k Y_2)$ whose integral transform induces an equivalence
$D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$, this equivalence is exact and `k`-linear.

Source statement: If $Y_1$ and $Y_2$ are Fourier--Mukai partners over $k$, the corresponding
integral transform induces an exact $k$-linear equivalence on the bounded derived categories with
coherent cohomology. -/
theorem rmk_general_equivalence {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
    (f₂ : Y₂ ⟶ Spec (.of k)) (E : DerivedCategory (Limits.pullback f₁ f₂).Modules)
    (_ : boundedCoherentDerived _ E)
    (hE : ∀ M : BoundedCoherentDerived Y₁,
      boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj))
    (_ : (fourierMukaiOn f₁ f₂ E (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
      hE).IsEquivalence) :
    (fourierMukaiOn f₁ f₂ E _ _ hE).IsTriangulated ∧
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
theorem rmk_general (h : DCAG.CompleteIntersection.AreFourierMukaiPartners f₁ f₂) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection := by
  sorry

end

end Lan26l
