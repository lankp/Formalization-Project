/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedGlobalSectionsToSpecGamma
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EdgeMorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalDerivedHomLinear
public import Preliminaries.HomologicalAlgebra.AbutsToVanishing
public import Preliminaries.HomologicalAlgebra.SpectralSequence.AbutsToFiltration
public import SchemeTheory.CohomologyOfSchemes.CohomologyAboveDimension
public import SchemeTheory.Schemes.ModuleGlobalSections
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedSheafHom

/-!
# The local-to-global Ext spectral sequence

For a Noetherian scheme $X$ and $E, F \in D^b_{\mathrm{coh}}(X)$, the local-to-global Ext spectral
sequence $E_2^{p,q} = H^p(X, \mathcal{E}xt^q(E, F)) \Longrightarrow \operatorname{Hom}(E, F[p + q])$
([Lan26l, Section 2.6]) is the hypercohomology spectral sequence
`DCAG.Cohomology.FilteredComplex.hypercohomologySpectralSequence` of $R\mathcal{H}om(E, F)$.

## Main definitions

* `DCAG.CompleteIntersection.localToGlobalEdge`: the edge morphism
  $H^n(R\Gamma(X, R\mathcal{H}om(E, F))) \to \Gamma(X, \mathcal{E}xt^n(E, F))$.
* `DCAG.CompleteIntersection.homologyRΓDerivedSheafHomLinearEquiv`: the abutment
  $H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$ is $\operatorname{Hom}(E, F[n])$, linearly over
  $\Gamma(X, \mathcal{O}_X)$.
* `DCAG.CompleteIntersection.homologyRΓDerivedSheafHomLinearEquivOverField`: the same
  for a scheme over a field $k$, linearly over $k$.

## Main results

* `DCAG.CompleteIntersection.nonempty_iso_page_two_localToGlobal`: the second page is
  $E_2^{p,q} \cong H^p(X, \mathcal{E}xt^q(E, F))$.
* `DCAG.CompleteIntersection.abutsTo_localToGlobal`: the spectral sequence converges to
  $H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$.
* `DCAG.CompleteIntersection.isZero_page_two_localToGlobal`: $E_2^{p,q} = 0$ unless
  $0 \le p \le d$ and $q \ge a - b$, for $X$ of Krull dimension at most $d$.
* `DCAG.CompleteIntersection.exists_filtration_localToGlobal`: the abutment has a
  filtration of length $d + 1$ whose successive quotients are the terms $E_\infty^{p, n - p}$.

## Implementation notes

The derived categories are the standard model.  The cohomology of an object $K$ of $D(X)$ is that of
$R\Gamma(X, K)$ in $D(\Gamma(X, \mathcal{O}_X))$, where $R\Gamma(X, -)$ is the derived global
sections functor carried by the spectral sequence.  Convergence is
`CategoryTheory.SpectralSequence.AbutsTo`: a finite decreasing filtration of the abutment whose
successive quotients are the terms of the infinity page.

## References

* [Lan26l], Section 2.6
* [Stacks, Tag 0BKZ]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.Cohomology.FilteredComplex

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

/-! ### The spectral sequence -/

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}} (E F : DerivedCategory X.Modules)

/-- The second page of the local-to-global Ext spectral sequence (`eq:local_to_global`), the
hypercohomology spectral sequence of $R\mathcal{H}om(E, F)$, is
$E_2^{p,q} \cong H^p(X, \mathcal{E}xt^q(E, F))$
(`DCAG.Cohomology.FilteredComplex.hypercohomologySpectralSequence_e₂`, [Stacks, Tag 0BKM]).
Its abutment is described by `homologyRΓDerivedSheafHomLinearEquiv`.

Source statement: $E_2^{p,q}:=H^p(X,\operatorname{\mathcal{E}\! \mathit{xt}}^q(E,F))
\Longrightarrow\operatorname{Hom}(E,F[p+q])$. -/
theorem nonempty_iso_page_two_localToGlobal (p q : ℤ) :
    Nonempty ((((hypercohomologySpectralSequence X.toRingedSpace
          (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
            F)).spectralSequence.page 2).X (p, q)) ≅
      (DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) p).obj
        ((hypercohomologySpectralSequence X.toRingedSpace
            (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
              F)).truncation.RΓ.obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)))) :=
  hypercohomologySpectralSequence_e₂ X.toRingedSpace _ p q

/-- The terms $E_2^{p,q} \cong H^p(X, \mathcal{E}xt^q(E, F))$ of the local-to-global Ext spectral
sequence (`eq:local_to_global`) with $p \ge 0$, the cohomology being the right derived functors of
global sections (`AlgebraicGeometry.nonempty_iso_page_two_hypercohomologySpectralSequence`). -/
theorem nonempty_iso_page_two_localToGlobal_rightDerived (p : ℕ) (q : ℤ) :
    Nonempty (((hypercohomologySpectralSequence X.toRingedSpace
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
          F)).spectralSequence.page 2).X (p, q) ≅ ((moduleGlobalSections X).rightDerived p).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)) :=
  nonempty_iso_page_two_hypercohomologySpectralSequence X _ p q

/-- The edge morphism $H^n(R\Gamma(X, R\mathcal{H}om(E, F))) \to \Gamma(X, \mathcal{E}xt^n(E, F))$
of the local-to-global Ext spectral sequence (`eq:local_to_global`), over
$\Gamma(X, \mathcal{O}_X)$: it sends a class to the global section which it defines.  It is the
component at $R\mathcal{H}om(E, F)$ of the natural transformation
`AlgebraicGeometry.homologyRightDerivedGlobalSectionsEdge` ([Stacks, Tag 0BKZ]). -/
def localToGlobalEdge (n : ℤ) :
    (DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) n).obj
        ((hypercohomologySpectralSequence X.toRingedSpace
            (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
              F)).truncation.RΓ.obj
          (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)) ⟶
      (moduleGlobalSections X).obj (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F n) :=
  let T := (hypercohomologySpectralSequence X.toRingedSpace
    (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).truncation
  (homologyRightDerivedGlobalSectionsEdge X T.RΓ T.α T.isRightDerived n).app
    (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)

/-- `localToGlobalEdge` is the component at $R\mathcal{H}om(E, F)$ of the edge morphism
$H^n(R\Gamma(X, K)) \to \Gamma(X, H^n(K))$ of the hypercohomology spectral sequence of a complex $K$
([Stacks, Tag 0BKZ]). -/
theorem localToGlobalEdge_eq (n : ℤ) :
    let T := (hypercohomologySpectralSequence X.toRingedSpace
      (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).truncation
    localToGlobalEdge E F n =
      (homologyRightDerivedGlobalSectionsEdge X T.RΓ T.α T.isRightDerived n).app
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F) := rfl

section Abutment

attribute [local instance] CanonicalTruncationSpectralSequence.isRightDerived

/-- The $\Gamma(X, \mathcal{O}_X)$-linear structure of the category of modules on a scheme $X$:
`AlgebraicGeometry.RingedSpace.linearGlobalFunctions`, at the spelling `X.Modules` of the
category. -/
local instance instLinearGlobalFunctionsModules :
    Linear ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤)) X.Modules :=
  RingedSpace.linearGlobalFunctions X.toRingedSpace

/-- The abutment of the local-to-global Ext spectral sequence (`eq:local_to_global`): the
$\Gamma(X, \mathcal{O}_X)$-module $H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$ is
$\operatorname{Hom}(E, F[n])$
(`AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomLinearEquiv`,
[Stacks, Tag 0B6A]).

Source statement: $H^n\!(\mathbf{R}\Gamma(X, \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}
(E,F))) \cong \operatorname{Hom}(E,F[n])$. -/
def homologyRΓDerivedSheafHomLinearEquiv (n : ℤ) :
    ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) n).obj
        ((hypercohomologySpectralSequence X.toRingedSpace
            (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
              F)).truncation.RΓ.obj
          (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)))
      ≃ₗ[(structureSheafRing X.toRingedSpace).obj.obj (op ⊤)] (E ⟶ F⟦n⟧) :=
  RingedSpace.homologyRightDerivedSectionsDerivedSheafHomLinearEquiv X.toRingedSpace _
    (hypercohomologySpectralSequence X.toRingedSpace
      (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).truncation.α E F n

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k))

/-- The abutment of the local-to-global Ext spectral sequence (`eq:local_to_global`) of a scheme
$f \colon X \to \operatorname{Spec}(k)$ over a field: the $\Gamma(X, \mathcal{O}_X)$-module
$H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$, with its scalars restricted to $k$, is
$\operatorname{Hom}(E, F[n])$ with the $k$-linear structure
`AlgebraicGeometry.modulesLinearOverField` of $D(X)$
(`AlgebraicGeometry.Scheme.homologyRightDerivedSectionsDerivedSheafHomLinearEquivOverField`,
[Stacks, Tag 0B6A]).

Source statement: $H^n\!(\mathbf{R}\Gamma(X, \operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}
(E,F))) \cong \operatorname{Hom}(E,F[n])$. -/
def homologyRΓDerivedSheafHomLinearEquivOverField (n : ℤ) :
    letI := modulesLinearOverField k f
    ((ModuleCat.restrictScalars (Scheme.baseFieldToGlobalFunctions k f)).obj
        ((DerivedCategory.homologyFunctor
            (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) n).obj
          ((hypercohomologySpectralSequence X.toRingedSpace
              (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
                F)).truncation.RΓ.obj
            (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))))
      ≃ₗ[k] (E ⟶ F⟦n⟧) :=
  Scheme.homologyRightDerivedSectionsDerivedSheafHomLinearEquivOverField k f _
    (hypercohomologySpectralSequence X.toRingedSpace
      (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).truncation.α E F n

end Abutment

section Vanishing

variable (a b : ℤ)
  (ha : ∀ j < a, IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj F))
  (hb : ∀ j > b, IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj E))

include ha hb in
/-- If $\mathcal{H}^j(F) = 0$ for $j < a$ and $\mathcal{H}^j(E) = 0$ for $j > b$, the second page
of the local-to-global Ext spectral sequence (`eq:local_to_global`) vanishes in the rows
$q < a - b$: there $\mathcal{E}xt^q(E, F) = 0$ (`isZero_derivedSheafExt`). -/
theorem isZero_page_two_localToGlobal_of_lt (p q : ℤ) (hq : q < a - b) :
    IsZero (((hypercohomologySpectralSequence X.toRingedSpace
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
          F)).spectralSequence.page 2).X (p, q)) := by
  obtain ⟨e⟩ := nonempty_iso_page_two_localToGlobal E F p q
  exact ((DerivedCategory.homologyFunctor _ p).map_isZero
    ((derivedGlobalSectionsOver (A := Γ(X, ⊤)) X.toSpecΓ).map_isZero
      ((DerivedCategory.singleFunctor X.Modules 0).map_isZero
        (isZero_derivedSheafExt E F a b ha hb q hq)))).of_iso
    (e ≪≫ (DerivedCategory.homologyFunctor _ p).mapIso
      ((canonicalTruncationRΓIsoDerivedGlobalSectionsOver X _ _).app _))

end Vanishing

section Convergence

variable [IsNoetherian X]
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

include hE hF in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ on a Noetherian scheme $X$, the local-to-global Ext
spectral sequence (`eq:local_to_global`), the hypercohomology spectral sequence of
$R\mathcal{H}om(E, F)$, converges to $H^{p+q}(R\Gamma(X, R\mathcal{H}om(E, F)))$: each
$H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$ has a finite decreasing filtration whose successive
quotients are the terms $E_\infty^{p, n - p}$ of the infinity page
(`AlgebraicGeometry.hypercohomologySpectralSequence_abutsTo`, [Stacks, Tag 0G9Q]), as
$R\mathcal{H}om(E, F)$ has quasi-coherent cohomology.

Source statement: $E_2^{p,q}:=H^p(X,\operatorname{\mathcal{E}\! \mathit{xt}}^q(E,F))
\Longrightarrow\operatorname{Hom}(E,F[p+q])$. [...] Since
$\operatorname{\mathbb{R}\mathcal{H}\! \mathit{om}}(E,F) \in D^+_{\operatorname{coh}}(X)$, it
follows that the spectral sequence converges. -/
theorem abutsTo_localToGlobal :
    SpectralSequence.AbutsTo
      (hypercohomologySpectralSequence X.toRingedSpace
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).spectralSequence
      (fun n ↦ (DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) n).obj
        ((hypercohomologySpectralSequence X.toRingedSpace
            (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
              F)).truncation.RΓ.obj
          (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) :=
  hypercohomologySpectralSequence_abutsTo X
    ⟨_, isQuasicoherent_homology_of_derivedCategoryB_isCoherent
      (isCoherent_homology_derivedSheafHom_of_bounded E F hE hF)⟩

include hE hF in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ on a Noetherian scheme $X$, the second page of the
local-to-global Ext spectral sequence (`eq:local_to_global`) vanishes in the columns $p < 0$
(`AlgebraicGeometry.isZero_hypercohomologySpectralSequence_page_two`). -/
theorem isZero_page_two_localToGlobal_of_neg (p q : ℤ) (hp : p < 0) :
    IsZero (((hypercohomologySpectralSequence X.toRingedSpace
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
          F)).spectralSequence.page 2).X (p, q)) := by
  obtain ⟨N, hN⟩ := exists_isZero_rightDerivedPlus_groupSections X
  exact isZero_hypercohomologySpectralSequence_page_two X
    ⟨_, isQuasicoherent_homology_of_derivedCategoryB_isCoherent
      (isCoherent_homology_derivedSheafHom_of_bounded E F hE hF)⟩ N hN p q (Or.inl hp)

variable (d : ℕ) (hd : topologicalKrullDim X ≤ (d : WithBot ℕ∞))

include hE hF hd in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ on a Noetherian scheme $X$ of Krull dimension at most
$d$, the second page of the local-to-global Ext spectral sequence (`eq:local_to_global`) vanishes
in the columns $p < 0$ and $p > d$
(`AlgebraicGeometry.isZero_hypercohomologySpectralSequence_page_two`): the cohomology of an
$\mathcal{O}_X$-module vanishes in degrees greater than $d$ ([Stacks, Tag 0A3G]).

Source statement: As $X$ has Krull dimension $d$, [Stacks, Tag 0A3G] implies $H^p(X,B)=0$ for
all $p>d$ and $\mathcal{O}_X$-module $B$. -/
theorem isZero_page_two_localToGlobal_of_lt_or_lt (p q : ℤ) (hp : p < 0 ∨ d < p) :
    IsZero (((hypercohomologySpectralSequence X.toRingedSpace
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
          F)).spectralSequence.page 2).X (p, q)) :=
  isZero_hypercohomologySpectralSequence_page_two X
    ⟨_, isQuasicoherent_homology_of_derivedCategoryB_isCoherent
      (isCoherent_homology_derivedSheafHom_of_bounded E F hE hF)⟩ (d + 1)
    (fun M _ p hp ↦ isZero_rightDerivedPlus_groupSections_of_topologicalKrullDim_le X hd M p
      (by lia)) p q (by lia)

variable (a b : ℤ)
  (ha : ∀ j < a, IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj F))
  (hb : ∀ j > b, IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj E))

include hE hF hd ha hb in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ on a Noetherian scheme $X$ of Krull dimension at most
$d$, with $\mathcal{H}^j(F) = 0$ for $j < a$ and $\mathcal{H}^j(E) = 0$ for $j > b$, the second
page of the local-to-global Ext spectral sequence (`eq:local_to_global`) satisfies
$E_2^{p,q} = 0$ unless $0 \le p \le d$ and $q \ge a - b$.

Source statement: Consequently, unless $0\leq p\leq d$ and $q\geq a-b$, it follows that
$E_2^{p,q}=0$. -/
theorem isZero_page_two_localToGlobal (p q : ℤ) (hpq : p < 0 ∨ d < p ∨ q < a - b) :
    IsZero (((hypercohomologySpectralSequence X.toRingedSpace
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
          F)).spectralSequence.page 2).X (p, q)) := by
  rcases hpq with h | h | h
  · exact isZero_page_two_localToGlobal_of_lt_or_lt E F hE hF d hd p q (Or.inl h)
  · exact isZero_page_two_localToGlobal_of_lt_or_lt E F hE hF d hd p q (Or.inr h)
  · exact isZero_page_two_localToGlobal_of_lt E F a b ha hb p q h

include hE hF hd in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ on a Noetherian scheme $X$ of Krull dimension at most
$d$ and every $n$, the module $H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$, which is
$\operatorname{Hom}(E, F[n])$ by `homologyRΓDerivedSheafHomLinearEquiv`, has a decreasing
filtration $G$ with $G^0$ everything and $G^{d + 1} = 0$ whose successive quotients
$G^p / G^{p + 1}$ are the terms $E_\infty^{p, n - p}$ of the infinity page of the local-to-global
Ext spectral sequence (`eq:local_to_global`).

Source statement: For every $n\in \mathbb{Z}$, $\operatorname{Hom}(E,F[n])$ has a finite
filtration whose successive quotients are $E_\infty^{p,n-p}$ for $0\leq p\leq d$. -/
theorem exists_filtration_localToGlobal (n : ℤ) :
    ∃ (G : ℤ → Subobject ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) n).obj
        ((hypercohomologySpectralSequence X.toRingedSpace
            (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
              F)).truncation.RΓ.obj
          (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))))
      (hG : Antitone G), G 0 = ⊤ ∧ G (d + 1) = ⊥ ∧
      ∀ p q : ℤ, p + q = n → Nonempty
        ((hypercohomologySpectralSequence X.toRingedSpace
            (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
              F)).spectralSequence.pageInfinity (p, q) ≅
          cokernel (Subobject.ofLE (G (p + 1)) (G p) (hG (by lia)))) :=
  have h := abutsTo_localToGlobal E F hE hF
  h.exists_filtration_of_isZero_pageInfinity n 0 d fun p q _ hp ↦
    have := h.1 p q
    SpectralSequence.isZero_pageInfinity_of_isZero_page _ le_rfl (p, q)
      (isZero_page_two_localToGlobal_of_lt_or_lt E F hE hF d hd p q hp)

end Convergence

end DCAG.CompleteIntersection
