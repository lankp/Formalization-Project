/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.LocalRing.LengthRestrictScalars
public import Preliminaries.HomologicalAlgebra.SpectralSequence.Degeneration
public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.Noetherian
public import SchemeTheory.Schemes.Modules.StalkLinear
public import SchemeTheory.Varieties.StalkStructureMap
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.LocalToGlobal
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperCohomology
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperStalk
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperStalkValue
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberExt

/-!
# Morphisms between shifts of the skyscraper sheaf at a closed point

Let $k$ be a field, $X$ a $k$-scheme of finite type and $x$ a closed point of $X$ with closed
immersion $i_x \colon \operatorname{Spec}(\kappa(x)) \to X$; write
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  This file proves [Lan26l, Lemma 3.1]
(`lem:skyscraper`): $\operatorname{Hom}(S, S[n]) \cong
\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ for every integer $n$, and the
dimension of $\operatorname{Hom}(S, S[n])$ over $k$ is $[\kappa(x) : k]$ times the $n$-th Betti
number of $\kappa(x)$ over $\mathcal{O}_{X,x}$.

## Main definitions

* `DCAG.CompleteIntersection.homSkyscraperObjLinearEquiv`: [Lan26l, Lemma 3.1], the
  isomorphism, given by passing to the stalk at $x$.

## Main results

* `DCAG.CompleteIntersection.isZero_page_two_localToGlobal_skyscraperObj`: the
  local-to-global Ext spectral sequence of $S$ and $S$ has only its column $p = 0$ non-zero.
* `DCAG.CompleteIntersection.degeneratesAt_localToGlobal_skyscraperObj`: this spectral
  sequence degenerates at $E_2$.
* `DCAG.CompleteIntersection.isIso_localToGlobalEdge_skyscraperObj`: its edge morphism
  $H^n(R\Gamma(X, R\mathcal{H}om(S, S))) \to \Gamma(X, \mathcal{E}xt^n(S, S))$ is an isomorphism.
* `DCAG.CompleteIntersection.finite_and_finrank_hom_skyscraperObj`: [Lan26l, Lemma 3.1],
  the dimension and its finiteness.

## Implementation notes

The derived categories are the standard model.  The category $D(X)$ is linear over $k$ by
`AlgebraicGeometry.modulesLinearOverField`, and $D(\mathcal{O}_{X,x})$ is linear over
$\mathcal{O}_{X,x}$; the field $k$ acts on an $\mathcal{O}_{X,x}$-module through the ring map
$k \to \mathcal{O}_{X,x}$ of `AlgebraicGeometry.Scheme.stalkStructureMap`.

The passage to the stalk at $x$ is bijective by the local-to-global Ext spectral sequence.  For an
affine open neighborhood $U = \operatorname{Spec}(R)$ of $x$, with $\mathfrak{m} \subset R$ the
ideal of $x$, it is composed of the edge morphism
$\operatorname{Hom}(S, S[n]) \to \Gamma(X, \mathcal{E}xt^n(S, S))$, an isomorphism as the spectral
sequence has only its column $p = 0$ non-zero (`isIso_localToGlobalEdge_skyscraperObj`); the
restriction of sections to $U$, bijective as the sheaf is supported on $\{x\}$
(`sectionsToChart_derivedSheafExt_skyscraperObj_bijective`); the isomorphism
$\Gamma(U, \mathcal{E}xt^n(S, S)) \cong \operatorname{Hom}(S|_U, S|_U[n])$; and the localization
from $R$ to $R_{\mathfrak{m}} \cong \mathcal{O}_{X,x}$, bijective on
$\operatorname{Hom}_{D(R)}(R/\mathfrak{m}, R/\mathfrak{m}[n])$
(`map_bijective_derivedStalk_restrict_skyscraperObj`).

## References

* [Lan26l], Lemma 3.1
* [Stacks, Tags 0B6A, 0BKM, 0BKZ]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DCAG.Cohomology.FilteredComplex
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

section Degeneration

variable {X : Scheme.{u}} [IsNoetherian X] (x : X) (hx : IsClosed ({x} : Set X))

include hx in
/-- For a closed point $x$ of a Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the local-to-global Ext spectral
sequence (`eq:local_to_global`) of $S$ and $S$ has only its column $p = 0$ non-zero:
$E_2^{p,q} \cong H^p(X, \mathcal{E}xt^q(S, S))$ vanishes for $p \neq 0$
(`isZero_rightDerived_derivedSheafExt_skyscraperObj`).

Source statement ([Lan26l]): Hence, the local-to-global spectral sequence (2.2) has only its $p=0$
column nonzero. -/
theorem isZero_page_two_localToGlobal_skyscraperObj (p q : ℤ) (hp : p ≠ 0) :
    IsZero (((hypercohomologySpectralSequence X.toRingedSpace
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op (skyscraperObj X x))).obj
          (skyscraperObj X x))).spectralSequence.page 2).X (p, q)) := by
  rcases lt_or_gt_of_ne hp with h | h
  · have hS := derivedCategoryBBounded_isCoherent_skyscraperObj x hx
    exact isZero_page_two_localToGlobal_of_neg _ _ hS hS p q h
  · lift p to ℕ using h.le
    obtain ⟨e⟩ := nonempty_iso_page_two_localToGlobal_rightDerived (skyscraperObj X x)
      (skyscraperObj X x) p q
    exact (isZero_rightDerived_derivedSheafExt_skyscraperObj x hx q p (by lia)).of_iso e

include hx in
/-- For a closed point $x$ of a Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the local-to-global Ext spectral
sequence (`eq:local_to_global`) of $S$ and $S$ degenerates at $E_2$.

Source statement: Note that every differential on the second or a later page has its source or its
target outside this column.  This implies the spectral sequence degenerates at $E_2$. -/
theorem degeneratesAt_localToGlobal_skyscraperObj : (hypercohomologySpectralSequence X.toRingedSpace
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op (skyscraperObj X x))).obj
          (skyscraperObj X x))).spectralSequence.DegeneratesAt 2 le_rfl := by
  refine SpectralSequence.degeneratesAt_of_isZero_page {pq | pq.1 = 0} le_rfl
    (fun pq hpq ↦ isZero_page_two_localToGlobal_skyscraperObj x hx pq.1 pq.2 hpq)
    fun pq hpq s hs h ↦ ?_
  have h1 : pq.1 = 0 := hpq
  have h2 : pq.1 + s = 0 := h
  lia

include hx in
/-- For a closed point $x$ of a Noetherian scheme $X$, $S :=
R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ and every integer $n$, the edge morphism
$H^n(R\Gamma(X, R\mathcal{H}om(S, S))) \to \Gamma(X, \mathcal{E}xt^n(S, S))$ of the local-to-global
Ext spectral sequence (`eq:local_to_global`, `localToGlobalEdge`) is an isomorphism: the spectral
sequence has only its column $p = 0$ non-zero
(`AlgebraicGeometry.isIso_homologyRightDerivedGlobalSectionsEdge_app`).

Source statement: Consequently, the edge morphism gives a natural isomorphism from the left-hand
side of (3.1) to $E_2^{0,n}$. -/
theorem isIso_localToGlobalEdge_skyscraperObj (n : ℤ) :
    IsIso (localToGlobalEdge (skyscraperObj X x) (skyscraperObj X x) n) := by
  have hS := derivedCategoryBBounded_isCoherent_skyscraperObj x hx
  rw [localToGlobalEdge_eq]
  exact isIso_homologyRightDerivedGlobalSectionsEdge_app X _ _ _ _
    (isQuasicoherent_homology_of_derivedCategoryB_isCoherent
      (isCoherent_homology_derivedSheafHom_of_bounded _ _ hS hS))
    (isZero_rightDerived_derivedSheafExt_skyscraperObj x hx) n

end Degeneration

section Field

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X))

/-- **Lemma 3.1** (`lem:skyscraper`), the isomorphism.  Let $f \colon X \to
\operatorname{Spec}(k)$ be a scheme of finite type over a field, $x$ a closed point of $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  For every integer $n$, passing to the
stalk at $x$ is a bijection $\operatorname{Hom}(S, S[n]) \to
\operatorname{Hom}_{D(\mathcal{O}_{X,x})}(S_x, S_x[n])$, linear over $k$; with $S_x \cong \kappa(x)$
(`derivedStalkSkyscraperObjIso`, the germ of the section $1$ corresponding to $1$) this is a
$k$-linear isomorphism $\operatorname{Hom}(S, S[n]) \cong
\operatorname{Hom}_{D(\mathcal{O}_{X,x})}(\kappa(x), \kappa(x)[n])$, where $k$ acts on the
right-hand side through $k \to \mathcal{O}_{X,x}$.

Source statement: Let $k$ be a field.  Suppose $X$ is a finitely presented $k$-scheme.  Choose a
closed point $x\in |X|$ with corresponding closed immersion
$i_x\colon \operatorname{Spec}(\kappa(x))\to X$.  For every $n\in\mathbb{Z}$, there exists a
natural isomorphism
$\operatorname{Hom}(\mathbf{R}(i_x)_\ast\mathcal{O}_{\operatorname{Spec}(\kappa(x))},
\mathbf{R}(i_x)_\ast\mathcal{O}_{\operatorname{Spec}(\kappa(x))}[n])
\cong \operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x),\kappa(x))$
where the right-hand side is computed in $D(\mathcal{O}_{X,x})$.

The $k$-scheme $X$ is taken locally of finite type and quasi-compact, which a finitely presented
$k$-scheme is.  The right-hand side is the module of morphisms $\kappa(x) \to \kappa(x)[n]$ of
$D(\mathcal{O}_{X,x})$. -/
@[paper Lan26l "lem:skyscraper" "(isomorphism)"]
def homSkyscraperObjLinearEquiv (n : ℤ) :
    letI := modulesLinearOverField k f
    letI := Module.compHom
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)
      (Scheme.stalkStructureMap k f x)
    (skyscraperObj X x ⟶ (skyscraperObj X x)⟦n⟧) ≃ₗ[k]
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧) :=
  letI := modulesLinearOverField k f
  letI := Module.compHom
    ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
        (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
        (ModuleCat.of (X.presheaf.stalk x)
          (IsLocalRing.ResidueField (X.presheaf.stalk x))))⟦n⟧)
    (Scheme.stalkStructureMap k f x)
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f
  let T := (modulesStalkFunctor X x).mapDerivedCategory
  let e := derivedStalkSkyscraperObjIso x hx
  LinearEquiv.ofBijective
    { toFun u := e.inv ≫ T.map u ≫ (T.commShiftIso n).hom.app _ ≫ e.hom⟦n⟧'
      map_add' u v := by simp
      map_smul' c u := by
        rw [Scheme.derivedStalk_map_smul k f x c u, Linear.smul_comp, Linear.comp_smul]
        rfl }
    ((e.homCongr ((T.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso e)).bijective.comp
      (map_bijective_derivedStalk_skyscraperObj x hx n
        (isIso_localToGlobalEdge_skyscraperObj x hx n)))

/-- The isomorphism `homSkyscraperObjLinearEquiv` is given by passing to the stalk at $x$ and the
isomorphism $S_x \cong \kappa(x)$. -/
theorem homSkyscraperObjLinearEquiv_apply (n : ℤ)
    (u : skyscraperObj X x ⟶ (skyscraperObj X x)⟦n⟧) :
    homSkyscraperObjLinearEquiv k f x hx n u = (derivedStalkSkyscraperObjIso x hx).inv ≫
      (modulesStalkFunctor X x).mapDerivedCategory.map u ≫
        ((modulesStalkFunctor X x).mapDerivedCategory.commShiftIso n).hom.app _ ≫
          (derivedStalkSkyscraperObjIso x hx).hom⟦n⟧' :=
  rfl

include hx in
/-- **Lemma 3.1** (`lem:skyscraper`), the dimension.  Let $f \colon X \to \operatorname{Spec}(k)$
be a scheme of finite type over a field, $x$ a closed point of $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  For every $n \ge 0$, the
$k$-vector space $\operatorname{Hom}(S, S[n])$ is finite-dimensional, and its dimension is
$[\kappa(x) : k]$ times the $n$-th Betti number
$\beta_n^{\mathcal{O}_{X,x}}(\kappa(x))$: the module
$\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ is isomorphic to
$\kappa(x)^{\oplus \beta_n}$ (`IsLocalRing.length_ext_residueField_eq_bettiNumber`), $\kappa(x)$
is a finite extension of $k$ (`AlgebraicGeometry.Scheme.finite_residueField_of_isClosed`), and
scalars are restricted to $k$ (`Module.finrank_eq_finrank_residueField_mul_of_linearEquiv`).

Source statement: Let $k$ be a field. Suppose $X$ is a finitely presented $k$-scheme. Choose a
closed point $x\in |X|$ with corresponding closed immersion $i_x\colon
\operatorname{Spec}(\kappa(x))\to X$. [...] In particular, for every $n\geq 0$, the $k$-dimension of
the left-hand side is $[\kappa(x):k]$ times the $n$-th Betti number of $\kappa(x)$ over
$\mathcal{O}_{X,x}$.

The $k$-scheme $X$ is taken locally of finite type and quasi-compact, which a finitely presented
$k$-scheme is. -/
@[paper Lan26l "lem:skyscraper" "(dimension)"]
theorem finite_and_finrank_hom_skyscraperObj (n : ℕ) :
    letI := modulesLinearOverField k f
    letI := Scheme.residueFieldAlgebraOfStalkStructureMap k f x
    Module.Finite k (skyscraperObj X x ⟶ (skyscraperObj X x)⟦(n : ℤ)⟧) ∧
      Module.finrank k (skyscraperObj X x ⟶ (skyscraperObj X x)⟦(n : ℤ)⟧) =
        Module.finrank k (X.residueField x) *
          IsLocalRing.bettiNumber (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x)) n := by
  let := modulesLinearOverField k f
  let := Scheme.residueFieldAlgebraOfStalkStructureMap k f x
  let : Algebra k (X.presheaf.stalk x) := (Scheme.stalkStructureMap k f x).toAlgebra
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f
  let e := Scheme.residueFieldAlgEquivResidueFieldStalk k f x
  have : Module.Finite k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    have : Module.Finite k (X.residueField x) := Scheme.finite_residueField_of_isClosed k f x hx
    Module.Finite.equiv e.toLinearEquiv
  have hlen := (Abelian.Ext.homLinearEquiv (R := X.presheaf.stalk x)).length_eq.symm.trans
    (IsLocalRing.length_ext_residueField_eq_bettiNumber (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) n)
  refine ⟨Module.finite_of_linearEquiv_of_length_ne_top (homSkyscraperObjLinearEquiv k f x hx n)
    (hlen.trans_ne (ENat.natCast_ne_top _)), ?_⟩
  rw [Module.finrank_eq_finrank_residueField_mul_of_linearEquiv
      (homSkyscraperObjLinearEquiv k f x hx n),
    e.toLinearEquiv.finrank_eq, hlen, ENat.toNat_natCast]

end Field

end DCAG.CompleteIntersection
