/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.LocalToGlobal
import FourierMukai.CompleteIntersection.SkyscraperCohomology
import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.RestrictScalars
import FourierMukai.ForMathlib.AlgebraicGeometry.Noetherian
import FourierMukai.ForMathlib.RingTheory.LocalRing.LengthRestrictScalars
import FourierMukai.ForStacks.Algebra.Homology.SpectralSequence.Degeneration
import FourierMukai.ForStacks.AlgebraicGeometry.StalkStructureMap
import FourierMukai.ForStacks.RingTheory.LocalRing.BettiNumberExt
import FourierMukai.Tags.Attribute
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure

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

* `FourierMukai.CompleteIntersection.homologyRΓDerivedSheafHomSkyscraperObjIso`: the
  isomorphism $H^n(R\Gamma(X, R\mathcal{H}om(S, S))) \cong
  \operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$, given by the edge morphism to
  $\Gamma(X, \mathcal{E}xt^n(S, S))$.
* `FourierMukai.CompleteIntersection.homSkyscraperObjLinearEquiv`: [Lan26l, Lemma 3.1], the
  isomorphism.

## Main results

* `FourierMukai.CompleteIntersection.isZero_page_two_localToGlobal_skyscraperObj`: the
  local-to-global Ext spectral sequence of $S$ and $S$ has only its column $p = 0$ non-zero.
* `FourierMukai.CompleteIntersection.degeneratesAt_localToGlobal_skyscraperObj`: this spectral
  sequence degenerates at $E_2$.
* `FourierMukai.CompleteIntersection.isIso_localToGlobalEdge_skyscraperObj`: its edge morphism
  $H^n(R\Gamma(X, R\mathcal{H}om(S, S))) \to \Gamma(X, \mathcal{E}xt^n(S, S))$ is an isomorphism.
* `FourierMukai.CompleteIntersection.finite_and_finrank_hom_skyscraperObj`: [Lan26l, Lemma 3.1],
  the dimension and its finiteness.

## Implementation notes

The derived categories are the standard model.  The category $D(X)$ is linear over $k$ by
`AlgebraicGeometry.modulesLinearOverField`, and $D(\mathcal{O}_{X,x})$ is linear over
$\mathcal{O}_{X,x}$; the field $k$ acts on an $\mathcal{O}_{X,x}$-module through the ring map
$k \to \mathcal{O}_{X,x}$ of `AlgebraicGeometry.Scheme.stalkStructureMap`.

## References

* [Lan26l], Lemma 3.1
* [Stacks, Tags 0B6A, 0BKM, 0BKZ]
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Stacks.Cohomology.FilteredComplex

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

section Degeneration

variable {X : Scheme.{u}} [IsNoetherian X] (x : X) (hx : IsClosed ({x} : Set X))

include hx in
/-- For a closed point $x$ of a Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the local-to-global Ext spectral
sequence (`eq:local_to_global`) of $S$ and $S$ has only its column $p = 0$ non-zero:
$E_2^{p,q} \cong H^p(X, \mathcal{E}xt^q(S, S))$ vanishes for $p \neq 0$
(`isZero_rightDerived_derivedSheafExt_skyscraperObj`).

Source statement: Hence, the local-to-global spectral sequence (2.2) has
only its $p=0$ column nonzero. -/
theorem isZero_page_two_localToGlobal_skyscraperObj (p q : ℤ) (hp : p ≠ 0) :
    IsZero (((hypercohomologySpectralSequence X.toRingedSpace
        (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op (skyscraperObj X x))).obj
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
        (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op (skyscraperObj X x))).obj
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
  exact isIso_homologyRightDerivedGlobalSectionsEdge_app X _ _ _ _
    (isQuasicoherent_homology_of_derivedCategoryB_isCoherent
      (isCoherent_homology_derivedSheafHom_of_bounded _ _ hS hS))
    (isZero_rightDerived_derivedSheafExt_skyscraperObj x hx) n

/-- For a closed point $x$ of a Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, an isomorphism of
$\Gamma(X, \mathcal{O}_X)$-modules $\Gamma(X, \mathcal{E}xt^n(S, S)) = H^0(X,
\mathcal{E}xt^n(S, S)) \cong \operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$, chosen
by `nonempty_iso_rightDerived_zero_derivedSheafExt_skyscraperObj`.

Source statement: $E_2^{0,n}$, which is
$\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x),\kappa(x))$ for $n\geq 0$ and zero for
$n<0$. -/
def globalSectionsDerivedSheafExtSkyscraperObjIso (n : ℤ) :
    (moduleGlobalSections X).obj
        (Stacks.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x) (skyscraperObj X x) n) ≅
      (ModuleCat.restrictScalars (X.presheaf.germ ⊤ x trivial).hom).obj (residueFieldExt x n) :=
  ((moduleGlobalSections X).rightDerivedZeroIsoSelf.app _).symm ≪≫
    (nonempty_iso_rightDerived_zero_derivedSheafExt_skyscraperObj x hx n).some

/-- For a closed point $x$ of a Noetherian scheme $X$,
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ and every integer $n$, the isomorphism
of $\Gamma(X, \mathcal{O}_X)$-modules $H^n(R\Gamma(X, R\mathcal{H}om(S, S))) \cong
\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$: the edge morphism to
$\Gamma(X, \mathcal{E}xt^n(S, S))$ (`isIso_localToGlobalEdge_skyscraperObj`), followed by
`globalSectionsDerivedSheafExtSkyscraperObjIso`.  For $n < 0$ both sides are zero. -/
def homologyRΓDerivedSheafHomSkyscraperObjIso (n : ℤ) :
    (DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X.toRingedSpace).obj.obj (op ⊤))) n).obj
        ((hypercohomologySpectralSequence X.toRingedSpace
            (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj
              (op (skyscraperObj X x))).obj (skyscraperObj X x))).truncation.RΓ.obj
          (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj
            (op (skyscraperObj X x))).obj (skyscraperObj X x))) ≅
      (ModuleCat.restrictScalars (X.presheaf.germ ⊤ x trivial).hom).obj
        (residueFieldExt x n) :=
  have := isIso_localToGlobalEdge_skyscraperObj x hx n
  asIso (localToGlobalEdge (skyscraperObj X x) (skyscraperObj X x) n) ≪≫
    globalSectionsDerivedSheafExtSkyscraperObjIso x hx n

end Degeneration

section Field

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] (x : X) (hx : IsClosed ({x} : Set X))

/-- **Lemma 3.1** (`lem:skyscraper`), the isomorphism.  Let $f \colon X \to
\operatorname{Spec}(k)$ be a scheme of finite type over a field, $x$ a closed point of $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  For every integer $n$ this is a
$k$-linear isomorphism $\operatorname{Hom}(S, S[n]) \cong
\operatorname{Hom}_{D(\mathcal{O}_{X,x})}(\kappa(x), \kappa(x)[n])$, where $k$ acts on the
right-hand side through $k \to \mathcal{O}_{X,x}$.  It is composed of

* $\operatorname{Hom}(S, S[n]) \cong H^n(R\Gamma(X, R\mathcal{H}om(S, S)))$
  (`homologyRΓDerivedSheafHomLinearEquivOverField`, [Stacks, Tag 0B6A]);
* the edge morphism $H^n(R\Gamma(X, R\mathcal{H}om(S, S))) \cong \Gamma(X, \mathcal{E}xt^n(S, S))$
  of the local-to-global Ext spectral sequence, which degenerates, and $\Gamma(X, \mathcal{E}xt^n(S,
  S)) \cong \operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$
  (`homologyRΓDerivedSheafHomSkyscraperObjIso`);
* the description of $\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ by morphisms
  of $D(\mathcal{O}_{X,x})$ (`residueFieldExtLinearEquivExt`).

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
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f
  ModuleCat.linearEquivOfIsoRestrictScalars (Scheme.baseFieldToGlobalFunctions k f)
    (X.presheaf.germ ⊤ x trivial).hom (Scheme.stalkStructureMap_eq_comp k f x)
    (homologyRΓDerivedSheafHomLinearEquivOverField (skyscraperObj X x) (skyscraperObj X x) k f
      n).symm
    (homologyRΓDerivedSheafHomSkyscraperObjIso x hx n) (residueFieldExtLinearEquivExt x n)

include hx in
/-- **Lemma 3.1** (`lem:skyscraper`), the dimension.  Let $f \colon X \to \operatorname{Spec}(k)$
be a scheme of finite type over a field, $x$ a closed point of $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  For every $n \ge 0$, the
$k$-vector space $\operatorname{Hom}(S, S[n])$ is finite-dimensional, and its dimension is
$[\kappa(x) : k]$ times the $n$-th Betti number
$\beta_n^{\mathcal{O}_{X,x}}(\kappa(x))$: the module
$\operatorname{Ext}^n_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ is isomorphic to
$\kappa(x)^{\oplus \beta_n}$ (`IsLocalRing.length_ext_residueField_eq_bettiNumber`), $\kappa(x)$
is a finite extension of $k$ (`AlgebraicGeometry.residueField_finite_of_closed_point`), and
scalars are restricted to $k$ (`Module.finrank_eq_finrank_residueField_mul_of_linearEquiv`).

Source statement: In particular, for every $n\geq 0$, the $k$-dimension of the left-hand side is
$[\kappa(x):k]$ times the $n$-th Betti number of $\kappa(x)$ over $\mathcal{O}_{X,x}$.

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
    have : Module.Finite k (X.residueField x) := residueField_finite_of_closed_point k f x hx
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

end FourierMukai.CompleteIntersection
