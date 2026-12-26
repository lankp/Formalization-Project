/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.SkyscraperSheafExt
public import FourierMukai.ForStacks.AlgebraicGeometry.Cohomology.PushforwardResidueField
public import StacksFrontier.Algebra.Category.ModuleCat.ExtendScalarsAlongSurjection

/-!
# The cohomology of the sheaf Ext of the skyscraper sheaf at a closed point

For a closed point $x$ of a locally Noetherian scheme $X$ with closed immersion
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the cohomology of the sheaves
$\mathcal{E}xt^q(S, S)$: $H^0(X, \mathcal{E}xt^q(S, S)) \cong
\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ and
$H^p(X, \mathcal{E}xt^q(S, S)) = 0$ for $p > 0$, used in the proof of [Lan26l, Lemma 3.1]
(`lem:skyscraper`).

## Main definitions

* `FourierMukai.CompleteIntersection.residueFieldExtIsoExtendScalars`: the module
  $\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ is its tensor product with
  $\kappa(x)$ over $\mathcal{O}_{X,x}$.

## Main results

* `FourierMukai.CompleteIntersection.nonempty_iso_rightDerived_zero_derivedSheafExt_skyscraperObj`:
  $H^0(X, \mathcal{E}xt^q(S, S)) \cong
  \operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$, linear over
  $\Gamma(X, \mathcal{O}_X)$.
* `FourierMukai.CompleteIntersection.isZero_rightDerived_derivedSheafExt_skyscraperObj`:
  $H^p(X, \mathcal{E}xt^q(S, S)) = 0$ for $p > 0$.

## Implementation notes

The derived categories are the standard model.  The cohomology of an $\mathcal{O}_X$-module is
given by the right derived functors of global sections with values in
$\Gamma(X, \mathcal{O}_X)$-modules.  The ring $\Gamma(X, \mathcal{O}_X)$ acts on an
$\mathcal{O}_{X,x}$-module through the germ map.

## References

* [Lan26l], Lemma 3.1
* [Stacks, Tags 01F2, 01XC, 01XB]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X)

/-- For a closed point $x$ of a locally Noetherian scheme $X$, the module
$\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ is annihilated by the maximal ideal
of $\mathcal{O}_{X,x}$: it is the stalk of $\mathcal{E}xt^q(S, S)$ at $x$ by (3.2). -/
theorem maximalIdeal_le_annihilator_residueFieldExt (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≤
      Module.annihilator (X.presheaf.stalk x) (residueFieldExt x q) :=
  (maximalIdeal_le_annihilator_stalk_derivedSheafExt_skyscraperObj x hx q).trans
    (stalkDerivedSheafExtSkyscraperObjIso x hx q).toLinearEquiv.annihilator_eq.le

/-- For a closed point $x$ of a locally Noetherian scheme $X$, the canonical isomorphism
$\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x)) \cong
\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x)) \otimes_{\mathcal{O}_{X,x}}
\kappa(x)$ of $\mathcal{O}_{X,x}$-modules: the module is annihilated by the maximal ideal. -/
def residueFieldExtIsoExtendScalars (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    residueFieldExt x q ≅ (ModuleCat.restrictScalars (X.residue x).hom).obj
      ((ModuleCat.extendScalars (X.residue x).hom).obj (residueFieldExt x q)) :=
  have : IsIso ((ModuleCat.extendRestrictScalarsAdj (X.residue x).hom).unit.app
      (residueFieldExt x q)) :=
    Stacks.ModuleCat.isIso_extendRestrictScalarsAdj_unit_app _ Ideal.Quotient.mk_surjective _
      fun a ha m ↦ Module.mem_annihilator.1 (maximalIdeal_le_annihilator_residueFieldExt x hx q
        (by rwa [← IsLocalRing.ker_residue])) m
  let e : (𝟭 _).obj (residueFieldExt x q) ≅ (ModuleCat.extendScalars (X.residue x).hom ⋙
      ModuleCat.restrictScalars (X.residue x).hom).obj (residueFieldExt x q) :=
    asIso ((ModuleCat.extendRestrictScalarsAdj (X.residue x).hom).unit.app (residueFieldExt x q))
  e

/-- For a closed point $x$ of a locally Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, there is an isomorphism of
$\Gamma(X, \mathcal{O}_X)$-modules $H^0(X, \mathcal{E}xt^q(S, S)) \cong
\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$: by
`derivedSheafExtSkyscraperObjIsoPushforwardTilde` the sheaf is
$(i_x)_*\widetilde{\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))}$, whose
cohomology is computed by the Leray spectral sequence of $i_x$
(`AlgebraicGeometry.nonempty_iso_rightDerived_zero_pushforward_tilde`).

Source statement: $H^0(X,\operatorname{\mathcal{E}\! \mathit{xt}}^q(\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))},\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))}))
\cong\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x),\kappa(x))$. -/
theorem nonempty_iso_rightDerived_zero_derivedSheafExt_skyscraperObj
    (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    Nonempty (((moduleGlobalSections X).rightDerived 0).obj
        (Stacks.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x) (skyscraperObj X x) q) ≅
      (ModuleCat.restrictScalars (X.presheaf.germ ⊤ x trivial).hom).obj (residueFieldExt x q)) := by
  obtain ⟨e⟩ := nonempty_iso_rightDerived_zero_pushforward_tilde x hx
    ((ModuleCat.extendScalars (X.residue x).hom).obj (residueFieldExt x q))
  exact ⟨((moduleGlobalSections X).rightDerived 0).mapIso
      (derivedSheafExtSkyscraperObjIsoPushforwardTilde x hx q) ≪≫ e ≪≫
    ModuleCat.restrictScalarsComp'App (X.presheaf.germ ⊤ x trivial).hom (X.residue x).hom _ rfl _ ≪≫
    (ModuleCat.restrictScalars (X.presheaf.germ ⊤ x trivial).hom).mapIso
      (residueFieldExtIsoExtendScalars x hx q).symm⟩

/-- For a closed point $x$ of a locally Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the cohomology
$H^p(X, \mathcal{E}xt^q(S, S))$ vanishes for $p > 0$: the sheaf is the direct image along the affine
morphism $i_x$ of a quasi-coherent sheaf on $\operatorname{Spec}(\kappa(x))$
(`AlgebraicGeometry.isZero_rightDerived_pushforward_of_isAffine`).

Source statement: $H^p(X,\operatorname{\mathcal{E}\! \mathit{xt}}^q(\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))},\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))})) = 0$ $(p > 0)$. -/
theorem isZero_rightDerived_derivedSheafExt_skyscraperObj (hx : IsClosed ({x} : Set X)) (q : ℤ)
    (p : ℕ) (hp : 0 < p) :
    IsZero (((moduleGlobalSections X).rightDerived p).obj
      (Stacks.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x)
        (skyscraperObj X x) q)) := by
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  let V := (ModuleCat.extendScalars (X.residue x).hom).obj (residueFieldExt x q)
  have : ((tilde.functor (X.residueField x)).obj V).IsQuasicoherent :=
    inferInstanceAs (tilde V).IsQuasicoherent
  exact (isZero_rightDerived_pushforward_of_isAffine (X.fromSpecResidueField x)
    ((tilde.functor (X.residueField x)).obj V) p hp).of_iso
      (((moduleGlobalSections X).rightDerived p).mapIso
        (derivedSheafExtSkyscraperObjIsoPushforwardTilde x hx q))

end FourierMukai.CompleteIntersection
