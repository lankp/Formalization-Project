/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.ResidueField
public import Preliminaries.ModulesOnSites.Sheaf.EtaSheafFunctor
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerRestrictOpen
public import Preliminaries.MoreOnAlgebra.Ext.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.Topology.Dimension.DimensionFunction
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.KernelGlue
public import SchemeTheory.Schemes.Modules.ResidueFieldChart
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExt
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Skyscraper

/-!
# The sheaf Ext of the skyscraper sheaf at a closed point

For a closed point $x$ of a locally Noetherian scheme $X$ with closed immersion
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$, write
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  This file holds the computation of
$\mathcal{E}xt^q(S, S)$ used in the proof of [Lan26l, Lemma 3.1] (`lem:skyscraper`), up to its
description as a direct image from $\operatorname{Spec}(\kappa(x))$, and its vanishing for
$q < 0$.

Throughout, $j \colon U = \operatorname{Spec}(R) \to X$ is an open immersion and $y \in U$ a point
with $x = j(y)$, corresponding to the ideal $\mathfrak{m}$ of $R$.

## Main definitions

* `DCAG.CompleteIntersection.derivedSheafExtSkyscraperObjRestrictIsoTilde`:
  $\mathcal{E}xt^q(S, S)|_U \cong
  \widetilde{\operatorname{Ext}^q_R(R/\mathfrak{m}, R/\mathfrak{m})}$.
* `DCAG.CompleteIntersection.residueFieldExt`: the $\mathcal{O}_{X,x}$-module
  $\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$.
* `DCAG.CompleteIntersection.residueFieldExtLinearEquivExt`: it is the module of
  morphisms $\kappa(x) \to \kappa(x)[q]$ of $D(\mathcal{O}_{X,x})$.
* `DCAG.CompleteIntersection.extendScalarsQuotientIsoResidueFieldStalk`:
  $(R/\mathfrak{m}) \otimes_R R_{\mathfrak{m}} \cong \kappa(x)$.
* `DCAG.CompleteIntersection.stalkDerivedSheafExtSkyscraperObjIso`: the isomorphism
  $\mathcal{E}xt^q(S, S)_x \cong \operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$
  of $\mathcal{O}_{X,x}$-modules (`eq:skyscraper_ext`).
* `DCAG.CompleteIntersection.derivedSheafExtSkyscraperObjIsoPushforwardPullback`:
  $\mathcal{E}xt^q(S, S) \cong (i_x)_*(i_x)^*\mathcal{E}xt^q(S, S)$.
* `DCAG.CompleteIntersection.derivedSheafExtSkyscraperObjIsoPushforwardTilde`: a chosen
  isomorphism $\mathcal{E}xt^q(S, S) \cong
  (i_x)_*\widetilde{\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))}$.

## Main results

* `maximalIdeal_le_annihilator_stalk_derivedSheafExt_skyscraperObj` (namespace
  `DCAG.CompleteIntersection`): the stalk of $\mathcal{E}xt^q(S, S)$ at $x$ is
  annihilated by the maximal ideal.
* `DCAG.CompleteIntersection.isZero_restrictFunctor_derivedSheafExt_skyscraperObj`:
  $\mathcal{E}xt^q(S, S)$ is supported on $\{x\}$.
* `DCAG.CompleteIntersection.annihilatedByKer_derivedSheafExt_skyscraperObj`:
  $\mathcal{E}xt^q(S, S)$ is annihilated by the ideal sheaf of $i_x$.
* `DCAG.CompleteIntersection.isZero_derivedSheafExt_skyscraperObj_of_neg`:
  $\mathcal{E}xt^q(S, S) = 0$ for $q < 0$.

## Implementation notes

The derived categories are the standard model, at which the results of AxiomMath used here are
stated.  The module $\operatorname{Ext}^q_A(M, N)$ is $H^q$ of the derived Hom
`DCAG.DerivedHom.derivedHomAdjunction` of $M$ and $N$ placed in degree zero.  The
$\kappa(x)$-vector space $\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ is the
extension of scalars of this $\mathcal{O}_{X,x}$-module along the residue map; as the module is
annihilated by the maximal ideal, this does not change it.

## References

* [Lan26l], Lemma 3.1
* [Stacks, Tags 01HV, 01I9, 01QY, 08KS, 0A6A]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] AlgebraicGeometry.Scheme.Modules.instIsPrimeAsIdealSpec

noncomputable section

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}} (x : X)

/-- The $\mathcal{O}_{X,x}$-module $\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x),
\kappa(x))$, computed in $D(\mathcal{O}_{X,x})$: the cohomology in degree $q$ of
$R\operatorname{Hom}_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$.  It is an abbreviation, as the
statements on it are statements on the derived Hom of AxiomMath. -/
abbrev residueFieldExt (q : ℤ) : ModuleCat.{u} (X.presheaf.stalk x) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) q).obj
    ((DCAG.DerivedHom.derivedHomAdjunction (R := X.presheaf.stalk x)).hom.obj
      (op ((DerivedCategory.singleFunctor _ 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x)))),
        (DerivedCategory.singleFunctor _ 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x)))))

/-- The module $\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ is the module
of morphisms $\kappa(x) \to \kappa(x)[q]$ of $D(\mathcal{O}_{X,x})$, linearly over
$\mathcal{O}_{X,x}$ (`AlgebraicGeometry.AffineExt.extLinearEquivHomologyDerivedHom`). -/
def residueFieldExtLinearEquivExt (q : ℤ) :
    residueFieldExt x q ≃ₗ[X.presheaf.stalk x]
      DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))))
        ((DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
          (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))))
        q :=
  AlgebraicGeometry.AffineExt.extLinearEquivHomologyDerivedHom (X.presheaf.stalk x) _ _ q

section Chart

variable [IsLocallyNoetherian X] (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j]
  (y : Spec R)

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion into a locally Noetherian
scheme and $y \in U$ a point with $x = j(y)$ closed in $X$, corresponding to the ideal
$\mathfrak{m}$ of $R$; write $S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  This
is the isomorphism $\mathcal{E}xt^q(S, S)|_U \cong
\widetilde{\operatorname{Ext}^q_R(R/\mathfrak{m}, R/\mathfrak{m})}$: display (2.3)
(`derivedSheafExtRestrictIsoTilde`) and $R\Gamma(U, Lj^*S) \cong R/\mathfrak{m}$
(`derivedGlobalSectionsRestrictSkyscraperObjIso`).  The $R$-module on the right is finite
(`DCAG.DerivedHom.finite_homology_derivedHom_quotient`) and annihilated by $\mathfrak{m}$
(`DCAG.DerivedHom.le_annihilator_homology_derivedHom_quotient`).

Source statement: $\operatorname{\mathcal{E}\! \mathit{xt}}^q(\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))},\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))})|_U \cong
\widetilde{\operatorname{Ext}^q_R(R/\mathfrak{m},R/\mathfrak{m})}$. -/
def derivedSheafExtSkyscraperObjRestrictIsoTilde (hy : IsClosed ({j y} : Set X)) (q : ℤ) :
    (Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X (j y))
          (skyscraperObj X (j y)) q) ≅
      (tilde.functor R).obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
          (op ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
              (ModuleCat.of R (R ⧸ y.asIdeal))),
            (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
              (ModuleCat.of R (R ⧸ y.asIdeal))))) :=
  derivedSheafExtRestrictIsoTilde _ _
      (derivedCategoryBBounded_isCoherent_skyscraperObj (j y) hy)
      (derivedCategoryBBounded_isCoherent_skyscraperObj (j y) hy) R j q ≪≫
    (tilde.functor R).mapIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).mapIso
      ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.mapIso
        (Iso.prod (derivedGlobalSectionsRestrictSkyscraperObjIso R j y hy).symm.op
          (derivedGlobalSectionsRestrictSkyscraperObjIso R j y hy))))

/-- In the situation of `derivedSheafExtSkyscraperObjRestrictIsoTilde`, the stalk of
$\mathcal{E}xt^q(S, S)$ at $x = j(y)$ is annihilated by the maximal ideal of
$\mathcal{O}_{X,x}$: the sheaf $\widetilde{\operatorname{Ext}^q_R(R/\mathfrak{m},
R/\mathfrak{m})}$ is annihilated by $\widetilde{\mathfrak{m}}$. -/
theorem maximalIdeal_le_annihilator_stalk_derivedSheafExt_skyscraperObj_of_isOpenImmersion
    (hy : IsClosed ({j y} : Set X)) (q : ℤ) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk (j y)) ≤
      Module.annihilator (X.presheaf.stalk (j y))
        (TopCat.Presheaf.stalk (C := Ab.{u})
          (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X (j y))
            (skyscraperObj X (j y)) q).val.presheaf (j y)) :=
  have := isNoetherianRing_of_isOpenImmersion_spec R j
  Scheme.Modules.maximalIdeal_le_annihilator_stalk_of_le_annihilator R j y _ _
    (derivedSheafExtSkyscraperObjRestrictIsoTilde R j y hy q)
    (DCAG.DerivedHom.le_annihilator_homology_derivedHom_quotient R y.asIdeal q)

end Chart

section Stalk

variable [IsLocallyNoetherian X]

/-- For a closed point $x$ of a locally Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the stalk of $\mathcal{E}xt^q(S, S)$
at $x$ is annihilated by the maximal ideal of $\mathcal{O}_{X,x}$. -/
theorem maximalIdeal_le_annihilator_stalk_derivedSheafExt_skyscraperObj
    (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≤
      Module.annihilator (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u})
          (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x)
            (skyscraperObj X x) q).val.presheaf x) := by
  obtain ⟨R, j, _, y, rfl⟩ := X.exists_Spec_apply_eq x
  exact maximalIdeal_le_annihilator_stalk_derivedSheafExt_skyscraperObj_of_isOpenImmersion R j y
    hx q

end Stalk

section LocalExt

/-- Let $j \colon U = \operatorname{Spec}(R) \to X$ be an open immersion and $y \in U$ a point with
$x = j(y)$, corresponding to the ideal $\mathfrak{m}$ of $R$.  This is the isomorphism of
$R_{\mathfrak{m}}$-modules $(R/\mathfrak{m}) \otimes_R R_{\mathfrak{m}} \cong \kappa(x)$, the ring
$R_{\mathfrak{m}}$ acting on $\kappa(x)$ through $R_{\mathfrak{m}} \cong \mathcal{O}_{X,x}$. -/
def extendScalarsQuotientIsoResidueFieldStalk (R : CommRingCat.{u}) (j : Spec R ⟶ X)
    [IsOpenImmersion j] (y : Spec R) :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R (Localization.AtPrime y.asIdeal))).obj
        (ModuleCat.of R (R ⧸ y.asIdeal)) ≅
      (ModuleCat.restrictScalars (localizationAtPrimeStalkRingEquiv R j y).toRingHom).obj
        (ModuleCat.of (X.presheaf.stalk (j y))
          (IsLocalRing.ResidueField (X.presheaf.stalk (j y)))) :=
  ModuleCat.extendScalarsQuotientIsoResidueField y.asIdeal ≪≫
    ModuleCat.residueFieldIsoRestrictScalars (localizationAtPrimeStalkRingEquiv R j y)

variable [IsLocallyNoetherian X]

/-- **Display (3.2)** (`eq:skyscraper_ext`) on an affine open subset.  Let $j \colon U =
\operatorname{Spec}(R) \to X$ be an open immersion into a locally Noetherian scheme and $y \in U$ a
point with $x = j(y)$ closed in $X$, corresponding to the ideal $\mathfrak{m}$ of $R$; write $S :=
R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$.  This is the isomorphism of
$\mathcal{O}_{X,x}$-modules $\mathcal{E}xt^q(S, S)_x \cong
\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$ induced by the localization from $R$
to $R_{\mathfrak{m}} \cong \mathcal{O}_{X,x}$: the two isomorphisms of (2.4), namely
`stalkDerivedSheafExtIso` and `extendScalarsExtLocalizationIso`, followed by $R\Gamma(U, Lj^*S)
\cong R/\mathfrak{m}$ (`derivedGlobalSectionsRestrictSkyscraperObjIso`) and $(R/\mathfrak{m})
\otimes_R R_{\mathfrak{m}} \cong \kappa(x)$ (`extendScalarsQuotientIsoResidueFieldStalk`). -/
def stalkDerivedSheafExtSkyscraperObjIsoOfIsOpenImmersion (R : CommRingCat.{u}) (j : Spec R ⟶ X)
    [IsOpenImmersion j] (y : Spec R) (hy : IsClosed ({j y} : Set X)) (q : ℤ) :
    (DCAG.ModuleSkyscraper.modulesStalkFunctor X (j y)).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X (j y))
          (skyscraperObj X (j y)) q) ≅ residueFieldExt (j y) q :=
  have hS := derivedCategoryBBounded_isCoherent_skyscraperObj (j y) hy
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat (Localization.AtPrime y.asIdeal)
      y.asIdeal.primeCompl) : (algebraMap R (Localization.AtPrime y.asIdeal)).Flat)
  let G := ModuleCat.extendScalars.{u, u, u} (algebraMap R (Localization.AtPrime y.asIdeal))
  have := RingTheory.TorIndependence.isLeftDerivedFunctor_mapDerivedCategory G
  let e := localizationAtPrimeStalkRingEquiv R j y
  let c := G.mapDerivedCategory.mapIso (derivedGlobalSectionsRestrictSkyscraperObjIso R j y hy) ≪≫
    (G.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (extendScalarsQuotientIsoResidueFieldStalk R j y)
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.app _ ≪≫
    (ModuleCat.restrictScalars e.symm.toRingHom).mapIso
      (stalkDerivedSheafExtIso _ _ hS hS R j q y ≪≫
        extendScalarsExtLocalizationIso _ _ hS hS R j q y G.mapDerivedCategory
          G.mapDerivedCategoryFactors.hom ≪≫
        (DerivedCategory.homologyFunctor _ q).mapIso
          ((DCAG.DerivedHom.derivedHomAdjunction
            (R := Localization.AtPrime y.asIdeal)).hom.mapIso (Iso.prod c.symm.op c))) ≪≫
    (ModuleCat.extendScalarsIsoRestrictScalarsSymm e).symm.app _ ≪≫
    DCAG.DerivedHom.BaseChangeIso.extendScalarsHomologyDerivedHomRestrictScalarsIso e _ _ q

/-- **Display (3.2)** (`eq:skyscraper_ext`), existence: for a closed point $x$ of a locally
Noetherian scheme $X$ and $S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, there is an
isomorphism of $\mathcal{O}_{X,x}$-modules $\mathcal{E}xt^q(S, S)_x \cong
\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$, namely
`stalkDerivedSheafExtSkyscraperObjIsoOfIsOpenImmersion` for an affine open neighborhood of $x$. -/
theorem nonempty_iso_stalk_derivedSheafExt_skyscraperObj (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    Nonempty ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x)
          (skyscraperObj X x) q) ≅ residueFieldExt x q) := by
  obtain ⟨R, j, _, y, rfl⟩ := X.exists_Spec_apply_eq x
  exact ⟨stalkDerivedSheafExtSkyscraperObjIsoOfIsOpenImmersion R j y hx q⟩

/-- **Display (3.2)** (`eq:skyscraper_ext`).  For a closed point $x$ of a locally Noetherian
scheme $X$ and $S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the isomorphism of
$\mathcal{O}_{X,x}$-modules $\mathcal{E}xt^q(S, S)_x \cong
\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))$, the Ext on the right computed in
$D(\mathcal{O}_{X,x})$, for a chosen affine open neighborhood of $x$
(`stalkDerivedSheafExtSkyscraperObjIsoOfIsOpenImmersion`).

Source statement: $(\operatorname{\mathcal{E}\! \mathit{xt}}^q(\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))},\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))}))_x
\cong\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x),\kappa(x))$. -/
def stalkDerivedSheafExtSkyscraperObjIso (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    (DCAG.ModuleSkyscraper.modulesStalkFunctor X x).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x)
          (skyscraperObj X x) q) ≅ residueFieldExt x q :=
  (nonempty_iso_stalk_derivedSheafExt_skyscraperObj x hx q).some

end LocalExt

section Support

/-- For a closed point $x$ of a scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the sheaf $\mathcal{E}xt^q(S, S)$
is supported on $\{x\}$: its restriction to every open subset $V$ not containing $x$ is zero,
as $S|_V = 0$ and $R\mathcal{H}om(S, S)|_V \cong R\mathcal{H}om(S|_V, S|_V)$. -/
theorem isZero_restrictFunctor_derivedSheafExt_skyscraperObj (hx : IsClosed ({x} : Set X))
    (V : X.Opens) (hV : x ∉ V) (q : ℤ) :
    IsZero ((Scheme.Modules.restrictFunctor V.ι).obj
      (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x) (skyscraperObj X x) q)) :=
  have : ((DCAG.SheafOfModules.derivedSheafHom V.toScheme.sheaf).obj
      (op ((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategory.obj
        (skyscraperObj X x)))).Additive :=
    AlgebraicGeometry.RingedSite.additive_derivedSheafHom_obj
      (DCAG.SheafOfModules.ringedSite V.toScheme.sheaf) _
  (((DerivedCategory.homologyFunctor _ q).map_isZero
      ((((DCAG.SheafOfModules.derivedSheafHom V.toScheme.sheaf).obj _).map_isZero
        (isZero_restrictFunctor_mapDerivedCategory_skyscraperObj x hx V hV)).of_iso
          (derivedSheafHomRestrictIso (skyscraperObj X x) (skyscraperObj X x) V.ι))).of_iso
    ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor V.ι)
      q).app
      _).symm)

variable [IsLocallyNoetherian X]

/-- For a closed point $x$ of a locally Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the sheaf $\mathcal{E}xt^q(S, S)$
is annihilated by the ideal sheaf $\mathcal{I}$ of $i_x$: it is supported on $\{x\}$ and its
stalk at $x$ is annihilated by the maximal ideal. -/
theorem annihilatedByKer_derivedSheafExt_skyscraperObj (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    DCAG.ClosedImmersion.AnnihilatedByKer (X.fromSpecResidueField x)
      (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x) (skyscraperObj X x) q) :=
  DCAG.ClosedImmersion.annihilatedByKer_fromSpecResidueField x hx _
    (fun V hV ↦ V.ι_image_top ▸
      DCAG.AlgebraicGeometry.FiniteTypeSubmodule.subsingleton_sections_of_isZero
        (isZero_restrictFunctor_derivedSheafExt_skyscraperObj x hx V hV q) (⊤ : V.toScheme.Opens))
    (maximalIdeal_le_annihilator_stalk_derivedSheafExt_skyscraperObj x hx q)

end Support

section Pushforward

variable [IsLocallyNoetherian X]

/-- For a closed point $x$ of a locally Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the isomorphism
$\mathcal{E}xt^q(S, S) \cong (i_x)_*(i_x)^*\mathcal{E}xt^q(S, S)$ of [Stacks, Tag 01QY]: the unit
of the adjunction, an isomorphism on a module annihilated by the ideal sheaf of $i_x$
(`DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero`, [Stacks, Tag 08KS]). -/
def derivedSheafExtSkyscraperObjIsoPushforwardPullback (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x) (skyscraperObj X x) q ≅
      (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
        ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj
          (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x)
            (skyscraperObj X x) q)) :=
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  let G : X.Modules :=
    DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x) (skyscraperObj X x) q
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
      (X.fromSpecResidueField x)).unit.app G) :=
    DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero (X.fromSpecResidueField x) G
      (annihilatedByKer_derivedSheafExt_skyscraperObj x hx q)
  let e : (𝟭 X.Modules).obj G ≅ (Scheme.Modules.pullback (X.fromSpecResidueField x) ⋙
      Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj G :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction (X.fromSpecResidueField x)).unit.app G)
  e

/-- For a closed point $x$ of a locally Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the pullback of
$\mathcal{E}xt^q(S, S)$ to $\operatorname{Spec}(\kappa(x))$ is the sheaf associated with the
tensor product of its stalk at $x$ with $\kappa(x)$ over $\mathcal{O}_{X,x}$
(`AlgebraicGeometry.Scheme.Modules.pullbackFromSpecResidueFieldIsoTilde` on an affine open
neighborhood of $x$). -/
theorem nonempty_iso_pullback_derivedSheafExt_skyscraperObj (hx : IsClosed ({x} : Set X))
    (q : ℤ) :
    Nonempty ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x)
          (skyscraperObj X x) q) ≅
      (tilde.functor (X.residueField x)).obj
        ((ModuleCat.extendScalars (X.residue x).hom).obj
          (ModuleCat.of (X.presheaf.stalk x)
            (TopCat.Presheaf.stalk (C := Ab.{u})
              (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x)
                (skyscraperObj X x) q).val.presheaf x)))) := by
  obtain ⟨R, j, _, y, rfl⟩ := X.exists_Spec_apply_eq x
  exact ⟨Scheme.Modules.pullbackFromSpecResidueFieldIsoTilde R j y _ _
    (derivedSheafExtSkyscraperObjRestrictIsoTilde R j y hx q)⟩

end Pushforward

/-- For a closed point $x$ of a locally Noetherian scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, a chosen isomorphism
$\mathcal{E}xt^q(S, S) \cong
(i_x)_*\widetilde{\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))}$, where the
tilde is the sheaf on $\operatorname{Spec}(\kappa(x))$ associated with the $\kappa(x)$-vector
space $\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x), \kappa(x))
\otimes_{\mathcal{O}_{X,x}} \kappa(x)$:
it is composed of `derivedSheafExtSkyscraperObjIsoPushforwardPullback`, a chosen isomorphism of
the pullback with the sheaf of the stalk tensored with $\kappa(x)$
(`nonempty_iso_pullback_derivedSheafExt_skyscraperObj`), and
`stalkDerivedSheafExtSkyscraperObjIso` (3.2).

Source statement: $\operatorname{\mathcal{E}\! \mathit{xt}}^q(\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))},\mathbf{R}(i_x)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(x))})
\cong(i_x)_\ast\widetilde{\operatorname{Ext}^q_{\mathcal{O}_{X,x}}(\kappa(x),\kappa(x))}$. -/
def derivedSheafExtSkyscraperObjIsoPushforwardTilde [IsLocallyNoetherian X]
    (hx : IsClosed ({x} : Set X)) (q : ℤ) :
    DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x) (skyscraperObj X x) q ≅
      (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
        ((tilde.functor (X.residueField x)).obj
          ((ModuleCat.extendScalars (X.residue x).hom).obj (residueFieldExt x q))) :=
  derivedSheafExtSkyscraperObjIsoPushforwardPullback x hx q ≪≫
    (Scheme.Modules.pushforward (X.fromSpecResidueField x)).mapIso
      ((nonempty_iso_pullback_derivedSheafExt_skyscraperObj x hx q).some ≪≫
        (tilde.functor (X.residueField x)).mapIso
          ((ModuleCat.extendScalars (X.residue x).hom).mapIso
            (stalkDerivedSheafExtSkyscraperObjIso x hx q)))

/-- For a closed point $x$ of a scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the sheaf $\mathcal{E}xt^q(S, S)$
vanishes for $q < 0$: $S$ is concentrated in degree zero (`isZero_derivedSheafExt` with
$a = b = 0$). -/
theorem isZero_derivedSheafExt_skyscraperObj_of_neg (hx : IsClosed ({x} : Set X)) (q : ℤ)
    (hq : q < 0) :
    IsZero (DCAG.SheafOfModules.derivedSheafExt X.sheaf (skyscraperObj X x)
      (skyscraperObj X x) q) :=
  isZero_derivedSheafExt _ _ 0 0 (fun j hj ↦ isZero_homology_skyscraperObj x hx j hj.ne)
    (fun j hj ↦ isZero_homology_skyscraperObj x hx j hj.ne') q (by lia)

end DCAG.CompleteIntersection
