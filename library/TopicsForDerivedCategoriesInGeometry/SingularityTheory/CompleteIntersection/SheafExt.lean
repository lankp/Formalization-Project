/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineCoherentDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DegreeZeroCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSheafHomOverRing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.DerivedHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.GlobalSections
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing
public import Preliminaries.DerivedCategories.BoundedBelow
public import Preliminaries.MoreOnAlgebra.Duality.DerivedTilde.AffineExtTildeIso
public import Preliminaries.MoreOnAlgebra.Ext.FlatBaseChange
public import SchemeTheory.PropertiesOfSchemes.Noetherian
public import SchemeTheory.Schemes.Modules.StalkTilde
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DerivedSheafHom

/-!
# Derived sheaf Hom and sheaf Ext of bounded coherent complexes

This file describes the sheaves $\mathcal{E}xt^q(E, F)$ on an affine open and their stalks
([Lan26l, Sections 2.5 and 2.6]), for $E, F \in D^b_{\mathrm{coh}}(X)$ on a locally Noetherian
scheme $X$. Throughout, $j \colon U = \operatorname{Spec}(R) \to X$ is an open immersion, $E_U :=
R\Gamma(U, Lj^*E)$, $F_U := R\Gamma(U, Lj^*F)$ and $\operatorname{Ext}^q_R(E_U, F_U) :=
H^q(R\operatorname{Hom}_R(E_U, F_U))$.

## Main definitions

* `DCAG.CompleteIntersection.affineDerivedHomIso`: the isomorphism $R\Gamma(U, R\mathcal{H}om(Lj^*E,
  Lj^*F)) \cong R\operatorname{Hom}_R(E_U, F_U)$.
* `DCAG.CompleteIntersection.derivedGlobalSectionsRestrictDerivedSheafHomIso`: the
  isomorphism $R\Gamma(U, R\mathcal{H}om(E, F)|_U) \cong R\operatorname{Hom}_R(E_U, F_U)$.
* `DCAG.CompleteIntersection.globalSectionsDerivedSheafExtIso`: the isomorphism
  $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Ext}^q_R(E_U, F_U)$.
* `DCAG.CompleteIntersection.globalSectionsDerivedSheafExtLinearEquiv`: the isomorphism
  $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}_{D(R)}(E_U, F_U[q])$.
* `DCAG.CompleteIntersection.globalSectionsDerivedSheafExtHomRestrictLinearEquiv`: the
  isomorphism $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}_{D(U)}(Lj^*E, Lj^*F[q])$.
* `DCAG.CompleteIntersection.derivedSheafExtRestrictIsoTilde`: the isomorphism
  $\mathcal{E}xt^q(E, F)|_U \cong \widetilde{\operatorname{Ext}^q_R(E_U, F_U)}$.
* `DCAG.CompleteIntersection.stalkDerivedSheafExtIso`: for $x \in U$ with prime $\mathfrak{p}$, the
  isomorphism $\mathcal{E}xt^q(E, F)_{j(x)} \cong \operatorname{Ext}^q_R(E_U, F_U) \otimes_R
  R_{\mathfrak{p}}$.
* `DCAG.CompleteIntersection.extendScalarsExtLocalizationIso`: the isomorphism
  $\operatorname{Ext}^q_R(E_U, F_U) \otimes_R R_{\mathfrak{p}} \cong
  \operatorname{Ext}^q_{R_{\mathfrak{p}}}(E_U \otimes_R^L R_{\mathfrak{p}}, F_U \otimes_R^L
  R_{\mathfrak{p}})$.

## Main results

* `DCAG.CompleteIntersection.nonempty_iso_derivedGlobalSections_derivedSheafHom`,
  `DCAG.CompleteIntersection.nonempty_iso_restrictFunctor_derivedSheafExt`,
  `DCAG.CompleteIntersection.nonempty_iso_stalk_derivedSheafExt`,
  `DCAG.CompleteIntersection.nonempty_iso_extendScalars_ext_localization`: the isomorphisms of
  `affineDerivedHomIso`, `derivedSheafExtRestrictIsoTilde`, `stalkDerivedSheafExtIso` and
  `extendScalarsExtLocalizationIso`, as existence statements.
* `DCAG.CompleteIntersection.globalSectionsDerivedSheafExtLinearEquiv_apply`: the last two
  isomorphisms of sections correspond under $R\Gamma(U, -)$.

## Implementation notes

The derived categories are the standard model.  The derived pullback $Lj^*$ along the open immersion
$j$ is the derived functor of the exact restriction functor.  In `stalkDerivedSheafExtIso` the ring
$R_{\mathfrak{p}}$ acts on the stalk at $j(x)$ through $R_{\mathfrak{p}} \cong \mathcal{O}_{U, x}
\cong \mathcal{O}_{X, j(x)}$, and $- \otimes_R^L R_{\mathfrak{p}}$ is any total left derived functor
of extension of scalars.

## References

* [Lan26l], Sections 2.5 and 2.6
* [Stacks, Tag 0A6A]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] AlgebraicGeometry.Scheme.Modules.instIsPrimeAsIdealSpec

noncomputable section

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (E F : DerivedCategory X.Modules)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)
  (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j]

include hE in
/-- For $E \in D^b_{\mathrm{coh}}(X)$ and an open immersion $j \colon U \to X$ from an affine
scheme, $Lj^*E$ lies in $D^b_{\mathrm{coh}}(U)$. -/
theorem derivedCategoryBBounded_isCoherent_restrictFunctor_mapDerivedCategory :
    DerivedCategoryB.derivedCategoryBBounded (fun M : (Spec R).Modules ↦ M.IsCoherent)
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E) :=
  have := isLocallyNoetherian_of_isOpenImmersion j
  have hm := derivedCategoryBMinus_isCoherent_restrictFunctor_mapDerivedCategory j E
    ⟨hE.1.2, hE.2⟩
  have hp := derivedCategoryBPlus_isCoherent_restrictFunctor_mapDerivedCategory j E
    ⟨hE.1.1, hE.2⟩
  ⟨⟨hp.1, hm.1⟩, hm.2⟩

include hE in
/-- For $E \in D^b_{\mathrm{coh}}(X)$, the object $E_U = R\Gamma(U, Lj^*E)$ lies in
$D^b_{\mathrm{coh}}(R)$. -/
theorem derivedCategoryBBounded_finite_derivedGlobalSections_restrict :
    DerivedCategoryB.derivedCategoryBBounded (fun N : ModuleCat.{u} R ↦ Module.Finite R N)
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)) :=
  derivedCategoryBBounded_finite_derivedGlobalSectionsOver
    (derivedCategoryBBounded_isCoherent_restrictFunctor_mapDerivedCategory E hE R j)

include hE in
/-- For $E \in D^b_{\mathrm{coh}}(X)$, the object $E_U = R\Gamma(U, Lj^*E)$ of $D(R)$ is
pseudo-coherent. -/
theorem isPseudoCoherent_derivedGlobalSections_restrict :
    DCAG.PseudoCoherence.IsPseudoCoherent
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)) :=
  have := isNoetherianRing_of_isOpenImmersion_spec R j
  isPseudoCoherent_of_derivedCategoryBBounded_finite
    (derivedCategoryBBounded_finite_derivedGlobalSections_restrict E hE R j)

include hE in
/-- For $E \in D^b_{\mathrm{coh}}(X)$, the object $E_U = R\Gamma(U, Lj^*E)$ of $D(R)$ is bounded
below. -/
theorem plus_derivedGlobalSections_restrict :
    (DerivedCategory.TStructure.t).plus
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)) :=
  DerivedCategoryB.plus_of_isBoundedBelow
    (derivedCategoryBBounded_finite_derivedGlobalSections_restrict E hE R j).1.1

/-- The canonical isomorphism $\widetilde{E_U} \cong Lj^*E$ for $E \in D^b_{\mathrm{coh}}(X)$
and $E_U = R\Gamma(U, Lj^*E)$, given by the adjoint equivalence of [Stacks, Tag 06Z0]. -/
def tildeDerivedGlobalSectionsRestrictIso :
    (tilde.functor R).mapDerivedCategory.obj ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)) ≅
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E :=
  tildeDerivedGlobalSectionsIso R _ (isQuasicoherent_homology_of_derivedCategoryB_isCoherent
    (derivedCategoryBBounded_isCoherent_restrictFunctor_mapDerivedCategory E hE R j).2)

/-- The isomorphism $R\mathcal{H}om(Lj^*E, Lj^*F) \cong \widetilde{R\operatorname{Hom}_R(E_U,
F_U)}$ on $U = \operatorname{Spec}(R)$: the canonical isomorphisms $\widetilde{E_U} \cong Lj^*E$
and $\widetilde{F_U} \cong Lj^*F$ followed by
`AlgebraicGeometry.affinePseudoCoherentDerivedSheafHomIso` ([Stacks, Tag 0A6H] (3)(a)). -/
def derivedSheafHomRestrictIsoTilde :
    ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
        (op ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E))).obj
          ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F) ≅
      (tilde.functor R).mapDerivedCategory.obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
          (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
            (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F))) :=
  ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).mapIso
      (tildeDerivedGlobalSectionsRestrictIso E hE R j).op).app _ ≪≫
    ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj _).mapIso
      (tildeDerivedGlobalSectionsRestrictIso F hF R j).symm ≪≫
    affinePseudoCoherentDerivedSheafHomIso R _ _
      (isPseudoCoherent_derivedGlobalSections_restrict E hE R j)
      (plus_derivedGlobalSections_restrict F hF R j)

/-- **Display (2.1)** (`eq:affine_derived_hom`).  Let $X$ be a locally Noetherian scheme,
$j \colon U = \operatorname{Spec}(R) \to X$ an open immersion and $E, F \in
D^b_{\mathrm{coh}}(X)$; set $E_U := R\Gamma(U, Lj^*E)$ and $F_U := R\Gamma(U, Lj^*F)$.  This is
the isomorphism $R\Gamma(U, R\mathcal{H}om(Lj^*E, Lj^*F)) \cong R\operatorname{Hom}_R(E_U, F_U)$:
derived global sections of `derivedSheafHomRestrictIsoTilde`, followed by
$R\Gamma(U, \widetilde M) \cong M$.

Source statement: $\mathbf{R}\Gamma(U, \operatorname{\mathbb{R}\mathcal{H}\!\mathit{om}}
(\mathbf{L}j^\ast E,\mathbf{L}j^\ast F)) \cong\mathbf{R}\operatorname{Hom}_R(E_U,F_U)$. -/
def affineDerivedHomIso :
    (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E))).obj
            ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)) ≅
      (DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
        (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
            ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
          (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
            ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)) :=
  (derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso
      (derivedSheafHomRestrictIsoTilde E F hE hF R j) ≪≫
    derivedGlobalSectionsTildeIso R _

/-- The isomorphism `affineDerivedHomIso` of (2.1) is $R\mathcal{H}om(Lj^*E, Lj^*F) \cong
R\mathcal{H}om(\widetilde{E_U}, \widetilde{F_U})$ followed by
`AlgebraicGeometry.derivedGlobalSectionsDerivedSheafHomTildeIso`. -/
theorem affineDerivedHomIso_hom :
    (affineDerivedHomIso E F hE hF R j).hom =
      (derivedGlobalSectionsOver (𝟙 (Spec R))).map
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).map
            (tildeDerivedGlobalSectionsRestrictIso E hE R j).hom.op).app _ ≫
          ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj _).map
            (tildeDerivedGlobalSectionsRestrictIso F hF R j).inv) ≫
        (derivedGlobalSectionsDerivedSheafHomTildeIso R _ _
          (isPseudoCoherent_derivedGlobalSections_restrict E hE R j)
          (plus_derivedGlobalSections_restrict F hF R j)).hom := by
  rw [derivedGlobalSectionsDerivedSheafHomTildeIso_hom]
  refine (Category.assoc _ _ _).symm.trans ?_ |>.symm
  refine congrArg (fun y ↦ y ≫ (derivedGlobalSectionsTildeIso R _).hom) ?_
  refine (Functor.map_comp _ _ _).symm.trans ?_
  exact congrArg (derivedGlobalSectionsOver (𝟙 (Spec R))).map (Category.assoc _ _ _)

include hE hF in
/-- **Display (2.1)** (`eq:affine_derived_hom`), existence: for a locally Noetherian scheme $X$, an
open immersion $j \colon U = \operatorname{Spec}(R) \to X$ and $E, F \in D^b_{\mathrm{coh}}(X)$,
there is an isomorphism $R\Gamma(U, R\mathcal{H}om(Lj^*E, Lj^*F)) \cong
R\operatorname{Hom}_R(E_U, F_U)$, namely `affineDerivedHomIso`. -/
theorem nonempty_iso_derivedGlobalSections_derivedSheafHom :
    Nonempty ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E))).obj
            ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)) ≅
      (DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
        (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
            ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
          (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
            ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F))) :=
  ⟨affineDerivedHomIso E F hE hF R j⟩

section AffineSheafExt

include hE hF in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ and an open immersion $j \colon U =
\operatorname{Spec}(R) \to X$, the cohomology sheaves of $R\mathcal{H}om(E, F)|_U$ are
quasi-coherent: they are the restrictions of the coherent sheaves $\mathcal{E}xt^q(E, F)$. -/
theorem isQuasicoherent_homology_restrictFunctor_derivedSheafHom (q : ℤ) :
    ((DerivedCategory.homologyFunctor (Spec R).Modules q).obj
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))).IsQuasicoherent :=
  have := isLocallyNoetherian_of_isOpenImmersion j
  have : ((DerivedCategory.homologyFunctor (Spec R).Modules q).obj
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))).IsCoherent :=
    isCoherent_of_modulesIso
      ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j)
        q).app
        _).symm
      (isCoherent_restrict_of_isOpenImmersion j _ (isCoherent_derivedSheafExt E F hE hF q))
  SheafOfModules.isQuasicoherent_of_isCoherent _

include hE hF in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ and an open immersion $j \colon U =
\operatorname{Spec}(R) \to X$, the sheaf $\mathcal{E}xt^q(E, F)|_U$ is quasi-coherent. -/
theorem isQuasicoherent_restrictFunctor_derivedSheafExt (q : ℤ) :
    ((Scheme.Modules.restrictFunctor j).obj
      (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)).IsQuasicoherent :=
  have := isCoherent_derivedSheafExt E F hE hF q
  have : (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_of_isCoherent _
  Scheme.Modules.isQuasicoherent_restrictFunctor j _

/-- **Display (2.1)** (`eq:affine_derived_hom`) for $R\mathcal{H}om(E, F)|_U$: the isomorphism
$R\Gamma(U, R\mathcal{H}om(E, F)|_U) \cong R\operatorname{Hom}_R(E_U, F_U)$, the composite of
derived global sections of $R\mathcal{H}om(E, F)|_U \cong R\mathcal{H}om(Lj^*E, Lj^*F)$, namely
`derivedSheafHomRestrictIso` ([Stacks, Tag 08DL]), and `affineDerivedHomIso`. -/
def derivedGlobalSectionsRestrictDerivedSheafHomIso :
    (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj
          (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)) ≅
      (DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
        (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
            ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
          (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
            ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)) :=
  (derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso (derivedSheafHomRestrictIso E F j) ≪≫
    affineDerivedHomIso E F hE hF R j

/-- **The display before (2.3)** (`eq:affine_sheaf_ext`).  Let $X$ be a locally Noetherian scheme,
$j \colon U = \operatorname{Spec}(R) \to X$ an open immersion and $E, F \in
D^b_{\mathrm{coh}}(X)$; set $E_U := R\Gamma(U, Lj^*E)$ and $F_U := R\Gamma(U, Lj^*F)$.  This is
the isomorphism of $R$-modules $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong
H^q(R\operatorname{Hom}_R(E_U, F_U))$, the composite of

* $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong H^q(R\Gamma(U, R\mathcal{H}om(E, F)|_U))$: restriction
  to $U$ is exact, and the cohomology of $R\Gamma(U, -)$ of an object with quasi-coherent
  cohomology is the sections of its cohomology sheaves
  (`AlgebraicGeometry.homologyDerivedGlobalSectionsQuasicoherentObjIso`, by [Stacks, Tags 01XB,
  06Z0]);
* $H^q(R\Gamma(U, R\mathcal{H}om(E, F)|_U)) \cong H^q(R\operatorname{Hom}_R(E_U, F_U))$, by
  `derivedGlobalSectionsRestrictDerivedSheafHomIso`, which is (2.1).

Source statement: $\Gamma(U,\operatorname{\mathcal{E}\!\mathit{xt}}^q (E,F))
\cong H^q\!(\mathbf{R}\Gamma(U,\operatorname{\mathbb{R}\mathcal{H}\!\mathit{om}} (E,F)|_U))
\cong H^q(\mathbf{R}\operatorname{Hom}_R(E_U,F_U)) =\operatorname{Ext}^q_R(E_U,F_U)$. -/
def globalSectionsDerivedSheafExtIso (q : ℤ) :
    (globalSectionsOver (𝟙 (Spec R))).obj ((Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
          (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
            (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F))) :=
  (globalSectionsOver (𝟙 (Spec R))).mapIso
      ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j)
        q).app
        _).symm ≪≫
    (homologyDerivedGlobalSectionsQuasicoherentObjIso R q
      ⟨_, isQuasicoherent_homology_restrictFunctor_derivedSheafHom E F hE hF R j⟩).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).mapIso
      (derivedGlobalSectionsRestrictDerivedSheafHomIso E F hE hF R j)

/-- Let $X$ be a locally Noetherian scheme, $j \colon U = \operatorname{Spec}(R) \to X$ an open
immersion and $E, F \in D^b_{\mathrm{coh}}(X)$; set $E_U := R\Gamma(U, Lj^*E)$ and
$F_U := R\Gamma(U, Lj^*F)$.  This is the isomorphism of $R$-modules $\Gamma(U,
\mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}_{D(R)}(E_U, F_U[q])$:
`globalSectionsDerivedSheafExtIso` followed by the identification
$H^q(R\operatorname{Hom}_R(E_U, F_U)) \cong \operatorname{Hom}_{D(R)}(E_U, F_U[q])$
(`AlgebraicGeometry.homologyDerivedHomLinearEquiv`). -/
def globalSectionsDerivedSheafExtLinearEquiv (q : ℤ) :
    (globalSectionsOver (𝟙 (Spec R))).obj ((Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)) ≃ₗ[R]
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
          ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E) ⟶
        ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
          ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F))⟦q⟧) :=
  (globalSectionsDerivedSheafExtIso E F hE hF R j q).toLinearEquiv.trans
    (homologyDerivedHomLinearEquiv R _ _
      (isPseudoCoherent_derivedGlobalSections_restrict E hE R j)
      (plus_derivedGlobalSections_restrict F hF R j) q)

/-- Let $X$ be a locally Noetherian scheme, $j \colon U = \operatorname{Spec}(R) \to X$ an open
immersion and $E, F \in D^b_{\mathrm{coh}}(X)$.  This is the isomorphism of $R$-modules $\Gamma(U,
\mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}_{D(U)}(Lj^*E, Lj^*F[q])$, the composite of

* $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong H^q(R\Gamma(U, R\mathcal{H}om(E, F)|_U))$: restriction
  to $U$ is exact, and the cohomology of $R\Gamma(U, -)$ of an object with quasi-coherent
  cohomology is the sections of its cohomology sheaves
  (`AlgebraicGeometry.homologyDerivedGlobalSectionsQuasicoherentObjIso`, by [Stacks, Tags 01XB,
  06Z0]);
* $R\mathcal{H}om(E, F)|_U \cong R\mathcal{H}om(Lj^*E, Lj^*F)$, namely
  `derivedSheafHomRestrictIso` ([Stacks, Tag 08DL]);
* $H^q(R\Gamma(U, R\mathcal{H}om(Lj^*E, Lj^*F))) \cong \operatorname{Hom}_{D(U)}(Lj^*E, Lj^*F[q])$,
  namely `AlgebraicGeometry.homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv`
  ([Stacks, Tag 0B6A]). -/
def globalSectionsDerivedSheafExtHomRestrictLinearEquiv (q : ℤ) :
    letI := Scheme.linearOver (A := R) (𝟙 (Spec R))
    (globalSectionsOver (𝟙 (Spec R))).obj ((Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)) ≃ₗ[R]
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E ⟶
        ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)⟦q⟧) :=
  letI := Scheme.linearOver (A := R) (𝟙 (Spec R))
  ((globalSectionsOver (𝟙 (Spec R))).mapIso
      ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j)
        q).app
        _).symm ≪≫
    (homologyDerivedGlobalSectionsQuasicoherentObjIso R q
      ⟨_, isQuasicoherent_homology_restrictFunctor_derivedSheafHom E F hE hF R j⟩).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).mapIso
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso
        (derivedSheafHomRestrictIso E F j))).toLinearEquiv.trans
    (homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv (A := R) (𝟙 (Spec R)) _ _ q)

/-- The isomorphism `globalSectionsDerivedSheafExtHomRestrictLinearEquiv` as the composite of its
three steps. -/
theorem globalSectionsDerivedSheafExtHomRestrictLinearEquiv_apply (q : ℤ)
    (s : (globalSectionsOver (𝟙 (Spec R))).obj ((Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q))) :
    globalSectionsDerivedSheafExtHomRestrictLinearEquiv E F hE hF R j q s =
    homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv (A := R) (𝟙 (Spec R)) _ _ q
      (((homologyDerivedGlobalSectionsQuasicoherentObjIso R q
          ⟨_, isQuasicoherent_homology_restrictFunctor_derivedSheafHom E F hE hF R j⟩).inv ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).map
          ((derivedGlobalSectionsOver (𝟙 (Spec R))).map (derivedSheafHomRestrictIso E F j).hom)).hom
        (((globalSectionsOver (𝟙 (Spec R))).map
          ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j)
            q).app
            (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).inv).hom s)) :=
  rfl

/-- The isomorphism `globalSectionsDerivedSheafExtLinearEquiv` is $R\Gamma(U, -)$ applied to the
morphism $Lj^*E \to Lj^*F[q]$ given by
`globalSectionsDerivedSheafExtHomRestrictLinearEquiv`. -/
theorem globalSectionsDerivedSheafExtLinearEquiv_apply (q : ℤ)
    (σ : (globalSectionsOver (𝟙 (Spec R))).obj ((Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q))) :
    globalSectionsDerivedSheafExtLinearEquiv E F hE hF R j q σ =
      (derivedGlobalSectionsOver (𝟙 (Spec R))).map
          (globalSectionsDerivedSheafExtHomRestrictLinearEquiv E F hE hF R j q σ) ≫
        ((derivedGlobalSectionsOver (𝟙 (Spec R))).commShiftIso q).hom.app _ := by
  let y := (homologyDerivedGlobalSectionsQuasicoherentObjIso R q
      ⟨_, isQuasicoherent_homology_restrictFunctor_derivedSheafHom E F hE hF R j⟩).inv.hom
    (((globalSectionsOver (𝟙 (Spec R))).map
      ((CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j)
        q).app
        (((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).inv).hom σ)
  let z := ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).map
    ((derivedGlobalSectionsOver (𝟙 (Spec R))).map (derivedSheafHomRestrictIso E F j).hom)).hom y
  have h1 : (globalSectionsDerivedSheafExtIso E F hE hF R j q).toLinearEquiv σ =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).map
        (affineDerivedHomIso E F hE hF R j).hom).hom z :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).map_comp
        ((derivedGlobalSectionsOver (𝟙 (Spec R))).map (derivedSheafHomRestrictIso E F j).hom)
        (affineDerivedHomIso E F hE hF R j).hom)) y
  have h2 := homologyDerivedHomLinearEquiv_map_derivedSheafHom R _ _
    (isQuasicoherent_homology_of_derivedCategoryB_isCoherent
      (derivedCategoryBBounded_isCoherent_restrictFunctor_mapDerivedCategory E hE R j).2)
    (isQuasicoherent_homology_of_derivedCategoryB_isCoherent
      (derivedCategoryBBounded_isCoherent_restrictFunctor_mapDerivedCategory F hF R j).2)
    (isPseudoCoherent_derivedGlobalSections_restrict E hE R j)
    (plus_derivedGlobalSections_restrict F hF R j) q z
  refine (congrArg (homologyDerivedHomLinearEquiv R _ _ _ _ q) (h1.trans ?_)).trans h2
  exact congrArg (fun y ↦ ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).map y).hom z)
    (affineDerivedHomIso_hom E F hE hF R j)

/-- **Display (2.3)** (`eq:affine_sheaf_ext`).  Let $X$ be a locally Noetherian scheme,
$j \colon U = \operatorname{Spec}(R) \to X$ an open immersion and $E, F \in
D^b_{\mathrm{coh}}(X)$; set $E_U := R\Gamma(U, Lj^*E)$ and $F_U := R\Gamma(U, Lj^*F)$.  This is
the isomorphism $\mathcal{E}xt^q(E, F)|_U \cong \widetilde{\operatorname{Ext}^q_R(E_U, F_U)}$,
where $\operatorname{Ext}^q_R(E_U, F_U) = H^q(R\operatorname{Hom}_R(E_U, F_U))$: the
quasi-coherent sheaf $\mathcal{E}xt^q(E, F)|_U$ is the sheaf associated with its module of
sections, which is computed by `globalSectionsDerivedSheafExtIso`.

Source statement: $\operatorname{\mathcal{E}\!\mathit{xt}}^q (E,F)|_U
\cong\widetilde{\operatorname{Ext}^q_R(E_U,F_U)}$. -/
def derivedSheafExtRestrictIsoTilde (q : ℤ) :
    (Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q) ≅
      (tilde.functor R).obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
          (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
            (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)))) :=
  have := isQuasicoherent_restrictFunctor_derivedSheafExt E F hE hF R j q
  (asIso ((Scheme.Modules.restrictFunctor j).obj
      (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)).fromTildeΓ).symm ≪≫
    (tilde.functor R).mapIso (globalSectionsDerivedSheafExtIso E F hE hF R j q)

include hE hF in
/-- **Display (2.3)** (`eq:affine_sheaf_ext`), existence: for a locally Noetherian scheme $X$, an
open immersion $j \colon U = \operatorname{Spec}(R) \to X$ and $E, F \in D^b_{\mathrm{coh}}(X)$,
there is an isomorphism $\mathcal{E}xt^q(E, F)|_U \cong \widetilde{\operatorname{Ext}^q_R(E_U,
F_U)}$, namely `derivedSheafExtRestrictIsoTilde`. -/
theorem nonempty_iso_restrictFunctor_derivedSheafExt (q : ℤ) :
    Nonempty ((Scheme.Modules.restrictFunctor j).obj
        (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q) ≅
      (tilde.functor R).obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
          (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
            (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F))))) :=
  ⟨derivedSheafExtRestrictIsoTilde E F hE hF R j q⟩

end AffineSheafExt

section StalkSheafExt

variable (q : ℤ) (x : Spec R)

/-- **Display (2.4)** (`eq:stalk_ext`), the first isomorphism.  Let $X$ be a locally Noetherian
scheme, $j \colon U = \operatorname{Spec}(R) \to X$ an open immersion, $E, F \in
D^b_{\mathrm{coh}}(X)$ and $x \in U$ with prime $\mathfrak{p} \subseteq R$; set $E_U := R\Gamma(U,
Lj^*E)$ and $F_U := R\Gamma(U, Lj^*F)$.  This is the isomorphism of $R_{\mathfrak{p}}$-modules
$\mathcal{E}xt^q(E, F)_{j(x)} \cong \operatorname{Ext}^q_R(E_U, F_U) \otimes_R R_{\mathfrak{p}}$,
the ring $R_{\mathfrak{p}}$ acting on the stalk through $R_{\mathfrak{p}} \cong
\mathcal{O}_{U, x} \cong \mathcal{O}_{X, j(x)}$: the stalkwise localization
`AlgebraicGeometry.Scheme.Modules.stalkIsoExtendScalarsLocalization` relative to
`derivedSheafExtRestrictIsoTilde` (2.3).

Source statement: $(\operatorname{\mathcal{E}\!\mathit{xt}}^q(E,F))_x
\cong\operatorname{Ext}^q_R(E_U,F_U)\otimes_R R_{\mathfrak{p}}$. -/
def stalkDerivedSheafExtIso :
    (ModuleCat.restrictScalars ((Spec.stalkIso R x).inv ≫ inv (j.stalkMap x)).hom).obj
        (ModuleCat.of (X.presheaf.stalk (j x))
          (TopCat.Presheaf.stalk (C := Ab.{u})
            (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q).val.presheaf (j x))) ≅
      (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime x.asIdeal))).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
          ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
            (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
                ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
              (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
                ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)))) :=
  Scheme.Modules.stalkIsoExtendScalarsLocalization R j
    (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q) _
    (derivedSheafExtRestrictIsoTilde E F hE hF R j q) x

include hE hF in
/-- **Display (2.4)** (`eq:stalk_ext`), the first isomorphism, existence: there is an
isomorphism of $R_{\mathfrak{p}}$-modules $\mathcal{E}xt^q(E, F)_{j(x)} \cong
\operatorname{Ext}^q_R(E_U, F_U) \otimes_R R_{\mathfrak{p}}$, namely `stalkDerivedSheafExtIso`. -/
theorem nonempty_iso_stalk_derivedSheafExt :
    Nonempty ((ModuleCat.restrictScalars
          ((Spec.stalkIso R x).inv ≫ inv (j.stalkMap x)).hom).obj
        (ModuleCat.of (X.presheaf.stalk (j x))
          (TopCat.Presheaf.stalk (C := Ab.{u})
            (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q).val.presheaf (j x))) ≅
      (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime x.asIdeal))).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
          ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
            (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
                ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
              (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
                ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F))))) :=
  ⟨stalkDerivedSheafExtIso E F hE hF R j q x⟩

variable (L : DerivedCategory (ModuleCat.{u} R) ⥤
    DerivedCategory (ModuleCat.{u} (Localization.AtPrime x.asIdeal)))
  (comparison : DerivedCategory.Q ⋙ L ⟶
    (ModuleCat.extendScalars.{u, u, u}
      (algebraMap R (Localization.AtPrime x.asIdeal))).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [L.IsLeftDerivedFunctor comparison
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))]

/-- **Display (2.4)** (`eq:stalk_ext`), the second isomorphism.  In the situation of
`stalkDerivedSheafExtIso`, this is the isomorphism of $R_{\mathfrak{p}}$-modules
$\operatorname{Ext}^q_R(E_U, F_U) \otimes_R R_{\mathfrak{p}} \cong
\operatorname{Ext}^q_{R_{\mathfrak{p}}}(E_U \otimes_R^L R_{\mathfrak{p}},
F_U \otimes_R^L R_{\mathfrak{p}})$ of [Stacks, Tag 0A6A]
(`DCAG.DerivedHom.BaseChangeIso.extendScalarsHomologyDerivedHomIso`):
$R \to R_{\mathfrak{p}}$ is flat, $E_U$ is pseudo-coherent and $F_U$ is bounded below.  Here
$- \otimes_R^L R_{\mathfrak{p}}$ is any total left derived functor `L` of extension of scalars,
for instance `CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars`.

Source statement: $\operatorname{Ext}^q_R(E_U,F_U)\otimes_R R_{\mathfrak{p}}
\cong\operatorname{Ext}^q_{R_{\mathfrak{p}}}(E_U\otimes_R^{\mathbf{L}}R_{\mathfrak{p}},
F_U\otimes_R^{\mathbf{L}}R_{\mathfrak{p}})$. -/
def extendScalarsExtLocalizationIso :
    (ModuleCat.extendScalars (algebraMap R (Localization.AtPrime x.asIdeal))).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
          ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
            (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
                ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
              (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
                ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)))) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime x.asIdeal)) q).obj
        ((DCAG.DerivedHom.derivedHomAdjunction
            (R := Localization.AtPrime x.asIdeal)).hom.obj
          (op (L.obj ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E))),
            L.obj ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)))) :=
  DCAG.DerivedHom.BaseChangeIso.extendScalarsHomologyDerivedHomIso
    (algebraMap R (Localization.AtPrime x.asIdeal))
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ x.asIdeal.primeCompl))
    L comparison _ _ (isPseudoCoherent_derivedGlobalSections_restrict E hE R j)
    (plus_derivedGlobalSections_restrict F hF R j) q

include hE hF comparison in
/-- **Display (2.4)** (`eq:stalk_ext`), the second isomorphism, existence: there is an
isomorphism of $R_{\mathfrak{p}}$-modules $\operatorname{Ext}^q_R(E_U, F_U) \otimes_R
R_{\mathfrak{p}} \cong \operatorname{Ext}^q_{R_{\mathfrak{p}}}(E_U \otimes_R^L R_{\mathfrak{p}},
F_U \otimes_R^L R_{\mathfrak{p}})$, namely `extendScalarsExtLocalizationIso`. -/
theorem nonempty_iso_extendScalars_ext_localization :
    Nonempty ((ModuleCat.extendScalars (algebraMap R (Localization.AtPrime x.asIdeal))).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).obj
          ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj
            (op ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
                ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)),
              (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
                ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)))) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime x.asIdeal)) q).obj
        ((DCAG.DerivedHom.derivedHomAdjunction
            (R := Localization.AtPrime x.asIdeal)).hom.obj
          (op (L.obj ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E))),
            L.obj ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
              ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F))))) :=
  ⟨extendScalarsExtLocalizationIso E F hE hF R j q x L comparison⟩

end StalkSheafExt

end DCAG.CompleteIntersection
