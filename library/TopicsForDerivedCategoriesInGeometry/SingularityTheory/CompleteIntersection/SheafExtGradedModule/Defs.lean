/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.DerivedCategories.Generators
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EventualExtVanishing
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtSheaves
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import SchemeTheory.Schemes.SectionsAlgebra

/-!
# The charts of the affine open subsets of a scheme: definitions

The definitions, besides those of the other `Defs` files, on which the statements of
[Lan26l, Lemma 5.2 (`lem:global_hoch`) and Proposition 5.3 (`prop:coherent_over_sym`)] rest.

## Main definitions

* `DCAG.CompleteIntersection.affineChart`: the open immersion
  $\operatorname{Spec}(\Gamma(U, \mathcal{O}_X)) \to X$ of an affine open subset $U$.
* `DCAG.CompleteIntersection.restrictionHom`: the restriction map
  $\Gamma(U, \mathcal{O}_X) \to \Gamma(U', \mathcal{O}_X)$.
* `DCAG.CompleteIntersection.derivedSectionsChart`: the functor
  $E \mapsto R\Gamma(U, Lj^*E)$ to $D(R)$ for an open immersion
  $j \colon U = \operatorname{Spec}(R) \to X$.
* `DCAG.CompleteIntersection.sheafExtModule`: the module $\mathcal{E}xt^q(E, F)$.

## References

* [Lan26l], Lemma 5.2 (`lem:global_hoch`)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}}

/-- The open immersion $\operatorname{Spec}(\Gamma(U, \mathcal{O}_X)) \to X$ of an affine open
subset, with source the spectrum in the form of the charts of `sectionsChart`. -/
def affineChart {U : X.Opens} (hU : IsAffineOpen U) : Spec (.of Γ(X, U)) ⟶ X :=
  hU.fromSpec

/-- The morphism `affineChart` is an open immersion. -/
instance instIsOpenImmersionAffineChart {U : X.Opens} (hU : IsAffineOpen U) :
    IsOpenImmersion (affineChart hU) :=
  inferInstanceAs (IsOpenImmersion hU.fromSpec)

/-- The restriction map $\Gamma(U, \mathcal{O}_X) \to \Gamma(U', \mathcal{O}_X)$.  It is an
abbreviation, which fixes the type. -/
abbrev restrictionHom {U U' : X.Opens} (h : U' ≤ U) :
    CommRingCat.of Γ(X, U) ⟶ CommRingCat.of Γ(X, U') :=
  CommRingCat.ofHom (X.presheaf.map (homOfLE h).op).hom

/-- For an open immersion $j \colon U = \operatorname{Spec}(R) \to X$, the functor $E \mapsto E_U =
R\Gamma(U, Lj^*E)$ to $D(R)$.  It is an abbreviation so that the lemmas on its two factors apply. -/
abbrev derivedSectionsChart {X : Scheme.{u}} {R : CommRingCat.{u}} (j : Spec R ⟶ X)
    [IsOpenImmersion j] : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (Scheme.Modules.restrictFunctor j).mapDerivedCategory ⋙ derivedGlobalSectionsOver (𝟙 (Spec R))

/-- The sheaf $\mathcal{E}xt^q(E, F)$ as a module on the scheme $X$.  It is an abbreviation, which
fixes the type. -/
abbrev sheafExtModule {X : Scheme.{u}} (E F : DerivedCategory X.Modules) (q : ℤ) : X.Modules :=
  DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q

end DCAG.CompleteIntersection
