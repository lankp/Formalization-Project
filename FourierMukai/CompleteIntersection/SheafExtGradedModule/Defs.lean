/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.AlgebraicGeometry.SectionsAlgebra
public import Mathlib.AlgebraicGeometry.AffineScheme
public import StacksFrontier.AlgebraicGeometry.DerivedGlobalSections
public import StacksFrontier.AlgebraicGeometry.DerivedQCoh.EventualExtVanishing
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictExact
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.ExtSheaves

/-!
# The charts of the affine open subsets of a scheme: definitions

The definitions, besides those of the other `Defs` files, on which the statements of
[Lan26l, Lemma 5.2 (`lem:global_hoch`) and Proposition 5.3 (`prop:coherent_over_sym`)] rest.

## Main definitions

* `FourierMukai.CompleteIntersection.affineChart`: the open immersion
  $\operatorname{Spec}(\Gamma(U, \mathcal{O}_X)) \to X$ of an affine open subset $U$.
* `FourierMukai.CompleteIntersection.restrictionHom`: the restriction map
  $\Gamma(U, \mathcal{O}_X) \to \Gamma(U', \mathcal{O}_X)$.
* `FourierMukai.CompleteIntersection.derivedSectionsChart`: the functor
  $E \mapsto R\Gamma(U, Lj^*E)$ to $D(R)$ for an open immersion
  $j \colon U = \operatorname{Spec}(R) \to X$.
* `FourierMukai.CompleteIntersection.sheafExtModule`: the module $\mathcal{E}xt^q(E, F)$.

## References

* [Lan26l], Lemma 5.2 (`lem:global_hoch`)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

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
  Stacks.SheafOfModules.derivedSheafExt X.sheaf E F q

end FourierMukai.CompleteIntersection
