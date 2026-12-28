/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.SheafExtBaseChange
public import FourierMukai.ForStacks.Homology.Tor.DerivedExtensionScalarsAdjunction

/-!
# The restriction of $R\Gamma(U, E|_U)$ to a smaller affine open subset: definition

For affine open subsets $U' \subseteq U$ of a scheme $X$ and $E \in D(X)$, the restriction
$R\Gamma(U, E|_U) \to R\Gamma(U', E|_{U'})$, on which the statements of [Lan26l, Lemma 5.2
(`lem:global_hoch`) and Proposition 5.3 (`prop:coherent_over_sym`)] rest.

## Main definitions

* `FourierMukai.CompleteIntersection.derivedSectionsChartRestrict`: the restriction.  It is
  natural in $E$ (`derivedSectionsChartRestrict_naturality`), and its transpose
  $R' \otimes^{\mathbf{L}}_R E_U \to E_{U'}$ is an isomorphism for $E$ with quasi-coherent
  cohomology (`isIso_derivedSectionsChartBaseChange_app`).

## References

* [Lan26l], Lemma 5.2 (`lem:global_hoch`)
-/

@[expose] public section

open CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)
open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

variable {X : Scheme.{u}} {R R' : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
  (j' : Spec R' ⟶ X) [IsOpenImmersion j'] (a : R ⟶ R') (ha : Spec.map a ≫ j = j')

/-- For affine open subsets $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ of
$X$ and $E \in D(X)$, the restriction $E_U \to E_{U'}$ in $D(R)$: the transpose of the base change
map $R' \otimes^{\mathbf{L}}_R E_U \to E_{U'}$. -/
def derivedSectionsChartRestrict (E : DerivedCategory X.Modules) :
    (derivedSectionsChart j).obj E ⟶
      (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategory.obj
        ((derivedSectionsChart j').obj E) :=
  (totalDerivedExtensionScalarsAdjunction a.hom).homEquiv _ _
    ((derivedSectionsChartBaseChange j j' a ha).app E)

end FourierMukai.CompleteIntersection
