/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupport.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtSheaves
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Defs
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.MorphismsOfSchemes.LocalCompleteIntersection.Defs

/-!
# The definitions of local complete intersections that the statements of [Lan26l] use

The vocabulary of the statements of [Lan26l] on schemes: the definitions those statements
mention, and nothing else.  Their API is in
`library/SchemeTheory/MorphismsOfSchemes/LocalCompleteIntersection.lean` and
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/DerivedSupport.lean`, which
import this file.

## Main definitions

* `DCAG.CompleteIntersection.skyscraperObj`: the object
  $\mathbf{R}(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ of $D(X)$.
* `DCAG.CompleteIntersection.derivedPushforwardStructureSheaf`: the object
  $\mathbf{R}i_*\mathcal{O}_Z$ of $D(Y)$ for a morphism $i \colon Z \to Y$.
* `DCAG.CompleteIntersection.hochschildSheaf`: the module
  $\Delta^*\mathcal{E}xt^2(\mathbf{R}\Delta_*\mathcal{O}_X, \mathbf{R}\Delta_*\mathcal{O}_X)$ on $X$
  for the diagonal $\Delta$ of a morphism $X \to S$.
* `DCAG.CompleteIntersection.AreFourierMukaiPartners`: Fourier–Mukai $S$-partners.

## Implementation notes

Complete intersections over a field are AxiomMath's `IsCompleteIntersection` (Stacks, Tag 00SD),
complete intersection local rings are AxiomMath's
`LocalCompleteIntersection.IsCompleteIntersectionRing` (Stacks, Tag 09Q3 (1)), and the support of
a module is AxiomMath's `SheafOfModules.supp` (Stacks, Tag 056J).  The integral transform with a
kernel is AxiomMath's `AlgebraicGeometry.fourierMukai` (Stacks, Tag 0FYQ), and
$D^b_{\mathrm{coh}}$ is AxiomMath's `AlgebraicGeometry.boundedCoherentDerived`.  The derived
category of `X.Modules` is taken in its standard model, as in AxiomMath.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.2, §2.4, §2.7,
  Lemma 3.1 and Lemma 5.2.
* [Stacks Project, Tags 00SD, 09Q3, 0FYQ](https://stacks.math.columbia.edu)
-/

@[expose] public section

open CategoryTheory

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

namespace DCAG.CompleteIntersection

open _root_.AlgebraicGeometry

/-- The object $Ri_*\mathcal{O}_Z$ of $D(Y)$ for a morphism $i \colon Z \to Y$. -/
noncomputable def derivedPushforwardStructureSheaf {Z Y : Scheme.{u}} (i : Z ⟶ Y) :
    DerivedCategory Y.Modules :=
  (derivedPushforwardModules i).obj ((DerivedCategory.singleFunctor _ 0).obj
    (SheafOfModules.unit Z.ringCatSheaf))

/-- The object $\mathbf{R}(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ of $D(X)$, for a
point $x$ of a scheme $X$ with canonical morphism
$i_x \colon \operatorname{Spec}(\kappa(x)) \to X$ ([Lan26l, Lemma 3.1]). -/
noncomputable def skyscraperObj (X : Scheme.{u}) (x : X) : DerivedCategory X.Modules :=
  derivedPushforwardStructureSheaf (X.fromSpecResidueField x)

/-- The module $\mathcal{V} := \Delta^*\mathcal{E}xt^2(R\Delta_*\mathcal{O}_X,
R\Delta_*\mathcal{O}_X)$ on $X$, for the diagonal $\Delta \colon X \to X \times_S X$ of a morphism
$f \colon X \to S$ ([Lan26l, Lemma 5.2]).  Here $\Delta^*$ is the pullback of modules and the sheaf
Ext is formed in $D(X \times_S X)$. -/
noncomputable def hochschildSheaf {X S : Scheme.{u}} (f : X ⟶ S) : X.Modules :=
  (Scheme.Modules.pullback (Limits.pullback.diagonal f)).obj
    (DCAG.SheafOfModules.derivedSheafExt (Limits.pullback f f).sheaf
      (derivedPushforwardStructureSheaf (Limits.pullback.diagonal f))
      (derivedPushforwardStructureSheaf (Limits.pullback.diagonal f)) 2)

/-- Morphisms $f_i \colon Y_i \to S$, $i = 1, 2$, of schemes are **Fourier–Mukai $S$-partners** if
there is a kernel $E \in D^b_{\mathrm{coh}}(Y_1 \times_S Y_2)$ whose integral transform
$\Phi_E = \mathbf{R}(p_2)_*(\mathbf{L}(p_1)^*(-) \otimes^{\mathbf{L}} E)$ restricts to an
equivalence $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$ ([Lan26l, §2.7]). -/
def AreFourierMukaiPartners {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) : Prop :=
  ∃ E : DerivedCategory (Limits.pullback f₁ f₂).Modules, boundedCoherentDerived _ E ∧
    ∃ h : ∀ M : BoundedCoherentDerived Y₁,
      boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj),
      (fourierMukaiOn f₁ f₂ E (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
        h).IsEquivalence

end DCAG.CompleteIntersection
