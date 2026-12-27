/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.DerivedTilde.GlobalSections
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.RestrictFunctorSlice
public import StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.SheafHomSchemeOpenComplexModel
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedBoundedBelow
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.ExtSheaves

/-!
# The derived sheaf Hom of bounded coherent complexes: bounds, coherence, restriction

For a locally Noetherian scheme $X$ and $E, F \in D^b_{\mathrm{coh}}(X)$ with $\mathcal{H}^j(F) = 0$
for $j < a$ and $\mathcal{H}^j(E) = 0$ for $j > b$, the facts on $R\mathcal{H}om(E, F)$ which open
[Lan26l, §2.6]: it vanishes in degrees less than $a - b$, it has coherent cohomology, and it
commutes with restriction to an open subscheme.

## Main definitions

* `FourierMukai.CompleteIntersection.derivedSheafHomRestrictIso`: for an open immersion
  $j \colon U \to X$, the isomorphism $R\mathcal{H}om(E, F)|_U \cong R\mathcal{H}om(E|_U, F|_U)$.

## Main results

* `FourierMukai.CompleteIntersection.isZero_homology_derivedSheafHom`: $R\mathcal{H}om(E, F)$
  vanishes in degrees less than $a - b$.
* `FourierMukai.CompleteIntersection.derivedCategoryBPlus_isCoherent_derivedSheafHom_of_bounded`:
  $R\mathcal{H}om(E, F) \in D^+_{\mathrm{coh}}(X)$.

## Implementation notes

The derived categories are the standard model, at which the results of AxiomMath used here are
stated.  The restriction $E|_U$ along an open immersion $j \colon U \to X$ is the derived functor
of the exact restriction functor.

## References

* [Lan26l], §2.6
* [Stacks, Tags 08DH, 013K, 0D0C, 08DL]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Stacks.Topology.SheafTensorAdditiveOnOpens

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

noncomputable section

namespace FourierMukai.CompleteIntersection

variable {X : Scheme.{u}} (E F : DerivedCategory X.Modules)

section Vanishing

variable (a b : ℤ)
  (ha : ∀ j < a, IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj F))
  (hb : ∀ j > b, IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj E))

include ha hb in
/-- If $\mathcal{H}^j(F) = 0$ for $j < a$ and $\mathcal{H}^j(E) = 0$ for $j > b$, then
$R\mathcal{H}om(E, F)$ vanishes in degrees less than $a - b$.  This is
`Stacks.SheafOfModules.isGE_derivedSheafHom` ([Stacks, Tags 08DH, 013K]). -/
theorem isZero_homology_derivedSheafHom (q : ℤ) (hq : q < a - b) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules q).obj
      (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)) :=
  (DerivedCategory.isGE_iff _ (a - b)).1
    (Stacks.SheafOfModules.isGE_derivedSheafHom X.sheaf E F b a
      ((DerivedCategory.isLE_iff E b).2 hb) ((DerivedCategory.isGE_iff F a).2 ha)) q hq

include ha hb in
/-- If $\mathcal{H}^j(F) = 0$ for $j < a$ and $\mathcal{H}^j(E) = 0$ for $j > b$, then
$\mathcal{E}xt^q(E, F) = 0$ for $q < a - b$. -/
theorem isZero_derivedSheafExt (q : ℤ) (hq : q < a - b) :
    IsZero (Stacks.SheafOfModules.derivedSheafExt X.sheaf E F q) :=
  isZero_homology_derivedSheafHom E F a b ha hb q hq

include ha hb in
/-- If $\mathcal{H}^j(F) = 0$ for $j < a$ and $\mathcal{H}^j(E) = 0$ for $j > b$, then
$R\mathcal{H}om(E, F)$ is cohomologically bounded below, by $a - b$. -/
theorem isBoundedBelow_derivedSheafHom_of_isZero_homology :
    DerivedCategoryB.IsBoundedBelow
      (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F) :=
  ⟨a - b, isZero_homology_derivedSheafHom E F a b ha hb⟩

end Vanishing

section Coherent

variable [IsLocallyNoetherian X]
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

include hE hF in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ on a locally Noetherian scheme $X$, the cohomology sheaves
of $R\mathcal{H}om(E, F)$ are coherent
(`AlgebraicGeometry.isCoherent_homology_derivedSheafHom`, [Stacks, Tag 0D0C]). -/
theorem isCoherent_homology_derivedSheafHom_of_bounded (q : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules q).obj
      (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).IsCoherent :=
  isCoherent_homology_derivedSheafHom X E F ⟨hE.1.2, hE.2⟩ ⟨hF.1.1, hF.2⟩ q

include hE hF in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ on a locally Noetherian scheme $X$, the sheaves
$\mathcal{E}xt^q(E, F)$ are coherent. -/
theorem isCoherent_derivedSheafExt (q : ℤ) :
    (Stacks.SheafOfModules.derivedSheafExt X.sheaf E F q).IsCoherent :=
  isCoherent_homology_derivedSheafHom_of_bounded E F hE hF q

include hE hF in
/-- For $E, F \in D^b_{\mathrm{coh}}(X)$ on a locally Noetherian scheme $X$ with $\mathcal{H}^j(F) =
0$ for $j < a$ and $\mathcal{H}^j(E) = 0$ for $j > b$, the object $R\mathcal{H}om(E, F)$ lies in
$D^+_{\mathrm{coh}}(X)$: it vanishes in degrees less than $a - b$ and has coherent cohomology. -/
theorem derivedCategoryBPlus_isCoherent_derivedSheafHom_of_bounded (a b : ℤ)
    (ha : ∀ j < a, IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj F))
    (hb : ∀ j > b, IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj E)) :
    DerivedCategoryB.derivedCategoryBPlus (A := X.Modules) (fun M : X.Modules ↦ M.IsCoherent)
      (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F) :=
  ⟨isBoundedBelow_derivedSheafHom_of_isZero_homology E F a b ha hb,
    isCoherent_homology_derivedSheafHom_of_bounded E F hE hF⟩

end Coherent

section Restriction

variable {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- The isomorphism $R\mathcal{H}om(E, F)|_U \cong R\mathcal{H}om(E|_U, F|_U)$ for an open
immersion $j \colon U \to X$ ([Stacks, Tag 08DL]), namely
`AlgebraicGeometry.Scheme.Hom.restrictTransportDerivedSheafHomIso`. -/
def derivedSheafHomRestrictIso :
    (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj
        (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F) ≅
      ((Stacks.SheafOfModules.derivedSheafHom U.sheaf).obj
        (op ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E))).obj
          ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F) :=
  j.restrictTransportDerivedSheafHomIso E F

/-- The isomorphism `derivedSheafHomRestrictIso` is that of ringed sites, carried to schemes. -/
theorem derivedSheafHomRestrictIso_eq :
    derivedSheafHomRestrictIso E F j = j.restrictTransportDerivedSheafHomIso E F :=
  rfl

end Restriction

end FourierMukai.CompleteIntersection
