/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentCohomologyEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentCohomologyVanishing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.CoherentDerivedInternalHomCoherentCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHomSmallComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.SheavesOfModules.Topologies.CoherentInternalHomOnSite

/-!
# Stacks 0D0S for `R𝓗om` on an algebraic space

AxiomMath proves Stacks 0D0S (`R𝓗om(D^-_coh, D^+_coh) ⊆ D^+_coh` on a locally Noetherian algebraic
space) for the internal Hom *complex* `SheafHom(A, J)` of a model `A` of the source and a
K-injective model `J` of the target, whose sections live one universe up
(`AlgebraicGeometry.Space.isCoherentOnSite_homology_sheafHomComplex`).  This file carries it to the
derived internal Hom `smallEtaleDerivedSheafHom` (the `R𝓗om` of this library):

* `smallEtaleDerivedSheafHom` is the derived internal Hom of the small étale site at the module
  universe (`smallEtaleDerivedSheafHomIsoSmall`), which at a K-injective target is the class of
  the internal Hom complex at the module universe, `sheafHomComplexSmall`
  (`RingedSite.derivedSheafHomSmallComparison`);
* the universe lift of `sheafHomComplexSmall` is `SheafHom(A, J)` (`sheafHomComplexSmallIso`); the
  lift is exact (`preservesFiniteLimits_moduleULift`, `preservesFiniteColimits_moduleULift`), so it
  commutes with cohomology, and coherence descends along it (`isCoherentOnSite_of_moduleULift`).

## Main results

* `isCoherentOnSite_homology_smallEtaleDerivedSheafHom`: **Stacks 0D0S** for `R𝓗om`, the
  coherence clause: for `K ∈ D^-_coh` and `L ∈ D^+_coh` on a locally Noetherian algebraic space,
  every cohomology sheaf of `R𝓗om(K, L)` is coherent.
* `isPseudoCoherent_smallEtaleDerivedSheafHom`: on a Noetherian algebraic space, for `K`
  pseudo-coherent and `L` bounded below with coherent cohomology, `R𝓗om(K, L)` is pseudo-coherent
  as soon as it is bounded above (Stacks 08IK).

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 08IK, 0D0S.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

namespace DCAG.AlgebraicSpace

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If an object of `D(𝒪_X)` with coherent cohomology sheaves is represented by the complex `A`,
then the cohomology sheaves of `A` are coherent. -/
private lemma isCoherentOnSite_homology_of_iso_Q_obj {X : AlgebraicSpaces B S hS}
    {K : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)}
    {A : CochainComplex (Space.Modules.{u, u} B S hS X.1 X.2) ℤ}
    (e : K ≅ DerivedCategory.Q.obj A)
    (hK : ∀ i, SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj K)) (i : ℤ) :
    SheafOfModules.IsCoherentOnSite (A.homology i) :=
  DCAG.SheafOfModules.isCoherentOnSite_of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app A) (hK i)

/-- On a locally Noetherian algebraic space, let `A` be a complex in degrees `≤ d` and `J` a
K-injective complex in degrees `≥ b`, both with coherent cohomology sheaves.  Then the cohomology
sheaves of the complex `𝓗om(A, J)` are coherent (Stacks 0D0S). -/
private lemma isCoherentOnSite_homology_sheafHomComplexSmall (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) (d b : ℤ)
    (A J : CochainComplex (Space.Modules.{u, u} B S hS X.1 X.2) ℤ) [A.IsStrictlyLE d]
    [J.IsKInjective] [J.IsStrictlyGE b]
    (hA : ∀ i, SheafOfModules.IsCoherentOnSite (A.homology i))
    (hJ : ∀ i, SheafOfModules.IsCoherentOnSite (J.homology i)) (n : ℤ) :
    haveI := smallEtaleRingedSite_essentiallySmall B S hS X.1 X.2
    SheafOfModules.IsCoherentOnSite
      ((RingedSite.sheafHomComplexSmall (smallEtaleRingedSite B S hS X.1 X.2) A J).homology n) := by
  -- Stacks 0D0S on the models, one module universe up.
  have h1 := isCoherentOnSite_homology_sheafHomComplex B S hS X hN d b A J hA hJ n
  -- Down to the module universe.
  let Xs := smallEtaleRingedSite B S hS X.1 X.2
  have : EssentiallySmall.{u} Xs.C := smallEtaleRingedSite_essentiallySmall B S hS X.1 X.2
  let Hs := RingedSite.sheafHomComplexSmall Xs A J
  let F := DCAG.SheafOfModules.moduleULift.{u + 1} (DCAG.SheafOfModules.Tensor.ringSheaf Xs.O)
  have : PreservesFiniteLimits F := DCAG.SheafOfModules.preservesFiniteLimits_moduleULift
  have : PreservesFiniteColimits F := DCAG.SheafOfModules.preservesFiniteColimits_moduleULift _
  refine DCAG.SheafOfModules.isCoherentOnSite_of_moduleULift ?_
  exact DCAG.SheafOfModules.isCoherentOnSite_of_iso
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
        (RingedSite.sheafHomComplexSmallIso Xs A J).symm ≪≫
      (DCAG.Homology.exactHomologyIso F n).app Hs) h1

/-- **Stacks 0D0S for `R𝓗om`, the coherence clause.**  On a locally Noetherian algebraic space
`X`, for `K ∈ D^{≤ d}` and `L ∈ D^{≥ b}` with coherent cohomology sheaves, every cohomology sheaf
of `R𝓗om(K, L)` (`smallEtaleDerivedSheafHom`) is coherent. -/
theorem isCoherentOnSite_homology_smallEtaleDerivedSheafHom (X : AlgebraicSpaces B S hS)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (K L : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) (d b : ℤ) (hK : K.IsLE d)
    (hL : L.IsGE b)
    (hKc : ∀ i, SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj K))
    (hLc : ∀ i, SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj L))
    (n : ℤ) :
    SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj
        (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L)) := by
  have := enoughInjectives_modules B S hS X.1 X.2
  obtain ⟨A, hA, ⟨eA⟩⟩ := K.exists_iso_Q_obj_of_isLE d
  obtain ⟨C, hC, ⟨eC⟩⟩ := L.exists_iso_Q_obj_of_isGE b
  obtain ⟨R, -, hR⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE b C
  have hJ : CochainComplex.IsKInjective R.cocomplex :=
    CochainComplex.isKInjective_of_injective R.cocomplex b
  let eJ : DerivedCategory.Q.obj R.cocomplex ≅ L :=
    (asIso (DerivedCategory.Q.map R.ι)).symm ≪≫ eC.symm
  have hAc := isCoherentOnSite_homology_of_iso_Q_obj eA hKc
  have hJc := isCoherentOnSite_homology_of_iso_Q_obj eJ.symm hLc
  let Xs := smallEtaleRingedSite B S hS X.1 X.2
  have : EssentiallySmall.{u} Xs.C := smallEtaleRingedSite_essentiallySmall B S hS X.1 X.2
  let Hs := RingedSite.sheafHomComplexSmall Xs A R.cocomplex
  have h2 : SheafOfModules.IsCoherentOnSite (Hs.homology n) :=
    isCoherentOnSite_homology_sheafHomComplexSmall X hN d b A R.cocomplex hAc hJc n
  let G := RingedSite.derivedSheafHomSmallBifunctor Xs
  let e : ((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L ≅ DerivedCategory.Q.obj Hs :=
    smallEtaleDerivedSheafHomIsoSmall B S hS X K L ≪≫ (G.mapIso eA.op).symm.app L ≪≫
      (G.obj (op (DerivedCategory.Q.obj A))).mapIso eJ.symm ≪≫
      RingedSite.derivedSheafHomSmallComparison Xs A R.cocomplex
  exact DCAG.SheafOfModules.isCoherentOnSite_of_iso
    (((DerivedCategory.homologyFunctorFactors _ n).app Hs).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso e.symm) h2

/-- **`R𝓗om(K, L)` is pseudo-coherent** on a Noetherian algebraic space `X`, for `K`
pseudo-coherent and `L` bounded below with coherent cohomology sheaves, as soon as `R𝓗om(K, L)` is
bounded above: its cohomology sheaves are coherent (Stacks 0D0S,
`isCoherentOnSite_homology_smallEtaleDerivedSheafHom`, with `K ∈ D^-_coh` by Stacks 08IK), and a
bounded above object with coherent cohomology is pseudo-coherent on a Noetherian space
(Stacks 08IK, `isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove`). -/
theorem isPseudoCoherent_smallEtaleDerivedSheafHom
    (X : AlgebraicSpaces B S hS) (hXN : IsNoetherian B S hS B.contains_terminal X.1)
    (K L : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (hK : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent K) (b : ℤ) (hL : L.IsGE b)
    (hLc : ∀ i, SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj L))
    (hb : DerivedCategoryB.IsBoundedAbove
      (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L)) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent
      (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L) := by
  obtain ⟨⟨d, hd⟩, hKc⟩ :=
    isCoherentOnSite_homology_and_isBoundedAbove_of_isPseudoCoherent_of_isNoetherian B S hS X.1 X.2
      B.contains_terminal hXN K hK
  have hKd : K.IsLE d := (DerivedCategory.isLE_iff K d).2 hd
  have hcoh := isCoherentOnSite_homology_smallEtaleDerivedSheafHom X hXN.2.2 K L d b hKd hL hKc hLc
  have hfrom : ∀ m, (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom
      (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj L) m := fun m ↦
    isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove B S hS X.1 X.2 hXN.2.2 _ m
      (fun i _ ↦ hcoh i) hb
  obtain ⟨P, -, ⟨e⟩⟩ := hfrom 0
  exact ⟨P, fun n ↦ RingedSite.isPseudoCoherentComplexFrom_of_iso_general _ _ n (hfrom n) P e,
    ⟨e⟩⟩

end DCAG.AlgebraicSpace
