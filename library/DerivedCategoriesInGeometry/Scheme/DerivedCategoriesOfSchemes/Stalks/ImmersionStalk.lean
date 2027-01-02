/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso

/-!
# Stalks of a complex supported on an immersion

Let `c : U → V` be a closed immersion and `q : V → P` an open immersion of schemes, and let `E`
be an object of `D(P)` with `Lq^*E ≅ Rc_*N`.  The stalk of `E` at the image of a point `u` of `U` is
the stalk of `N` at `u`, as a complex of modules over the local ring of `P`.

## Main results

* `AlgebraicGeometry.nonempty_derivedStalk_iso_restrictScalars`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 00AE.

## Tags

stalk, closed immersion, open immersion, derived pushforward
-/

public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open CategoryTheory RingTheory.TorProducts CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)
open DCAG.Cohomology.PerfectComplexTriangles (mapDerivedCategoryCompIso
  mapDerivedCategoryIsoOfNatIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- For an isomorphism of rings, derived extension of scalars and restriction of scalars are
inverse. -/
private theorem isIso_unit_of_ringEquiv {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
    (hf : Function.Bijective f) : IsIso (totalDerivedExtensionScalarsAdjunction f).unit := by
  let e := RingEquiv.ofBijective f hf
  have : (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.IsEquivalence :=
    DCAG.DerivedRingIso.isEquivalence_mapDerivedCategory_restrictScalars e.symm.toRingHom f
      e.apply_symm_apply e.symm_apply_apply
  have := (totalDerivedExtensionScalarsAdjunction f).isEquivalence_left_of_isEquivalence_right
  infer_instance

/-- Restriction of scalars along a composite of ring homomorphisms, on derived categories. -/
private noncomputable def restrictScalarsCompDerivedIso {R₁ R₂ R₃ : Type u} [CommRing R₁]
    [CommRing R₂] [CommRing R₃] (f : R₁ →+* R₂) (g : R₂ →+* R₃) (gf : R₁ →+* R₃)
    (h : g.comp f = gf) :
    (ModuleCat.restrictScalars.{u, u, u} gf).mapDerivedCategory ≅
      (ModuleCat.restrictScalars.{u, u, u} g ⋙
        ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory :=
  mapDerivedCategoryIsoOfNatIso _ _ (ModuleCat.restrictScalarsComp'.{u} f g gf h.symm)

variable {U V P : Scheme.{u}} (c : U ⟶ V) [IsClosedImmersion c] (q : V ⟶ P) [IsOpenImmersion q]

/-- **The stalk of a complex supported on an immersion.**  If $\mathbf{L}q^*E \cong
\mathbf{R}c_*N$ for an open immersion $q$ and a closed immersion $c$, then the stalk of $E$ at
$q(c(u))$ is the stalk of $N$ at $u$, with scalars restricted along the homomorphism of local
rings. -/
theorem nonempty_derivedStalk_iso_restrictScalars (u : U) {E : DerivedCategory P.Modules}
    {N : DerivedCategory U.Modules} (e : (derivedPullback q).obj E ≅ (derivedPushforward c).obj N) :
    Nonempty ((derivedStalkFunctor ((c ≫ q) u)).obj E ≅
      (ModuleCat.restrictScalars.{u, u, u} ((c ≫ q).stalkMap u).hom).mapDerivedCategory.obj
        ((derivedStalkFunctor u).obj N)) := by
  have := isIso_unit_of_ringEquiv (q.stalkMap (c u)).hom
    ((ConcreteCategory.isIso_iff_bijective (q.stalkMap (c u))).mp inferInstance)
  let r := ModuleCat.restrictScalars.{u, u, u} (q.stalkMap (c u)).hom
  let r' := ModuleCat.restrictScalars.{u, u, u} (c.stalkMap u).hom
  have h : (c.stalkMap u).hom.comp (q.stalkMap (c u)).hom = ((c ≫ q).stalkMap u).hom :=
    (congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp c q u)).symm
  let i : (derivedStalkFunctor (q (c u))).obj E ≅
      (r' ⋙ r).mapDerivedCategory.obj ((derivedStalkFunctor u).obj N) :=
    (asIso (totalDerivedExtensionScalarsAdjunction (q.stalkMap (c u)).hom).unit).app _ ≪≫
      r.mapDerivedCategory.mapIso (((derivedPullbackStalkIso q (c u)).app E).symm ≪≫
        (derivedStalkFunctor (c u)).mapIso e ≪≫
          (derivedStalkDerivedPushforwardIsoOfSchemesLocalRing c u).app N) ≪≫
      (mapDerivedCategoryCompIso r' r).symm.app _
  exact ⟨i ≪≫ (restrictScalarsCompDerivedIso _ _ _ h).symm.app _⟩

/-- If $\mathbf{L}q^*E \cong \mathbf{R}c_*(\mathcal{L}[m])$ for an open immersion $q$, a closed
immersion $c$ and a module $\mathcal{L}$, then the stalk of $E$ at $q(c(u))$ is
$\mathcal{L}_u[m]$, with scalars restricted along the homomorphism of local rings. -/
theorem nonempty_derivedStalk_iso_single_shift (u : U) {E : DerivedCategory P.Modules}
    {L : U.Modules} {m : ℤ}
    (e : (derivedPullback q).obj E ≅
      (derivedPushforward c).obj (((DerivedCategory.singleFunctor _ 0).obj L)⟦m⟧)) :
    Nonempty ((derivedStalkFunctor ((c ≫ q) u)).obj E ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        ((ModuleCat.restrictScalars.{u, u, u} ((c ≫ q).stalkMap u).hom).obj
          ((DCAG.ModuleSkyscraper.modulesStalkFunctor U u).obj L)))⟦m⟧) := by
  obtain ⟨i⟩ := nonempty_derivedStalk_iso_restrictScalars c q u e
  let r := ModuleCat.restrictScalars.{u, u, u} ((c ≫ q).stalkMap u).hom
  let t := DCAG.ModuleSkyscraper.modulesStalkFunctor U u
  exact ⟨i ≪≫ r.mapDerivedCategory.mapIso ((t.mapDerivedCategory.commShiftIso m).app _ ≪≫
      (shiftFunctor _ m).mapIso ((t.mapDerivedCategorySingleFunctor 0).app L)) ≪≫
    (r.mapDerivedCategory.commShiftIso m).app _ ≪≫
      (shiftFunctor _ m).mapIso ((r.mapDerivedCategorySingleFunctor 0).app _)⟩

end AlgebraicGeometry
