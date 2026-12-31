/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyOverBaseUniverseLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.Simplicial.ExtChangeOfUniverse
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.Modules.SectionUniverseLift
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import SchemeTheory.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import SchemeTheory.EtaleCohomology.StrictlyHenselianVanishing
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk

/-!
# The cohomology of an algebraic space in two universes

Let `X` be an algebraic space over `Spec A` and `M` an `𝒪_X`-module with sections in the universe of
the schemes.  The cohomology of `M` is the same in this universe and in a larger one.

## Main definitions

* `AlgebraicGeometry.Space.cohomologyOverBaseUliftForPresentationIso`: `Hⁱ(X, M↑) ≅ Hⁱ(X, M)↑`

## Main results

* `AlgebraicGeometry.Space.hasSeparator_modules_ringUniverse`
* `AlgebraicGeometry.Space.moduleFinite_cohomologyOverBase_uliftForPresentation_iff_rightDerived`,
  `AlgebraicGeometry.Space.isZero_cohomologyOverBase_uliftForPresentation_iff_rightDerived`:
  finiteness and vanishing agree

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory Limits DCAG.Cohomology.SiteModules

universe u w

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

/-- The category of `𝒪_F`-modules with sections in the universe of the schemes has a separator. -/
theorem hasSeparator_modules_ringUniverse (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    HasSeparator (Modules.{u, u} B S hS F hF) := by
  have : EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS F)
    infer_instance
  have : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS F hF) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  infer_instance

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u}) (hA : B.Contains (Spec (.of A)))
    (X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B (Spec (.of A)) hA X)

/-- Let `M` be an `𝒪_X`-module with sections in the universe of the schemes, and `M↑` its lift to a
larger universe.  The cohomology `Hⁱ(X, M↑)` over `A` is the lift of the `i`-th right derived
functor of global sections at `M`. -/
def cohomologyOverBaseUliftForPresentationIso (M : Modules.{u, u} B (Spec (.of A)) hA X hX)
    (i : ℕ) :
    have := enoughInjectives_modules B (Spec (.of A)) hA X hX
    cohomologyOverBase.{u, w} A B hA X hX
        (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} M) i ≅
      (ModuleCat.uliftFunctor.{max (u + 1) w} A).obj
        ((ModuleCat.restrictScalars (baseRingHom A B hA X hX)).obj
          (((globalSectionsFunctor.{u + 1, u, u, u}
            (DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)).rightDerived i).obj M)) := by
  have := enoughInjectives_modules B (Spec (.of A)) hA X hX
  have := hasSeparator_modules_ringUniverse B (Spec (.of A)) hA X hX
  exact (ModuleCat.restrictScalars (baseRingHom A B hA X hX)).mapIso
    ((rightDerivedGlobalSectionsUliftIso.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)
        i).app M).symm

/-- The `A`-module `Hⁱ(X, M↑)` is finite if and only if `Hⁱ(X, M)` is. -/
theorem moduleFinite_cohomologyOverBase_uliftForPresentation_iff_rightDerived
    (M : Modules.{u, u} B (Spec (.of A)) hA X hX) (i : ℕ) :
    have := enoughInjectives_modules B (Spec (.of A)) hA X hX
    Module.Finite A (cohomologyOverBase.{u, w} A B hA X hX
        (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} M) i) ↔
      Module.Finite A ((ModuleCat.restrictScalars (baseRingHom A B hA X hX)).obj
        (((globalSectionsFunctor.{u + 1, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)).rightDerived i).obj M)) := by
  intro
  rw [Module.Finite.equiv_iff
    (cohomologyOverBaseUliftForPresentationIso.{u, w} A B hA X hX M i).toLinearEquiv]
  exact Module.Finite.equiv_iff ULift.moduleEquiv

/-- `Hⁱ(X, M↑) = 0` if and only if `Hⁱ(X, M) = 0`. -/
theorem isZero_cohomologyOverBase_uliftForPresentation_iff_rightDerived
    (M : Modules.{u, u} B (Spec (.of A)) hA X hX) (i : ℕ) :
    have := enoughInjectives_modules B (Spec (.of A)) hA X hX
    IsZero (cohomologyOverBase.{u, w} A B hA X hX
        (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} M) i) ↔
      IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)).rightDerived i).obj M) := by
  intro
  rw [Iso.isZero_iff (cohomologyOverBaseUliftForPresentationIso.{u, w} A B hA X hX M i),
    ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  let N := ((globalSectionsFunctor.{u + 1, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B (Spec (.of A)) hA X hX).O)).rightDerived i).obj M
  let e : ULift.{max (u + 1) w} N ≃ N := Equiv.ulift
  exact ⟨fun h ↦ @Equiv.subsingleton _ _ e.symm h, fun h ↦ @Equiv.subsingleton _ _ e h⟩

end AlgebraicGeometry.Space
