/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistCohomologyFiniteness/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.CechCohomologyInTheDerivedCategory
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.CechCohomologyIso
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import SchemeTheory.PropertiesOfSchemes.AmpleTransport.Basic
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections

/-!
# Čech cohomology over a field

## Main definitions

* `AlgebraicGeometry.cohomologyOverFieldCechHomologyIso`: for a scheme over a field and a covering
  whose finite intersections are affine, the isomorphism of vector spaces of the cohomology of a
  quasi-coherent module with the homology of the Čech complex.

## References

* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.CechSheaf DCAG.Cohomology.CechDerived

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### Cohomology over a field, as restriction of scalars -/

/-- The homomorphism from the field `k` to the global sections of the structure sheaf of a scheme
over `k`. -/
def cohomologyOverFieldSectionRingHom (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : k →+* SectionRing X.ringCatSheaf (⊤ : X.Opens) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom

/-! ### The Čech complex computes the cohomology, as an isomorphism -/

/-- For a scheme over a field `k` and a covering whose finite intersections are affine, the
isomorphism of vector spaces over `k` of the cohomology of a quasi-coherent module with the homology
of the Čech complex. -/
def cohomologyOverFieldCechHomologyIso (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {I : Type u} (Ui : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, Ui i)
    (haffine : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ j, Ui (s j)))
    (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) :
    cohomologyOverField k f F p ≅
      (ModuleCat.restrictScalars (cohomologyOverFieldSectionRingHom k f)).obj
        ((cechComplex.{u, u, u, u} (⊤ : X.Opens) Ui hU F).homology p) :=
  (ModuleCat.restrictScalars (cohomologyOverFieldSectionRingHom k f)).mapIso
    (DCAG.Cohomology.CechIso.cechHomologyIsoRightDerived X ⊤ Ui hU haffine F p)

end AlgebraicGeometry

end
