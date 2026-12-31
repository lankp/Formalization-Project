/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleRingedSiteInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallInternalHom
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleAbelian
import Mathlib.CategoryTheory.Comma.LocallySmall
import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# Sheafification on the small étale ringed site

## References

* [Stacks Project, Tag 04HZ](https://stacks.math.columbia.edu/tag/04HZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The category of the small étale ringed site is essentially small. -/
instance smallEtaleRingedSite_essentiallySmall :
    EssentiallySmall.{u} (smallEtaleRingedSite B S hS).C := by
  change EssentiallySmall.{u} (SmallEtale B S hS)
  infer_instance

/-- Presheaves of abelian groups on the small étale ringed site have a sheafification. -/
instance smallEtaleRingedSite_hasSheafify :
    HasSheafify (smallEtaleRingedSite B S hS).J AddCommGrpCat.{u} := by
  change HasSheafify (SmallEtale.topology B S hS) AddCommGrpCat.{u}
  infer_instance

/-- On the small étale ringed site, sheafification of abelian presheaves inverts the locally
bijective morphisms and no other. -/
instance smallEtaleRingedSite_wEqualsLocallyBijective :
    (smallEtaleRingedSite B S hS).J.WEqualsLocallyBijective AddCommGrpCat.{u} := by
  change (SmallEtale.topology B S hS).WEqualsLocallyBijective AddCommGrpCat.{u}
  infer_instance

/-- Presheaves of abelian groups on the slices of the small étale ringed site have a sheafification.
-/
instance smallEtaleRingedSite_hasSheafify_over :
    ∀ U : (smallEtaleRingedSite B S hS).C,
      HasSheafify ((smallEtaleRingedSite B S hS).J.over U) AddCommGrpCat.{u} := by
  change ∀ U : SmallEtale B S hS,
    HasSheafify ((SmallEtale.topology B S hS).over U) AddCommGrpCat.{u}
  intro U
  exact hasSheafifyEssentiallySmallSite.{u} _ _

/-- On the slices of the small étale ringed site, sheafification of abelian presheaves inverts the
locally bijective morphisms and no other. -/
instance smallEtaleRingedSite_wEqualsLocallyBijective_over :
    ∀ U : (smallEtaleRingedSite B S hS).C,
      ((smallEtaleRingedSite B S hS).J.over U).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  change ∀ U : SmallEtale B S hS,
    ((SmallEtale.topology B S hS).over U).WEqualsLocallyBijective AddCommGrpCat.{u}
  intro U
  exact .ofEssentiallySmall.{u} _

end AlgebraicGeometry
