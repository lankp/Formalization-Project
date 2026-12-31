/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CohomologyOfAPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The Picard group of a field

## Main results

* `AlgebraicGeometry.subsingleton_picardGroup_spec_field`: the Picard group of the spectrum of a
  field is trivial.

## References

* [Stacks Project, Tag 0BDA](https://stacks.math.columbia.edu/tag/0BDA)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The Picard group of the spectrum of a field is trivial. -/
theorem subsingleton_picardGroup_spec_field (K : Type u) [Field K] :
    Subsingleton (Spec (.of K)).picardGroup :=
  Scheme.subsingleton_picardGroup _ fun L hL ↦
    have := hL; DCAG.PicardUFD.isTrivial_of_isInvertible_spec_of_ufd K L

end AlgebraicGeometry
