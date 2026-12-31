/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/TautologicalRankTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.Subobject.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Blowup.TerminalRelativeProj
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Biproducts of quasi-coherent modules and pullbacks of invertible modules

A biproduct of quasi-coherent modules on an affine scheme is quasi-coherent, and the pullback of an
invertible module is invertible.

## Main results

* `DCAG.RelativeProj.SheafOfModules.isQuasicoherent_biprod_of_isAffine`
* `DCAG.RelativeProj.isInvertible_pullback_obj`

## References

* [Stacks Project, Tag 01IE](https://stacks.math.columbia.edu/tag/01IE)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

/-- A biproduct of quasi-coherent modules on an affine scheme is quasi-coherent. -/
instance SheafOfModules.isQuasicoherent_biprod_of_isAffine {X : Scheme.{u}} [IsAffine X]
    (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] : (M ⊞ N).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.QuasicoherentExtension.isQuasicoherent_middle_of_shortExact _
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact

/-- The pullback of an invertible module along a morphism of schemes is invertible. -/
theorem isInvertible_pullback_obj {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M) :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback g).obj M) := @DCAG.Modules.isInvertible_pullback _ _ g M
      hM

end DCAG.RelativeProj

end
