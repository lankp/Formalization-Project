/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/Sheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison

/-!
# The conormal sheaf is quasi-coherent

## Main results

* `DCAG.Conormal.conormalSheaf_isQuasicoherent`: the conormal sheaf of an immersion is
  quasi-coherent.

## References

* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction Opposite

universe u

namespace DCAG.Conormal

/-- The conormal sheaf of an immersion is quasi-coherent ([Stacks, Tag 01R2]). -/
@[stacks 01R2 "quasi-coherence"]
instance conormalSheaf_isQuasicoherent {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] :
    (conormalSheaf i).IsQuasicoherent :=
  @AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent _ _
    i.liftCoborder.toLRSHom.toShHom
    (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom)
    (isQuasicoherent_idealSheaf i.liftCoborder)

end DCAG.Conormal
