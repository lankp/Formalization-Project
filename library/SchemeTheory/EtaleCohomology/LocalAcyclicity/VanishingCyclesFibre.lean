/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/LocalAcyclicity/VanishingCyclesFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Etale.IndEtaleFibres
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift

/-!
# The residue field of an étale local ring

## References

* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

section ResidueField

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The residue field of the étale local ring at a geometric point `s` is the separable closure of
the residue field of the local ring in the field of `s`. -/
def etaleResidueFieldSeparableClosureEquiv :
    ↥(separableClosure
        (ResidueField ↥(S.presheaf.stalk (s.hom (closedPoint s.residueField))))
        s.residueField) ≃+* ResidueField ↥(etaleLocalRing B S hS s) :=
  (geometricHenselizationTower S s).strictHenselizationResidueEquiv.trans
    (ResidueField.mapEquiv (etaleLocalRingEquivStrictHenselization B S hS s))

end ResidueField

end AlgebraicGeometry
