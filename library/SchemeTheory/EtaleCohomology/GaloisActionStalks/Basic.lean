/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/GaloisActionStalks/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.EtaleCohomology.NeighborhoodsStalksPoints.Basic

/-!
# The residue field at a geometric point

## References

* [Stacks Project, Tag 03QX](https://stacks.math.columbia.edu/tag/03QX)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GeometricPoint

/-- The homomorphism from the residue field at the image of a geometric point to the field of the
point. -/
@[implicit_reducible] noncomputable def residueFieldHom {S : AlgebraicGeometry.Scheme.{u}}
    (sbar : GeometricPoint S) :
    S.residueField (sbar.hom default) →+* sbar.residueField :=
  (((S.residueFieldCongr (by
    simp only [AlgebraicGeometry.Scheme.SpecToEquivOfField_apply_fst]
    exact congrArg sbar.hom (Subsingleton.elim _ _))).hom ≫
      ((S.SpecToEquivOfField sbar.residueField) sbar.hom).2).hom)

/-- The field of a geometric point is an algebra over the residue field at its image. -/
@[instance_reducible] noncomputable def residueFieldAlgebra {S : AlgebraicGeometry.Scheme.{u}}
    (sbar : GeometricPoint S) :
    Algebra (S.residueField (sbar.hom default)) sbar.residueField :=
  (residueFieldHom sbar).toAlgebra

end AlgebraicGeometry.GeometricPoint
