/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/GaloisActionStalks/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.NeighborhoodsStalksPoints.Basic

/-!
# Algebraic geometric points and absolute Galois groups

Let `sbar` be a geometric point of a scheme. Its morphism determines an embedding from the residue
field at its image into the algebraically closed field defining `sbar`. We call `sbar` algebraic
when this extension is an algebraic closure, and define the associated absolute Galois group using
the separable closure inside that field.

## Main definitions

* `AlgebraicGeometry.GeometricPoint.residueFieldHom` is the canonical embedding of the residue
  field at the image of a geometric point into its defining field.
* `AlgebraicGeometry.GeometricPoint.residueFieldAlgebra` is the corresponding algebra structure.

## Implementation notes

The canonical residue-field embedding comes from `Scheme.SpecToEquivOfField`, the equivalence
between maps from the spectrum of a field and residue-field embeddings. The relative separable
closure is `separableClosure` and the predicate `GeometricPoint.IsAlgebraic` is `IsAlgClosure`,
both taken for the algebra structure given by this embedding.

## References

* [Stacks Project, Tag 03QX](https://stacks.math.columbia.edu/tag/03QX)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GeometricPoint

/-- The canonical embedding from the residue field at the image of a geometric point into the
algebraically closed field defining that geometric point. -/
@[implicit_reducible] noncomputable def residueFieldHom {S : AlgebraicGeometry.Scheme.{u}}
    (sbar : GeometricPoint S) :
    S.residueField (sbar.hom default) →+* sbar.residueField :=
  (((S.residueFieldCongr (by
    simp only [AlgebraicGeometry.Scheme.SpecToEquivOfField_apply_fst]
    exact congrArg sbar.hom (Subsingleton.elim _ _))).hom ≫
      ((S.SpecToEquivOfField sbar.residueField) sbar.hom).2).hom)

/-- The algebra structure on the field of a geometric point induced by its canonical residue-field
embedding. -/
@[instance_reducible] noncomputable def residueFieldAlgebra {S : AlgebraicGeometry.Scheme.{u}}
    (sbar : GeometricPoint S) :
    Algebra (S.residueField (sbar.hom default)) sbar.residueField :=
  (residueFieldHom sbar).toAlgebra

end AlgebraicGeometry.GeometricPoint
