/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/FunctionFieldMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueFieldOfSpec
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The residue field at a point as an extension of the residue field of its image

For a morphism `f : X ⟶ Y`, a point `x` of `X` and a point `y` with `f x = y`, this file gives the
homomorphism `κ(y) ⟶ κ(x)` and, for `Y = Spec R`, the tower `R ⟶ κ(y) ⟶ κ(x)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.residueFieldMapOfEq`: the homomorphism `κ(y) ⟶ κ(x)`.
* `AlgebraicGeometry.residueFieldAlgebraOfEq`: the algebra structure that it defines.

## Main results

* `AlgebraicGeometry.algebraMap_comp_residueFieldMapOfEq`: the composition `R ⟶ κ(y) ⟶ κ(x)` is the
  evaluation of global sections at `x`.
* `AlgebraicGeometry.isScalarTower_specResidueField`: the tower `R ⟶ κ(y) ⟶ κ(x)`.

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The residue field map of `f` at `x`, with the point of the target presented as a point `y` equal
to `f x`. -/
@[sga "1 I 5.4"]
noncomputable def Scheme.Hom.residueFieldMapOfEq {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} {y : Y}
    (hy : f x = y) : Y.residueField y ⟶ X.residueField x :=
  (Y.residueFieldCongr hy).inv ≫ f.residueFieldMap x

/-- For the equality `f x = f x`, `residueFieldMapOfEq` is the residue field map of `f` at `x`. -/
@[simp]
theorem Scheme.Hom.residueFieldMapOfEq_rfl {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    f.residueFieldMapOfEq (rfl : f x = f x) = f.residueFieldMap x := by
  simp [Scheme.Hom.residueFieldMapOfEq]

/-- `residueFieldMapOfEq` is the map of residue fields induced by `f`: its spectrum is compatible
with the canonical morphisms to `X` and `Y`. -/
@[reassoc]
theorem Scheme.Hom.specMap_residueFieldMapOfEq_fromSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y)
    {x : X} {y : Y} (hy : f x = y) :
    Spec.map (f.residueFieldMapOfEq hy) ≫ Y.fromSpecResidueField y =
      X.fromSpecResidueField x ≫ f := by
  subst hy
  simp

/-- `residueFieldMapOfEq` is an isomorphism if the residue field map is. -/
instance {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} {y : Y} (hy : f x = y)
    [IsIso (f.residueFieldMap x)] : IsIso (f.residueFieldMapOfEq hy) :=
  inferInstanceAs (IsIso ((Y.residueFieldCongr hy).inv ≫ f.residueFieldMap x))

/-- The algebra structure on the residue field of `X` at `x` over the residue field of `Y` at a
point `y` equal to `f x`. -/
noncomputable abbrev residueFieldAlgebraOfEq {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X} {y : Y}
    (hy : f x = y) : Algebra (Y.residueField y) (X.residueField x) :=
  (f.residueFieldMapOfEq hy).hom.toAlgebra

/-- The canonical map of `R` into the residue field of `Spec R` at a point `s`, followed by the
residue field map of `f : X ⟶ Spec R` at a point `x` with `f x = s`, is the canonical map of `R`
into the residue field of `X` at `x`. -/
theorem algebraMap_comp_residueFieldMapOfEq (R : CommRingCat.{u}) {X : Scheme.{u}}
    (f : X ⟶ Spec R) {x : X} {s : Spec R} (hs : f x = s) :
    letI := specResidueFieldAlgebra R s
    CommRingCat.ofHom (algebraMap R ((Spec R).residueField s)) ≫ f.residueFieldMapOfEq hs =
      (Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation x := by
  subst hs
  change ((Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation (f x)) ≫ f.residueFieldMapOfEq rfl = _
  rw [Scheme.Hom.residueFieldMapOfEq_rfl, Category.assoc, Scheme.Γevaluation_naturality f x]

/-- The tower `R ⟶ κ(s) ⟶ κ(x)` defined by the canonical maps, for `f : X ⟶ Spec R` and a point `s`
of `Spec R` equal to `f x`. -/
theorem isScalarTower_specResidueField (R : CommRingCat.{u}) {X : Scheme.{u}} (f : X ⟶ Spec R)
    {x : X} {s : Spec R} (hs : f x = s) :
    letI := specResidueFieldAlgebra R s
    letI := residueFieldAlgebraOfEq f hs
    letI : Algebra R (X.residueField x) :=
      ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    IsScalarTower R ((Spec R).residueField s) (X.residueField x) := by
  let := specResidueFieldAlgebra R s
  let := residueFieldAlgebraOfEq f hs
  let : Algebra R (X.residueField x) :=
    ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  refine IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ ?_)
  exact congrArg (fun φ : R ⟶ X.residueField x ↦ φ.hom r)
    (algebraMap_comp_residueFieldMapOfEq R f hs).symm

end AlgebraicGeometry
