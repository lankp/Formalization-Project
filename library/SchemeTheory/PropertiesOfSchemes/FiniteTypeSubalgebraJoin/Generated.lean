/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebraJoin/Generated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Preliminaries.Categories.Images.Sheaf
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Subobject
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebra.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.CommRingImages
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.FunctorImages
public import SchemeTheory.PropertiesOfSchemes.QuasiCompactColimit.AffineCover
public import SchemeTheory.PropertiesOfSchemes.SectionEpiAffine.AlgebraSheaf

/-!
# Images of sheaves of algebras of finite type

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.isFiniteType_of_isLocallySurjective`: a
  quasi-coherent sheaf of algebras with a locally surjective morphism from one of finite type is of
  finite type.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubalgebras

variable {X : Scheme.{u}}

/-- Let `C ⟶ B` be a locally surjective morphism of quasi-coherent sheaves of algebras. If `C` is of
finite type, then so is `B`. -/
theorem isFiniteType_of_isLocallySurjective {B C : AlgebraSheaf X} (e : C ⟶ B)
    (hC : C.IsQuasicoherent) (hB : B.IsQuasicoherent)
    (he : Sheaf.IsLocallySurjective e.right) (hCft : C.IsFiniteType) : B.IsFiniteType := by
  intro U hU
  have hsurj :=
    DCAG.SectionEpiAffine.surjective_sections_of_isLocallySurjective e hC hB he U hU
  have hw : C.hom ≫ e.right = B.hom := Under.w e
  have happ : (B.hom.hom.app (op U)).hom =
      (e.right.hom.app (op U)).hom.comp (C.hom.hom.app (op U)).hom := by
    rw [← hw]; rfl
  rw [happ]
  exact (hCft U hU).comp_surjective hsurj

end DCAG.AlgebraicGeometry.FiniteTypeSubalgebras
