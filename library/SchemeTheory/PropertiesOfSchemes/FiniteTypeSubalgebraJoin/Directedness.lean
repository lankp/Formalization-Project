/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebraJoin/Directedness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Subobject
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.Generated

/-!
# Subalgebras of finite type given by images

Let `A` be a quasi-coherent sheaf of algebras on a scheme `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.unitAlgebraHom`: the morphism `𝒪_X ⟶ A`.
* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.ofImage`: the image in `A` of a quasi-coherent sheaf
  of algebras of finite type, as a subalgebra of finite type.

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.isFiniteType_image`: this image is of finite type.
* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.nonempty_finiteTypeSubalgebra`: `A` has a
  quasi-coherent subalgebra of finite type.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec

universe v u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubalgebras

variable {X : Scheme.{u}}

/-- The structure sheaf is of finite type as a sheaf of algebras. -/
theorem isFiniteType_unitAlgebra (X : Scheme.{u}) :
    AlgebraSheaf.IsFiniteType (X := X) (Under.mk (𝟙 X.sheaf)) := fun _ _ ↦
  RingHom.FiniteType.id _

/-- The morphism from the structure sheaf to a sheaf of algebras. -/
def unitAlgebraHom (A : AlgebraSheaf X) : (Under.mk (𝟙 X.sheaf) : AlgebraSheaf X) ⟶ A :=
  Under.homMk A.hom (by simp)

/-- The image of a quasi-coherent sheaf of algebras of finite type in a quasi-coherent one is of
finite type. -/
theorem isFiniteType_image {C D : AlgebraSheaf X} (φ : C ⟶ D) (hC : AlgebraSheaf.IsQuasicoherent C)
    (hD : AlgebraSheaf.IsQuasicoherent D) (hCft : AlgebraSheaf.IsFiniteType C) :
    AlgebraSheaf.IsFiniteType (image φ) :=
  isFiniteType_of_isLocallySurjective (factorThruImage φ) hC
    (DCAG.AlgebraImageSurjective.isQuasicoherent_image φ hC hD)
    (DCAG.AlgebraImageSurjective.isLocallySurjective_factorThruImage_algebraSheaf φ) hCft

/-- The image in `A` of a quasi-coherent sheaf of algebras of finite type, as a quasi-coherent
subalgebra of finite type. -/
def ofImage {A C : AlgebraSheaf X} (φ : C ⟶ A) (hC : AlgebraSheaf.IsQuasicoherent C)
    (hA : AlgebraSheaf.IsQuasicoherent A) (hCft : AlgebraSheaf.IsFiniteType C) :
    FiniteTypeSubalgebra A :=
  ofMono (image.ι φ) (DCAG.AlgebraImageSurjective.isQuasicoherent_image φ hC hA)
    (isFiniteType_image φ hC hA hCft)

/-- The subobject of `ofImage φ hC hA hCft` is the image of `φ`. -/
@[simp]
theorem ofImage_obj {A C : AlgebraSheaf X} (φ : C ⟶ A) (hC : AlgebraSheaf.IsQuasicoherent C)
    (hA : AlgebraSheaf.IsQuasicoherent A) (hCft : AlgebraSheaf.IsFiniteType C) :
    (ofImage φ hC hA hCft).obj = Subobject.mk (image.ι φ) :=
  rfl

/-- A quasi-coherent sheaf of algebras has a quasi-coherent subalgebra of finite type. -/
theorem nonempty_finiteTypeSubalgebra (A : AlgebraSheaf X)
    (hA : AlgebraSheaf.IsQuasicoherent A) : Nonempty (FiniteTypeSubalgebra A) :=
  ⟨ofImage (unitAlgebraHom A) (DCAG.SectionEpiAffine.isQuasicoherent_unitAlgebra X) hA
    (isFiniteType_unitAlgebra X)⟩

end DCAG.AlgebraicGeometry.FiniteTypeSubalgebras
