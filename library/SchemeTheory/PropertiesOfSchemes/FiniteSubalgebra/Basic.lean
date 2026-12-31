/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteSubalgebra/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import SchemeTheory.ConstructionsOfSchemes.FPAlgebraSheaf.Locality
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraFiltered.Basic
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Subalgebra
public import SchemeTheory.PropertiesOfSchemes.SubalgebraGeneratedByModule.Basic

/-!
# The finite quasi-coherent subalgebras of an integral sheaf of algebras

Let `A` be a sheaf of algebras on a scheme.

## Main definitions

* `DCAG.AlgebraicGeometry.FiniteSubalgebras.FiniteSubalgebra`: the category of finite quasi-coherent
  subalgebras of `A`.
* `DCAG.AlgebraicGeometry.FiniteSubalgebras.finiteSubalgebraCocone`: the cocone of their inclusions
  in `A`.
* `DCAG.AlgebraicGeometry.FiniteSubalgebras.equivFiniteTypeSubalgebra`: if `A` is integral, this
  category is equivalent to that of the quasi-coherent subalgebras of finite type.

## Main results

* `DCAG.AlgebraicGeometry.FiniteSubalgebras.isFiltered_finiteSubalgebra`: if `A` is integral and
  quasi-coherent, then this category is filtered.

## References

* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
* [Stacks Project, Tag 02JJ](https://stacks.math.columbia.edu/tag/02JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraicGeometry.FiniteSubalgebras

variable {X : Scheme.{u}}

/-- A subobject of `A` is quasi-coherent and finite. It is an abbreviation, so that its two parts
are found by projection. -/
abbrev isQuasicoherentAndFinite (A : AlgebraSheaf X) : ObjectProperty (Subobject A) :=
  fun B ↦ (B : AlgebraSheaf X).IsQuasicoherent ∧ (B : AlgebraSheaf X).IsFinite

/-- A subobject of `A` is quasi-coherent and of finite type. It is an abbreviation, so that it is
seen to be the property that defines `FiniteTypeSubalgebra`. -/
abbrev isQuasicoherentAndFiniteType (A : AlgebraSheaf X) : ObjectProperty (Subobject A) :=
  fun B ↦ (B : AlgebraSheaf X).IsQuasicoherent ∧ (B : AlgebraSheaf X).IsFiniteType

/-- The category of finite quasi-coherent subalgebras of `A`. It is an abbreviation, so that
instance search sees a full subcategory. -/
abbrev FiniteSubalgebra (A : AlgebraSheaf X) :=
  (isQuasicoherentAndFinite A).FullSubcategory

/-- The diagram of the finite quasi-coherent subalgebras of `A`. -/
def finiteSubalgebraDiagram (A : AlgebraSheaf X) : FiniteSubalgebra A ⥤ AlgebraSheaf X :=
  ObjectProperty.ι _ ⋙ Subobject.underlying

/-- The cocone of the inclusions of the finite quasi-coherent subalgebras in `A`. -/
def finiteSubalgebraCocone (A : AlgebraSheaf X) : Cocone (finiteSubalgebraDiagram A) :=
  Cocone.mk A
    { app := fun B ↦ B.obj.arrow
      naturality := fun _ _ f ↦ Subobject.underlying_arrow f.hom }

/-- The diagram `finiteSubalgebraDiagram A` sends a subalgebra to its sheaf of algebras. -/
@[simp]
theorem finiteSubalgebraDiagram_obj (A : AlgebraSheaf X) (B : FiniteSubalgebra A) :
    (finiteSubalgebraDiagram A).obj B = (B.obj : AlgebraSheaf X) :=
  rfl

/-- The vertex of `finiteSubalgebraCocone A` is `A`. -/
@[simp]
theorem finiteSubalgebraCocone_pt (A : AlgebraSheaf X) : (finiteSubalgebraCocone A).pt = A :=
  rfl

/-- The component of `finiteSubalgebraCocone A` at `B` is the inclusion of `B`. -/
@[simp]
theorem finiteSubalgebraCocone_ι_app (A : AlgebraSheaf X) (B : FiniteSubalgebra A) :
    (finiteSubalgebraCocone A).ι.app B = B.obj.arrow :=
  rfl

/-- A finite quasi-coherent subalgebra is of finite type. -/
theorem isQuasicoherentAndFinite_le (A : AlgebraSheaf X) :
    isQuasicoherentAndFinite A ≤ isQuasicoherentAndFiniteType A :=
  fun _ hB ↦ ⟨hB.1, hB.2.isFiniteType⟩

/-- A quasi-coherent subalgebra of finite type of an integral sheaf of algebras is finite. -/
theorem isQuasicoherentAndFiniteType_le {A : AlgebraSheaf X} (hA : A.IsIntegral) :
    isQuasicoherentAndFiniteType A ≤ isQuasicoherentAndFinite A :=
  fun B hB ↦ ⟨hB.1, IntegralSubalgebras.isFinite_subobject hA B hB.2⟩

/-- If `A` is integral, then the finite quasi-coherent subalgebras are those of finite type, as an
equivalence of categories. -/
def equivFiniteTypeSubalgebra {A : AlgebraSheaf X} (hA : A.IsIntegral) :
    FiniteSubalgebra A ≌ FiniteTypeSubalgebras.FiniteTypeSubalgebra A where
  functor := ObjectProperty.ιOfLE (isQuasicoherentAndFinite_le A)
  inverse := ObjectProperty.ιOfLE (isQuasicoherentAndFiniteType_le hA)
  unitIso := NatIso.ofComponents fun _ ↦ Iso.refl _
  counitIso := NatIso.ofComponents fun _ ↦ Iso.refl _

/-- The finite quasi-coherent subalgebras of an integral quasi-coherent sheaf of algebras form a
filtered category. -/
@[stacks 0817 "part (1), directedness"]
theorem isFiltered_finiteSubalgebra (A : AlgebraSheaf X) (hAqc : AlgebraSheaf.IsQuasicoherent A)
    (hAint : A.IsIntegral) : IsFiltered (FiniteSubalgebra A) :=
  have := FiniteTypeSubalgebraFiltered.isFiltered_finiteTypeSubalgebra A hAqc
  IsFiltered.of_equivalence (equivFiniteTypeSubalgebra hAint).symm

/-- A section of an integral sheaf of algebras comes from a finite quasi-coherent subalgebra if and
only if it comes from one of finite type. -/
theorem exists_finiteSubalgebra_section_iff {A : AlgebraSheaf X} (hAint : A.IsIntegral)
    {U : X.Opens} (x : A.right.obj.obj (op U)) :
    (∃ (B : FiniteSubalgebra A) (y : (B.obj : AlgebraSheaf X).right.obj.obj (op U)),
        B.obj.arrow.right.hom.app (op U) y = x) ↔
      ∃ (B : FiniteTypeSubalgebras.FiniteTypeSubalgebra A)
        (y : (B.obj : AlgebraSheaf X).right.obj.obj (op U)),
          B.obj.arrow.right.hom.app (op U) y = x := by
  constructor
  · rintro ⟨B, y, hy⟩
    exact ⟨⟨B.obj, isQuasicoherentAndFinite_le A B.obj B.property⟩, y, hy⟩
  · rintro ⟨B, y, hy⟩
    exact ⟨⟨B.obj, isQuasicoherentAndFiniteType_le hAint B.obj B.property⟩, y, hy⟩

end DCAG.AlgebraicGeometry.FiniteSubalgebras
