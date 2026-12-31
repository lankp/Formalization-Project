/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubalgebra/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.FiniteTypeSubalgebra.Coproducts
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic

/-!
# The quasi-coherent subalgebras of finite type

## Main definitions

* `DCAG.RelativeSpec.AlgebraSheaf.IsFiniteType`: `Γ(X, U) → A(U)` is of finite type for every affine
  open `U`
* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.FiniteTypeSubalgebra`: the category of
  quasi-coherent subalgebras of finite type of a sheaf of algebras

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.isFiltered_of_exists_join`: it is filtered if it is
  nonempty and any two of its objects are contained in a third.
* `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.isFiniteType_of_iso`: finite type is invariant under
  isomorphisms.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace DCAG.RelativeSpec.AlgebraSheaf

variable {X : Scheme.{u}}

/-- A sheaf of algebras is of finite type if its structure map is of finite type on the sections
over every affine open. -/
def IsFiniteType (A : AlgebraSheaf X) : Prop :=
  ∀ U : X.Opens, IsAffineOpen U → RingHom.FiniteType (A.hom.hom.app (.op U)).hom

end DCAG.RelativeSpec.AlgebraSheaf

namespace DCAG.AlgebraicGeometry.FiniteTypeSubalgebras

open DCAG.RelativeSpec

variable {X : Scheme.{u}}

/-- The category of sheaves of algebras on a scheme has binary coproducts, the tensor products. -/
instance hasBinaryCoproducts (X : Scheme.{u}) : HasBinaryCoproducts (AlgebraSheaf X) :=
  DCAG.UnderCoproducts.hasBinaryCoproducts

/-- A sheaf of algebras isomorphic to one of finite type is of finite type. -/
theorem isFiniteType_of_iso {A B : AlgebraSheaf X} (e : A ≅ B) (hA : A.IsFiniteType) :
    B.IsFiniteType := by
  intro U hU
  have hw : A.hom ≫ e.hom.right = B.hom := Under.w e.hom
  have happ : (B.hom.hom.app (.op U)).hom =
      (e.hom.right.hom.app (.op U)).hom.comp (A.hom.hom.app (.op U)).hom := by
    rw [← hw]; rfl
  have hinv : e.inv.right.hom.app (.op U) ≫ e.hom.right.hom.app (.op U) = 𝟙 _ :=
    congrArg (fun f : B ⟶ B ↦ f.right.hom.app (.op U)) e.inv_hom_id
  have hsurj : Function.Surjective (e.hom.right.hom.app (.op U)).hom := fun y ↦
    ⟨(e.inv.right.hom.app (.op U)).hom y, congr($(hinv).hom y)⟩
  rw [happ]
  exact (hA U hU).comp_surjective hsurj

/-- The category of quasi-coherent subalgebras of finite type of a sheaf of algebras `A`, a full
subcategory of the subobjects of `A`. It is an abbreviation, so that it has the structures of a full
subcategory. -/
abbrev FiniteTypeSubalgebra (A : AlgebraSheaf X) :=
  ObjectProperty.FullSubcategory fun B : Subobject A ↦
    (B : AlgebraSheaf X).IsQuasicoherent ∧ (B : AlgebraSheaf X).IsFiniteType

/-- The category of quasi-coherent subalgebras of finite type is filtered or empty if any two of its
objects are contained in a third. -/
theorem isFilteredOrEmpty_of_exists_join (A : AlgebraSheaf X)
    (h : ∀ B C : FiniteTypeSubalgebra A, ∃ D : FiniteTypeSubalgebra A,
      B.obj ≤ D.obj ∧ C.obj ≤ D.obj) :
    IsFilteredOrEmpty (FiniteTypeSubalgebra A) where
  cocone_objs B C :=
    ⟨(h B C).choose, ObjectProperty.homMk (h B C).choose_spec.1.hom,
      ObjectProperty.homMk (h B C).choose_spec.2.hom, trivial⟩
  cocone_maps _ Y f g :=
    ⟨Y, 𝟙 Y, by rw [ObjectProperty.hom_ext _ (Subsingleton.elim f.hom g.hom)]⟩

/-- The category of quasi-coherent subalgebras of finite type is filtered if it is nonempty and any
two of its objects are contained in a third. -/
theorem isFiltered_of_exists_join (A : AlgebraSheaf X)
    (hne : Nonempty (FiniteTypeSubalgebra A))
    (h : ∀ B C : FiniteTypeSubalgebra A, ∃ D : FiniteTypeSubalgebra A,
      B.obj ≤ D.obj ∧ C.obj ≤ D.obj) :
    IsFiltered (FiniteTypeSubalgebra A) :=
  let := hne
  let := isFilteredOrEmpty_of_exists_join A h
  IsFiltered.mk

end DCAG.AlgebraicGeometry.FiniteTypeSubalgebras
