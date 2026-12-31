/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IntegralApproximation/Subalgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness

/-!
# Subalgebras of an integral sheaf of algebras

## Main results

* `DCAG.AlgebraicGeometry.IntegralSubalgebras.injective_app_of_mono`: a monomorphism of sheaves of
  algebras is injective on sections.
* `DCAG.AlgebraicGeometry.IntegralSubalgebras.isIntegral_of_mono`: a subalgebra of an integral sheaf
  of algebras is integral.
* `DCAG.AlgebraicGeometry.IntegralSubalgebras.isFinite_of_mono`: it is finite if it is of finite
  type.

## Implementation notes

`TopCat.Sheaf` is a definition that instance search does not unfold; so the instance for coproducts
is stated for it.

## References

* [Stacks Project, Tag 0817](https://stacks.math.columbia.edu/tag/0817)
* [Stacks Project, Tag 02JJ](https://stacks.math.columbia.edu/tag/02JJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec

universe u

namespace DCAG.AlgebraicGeometry.IntegralSubalgebras

variable {X : Scheme.{u}}

/-- The category of sheaves of commutative rings on a topological space has binary coproducts. -/
instance hasBinaryCoproducts (T : TopCat.{u}) :
    HasBinaryCoproducts (TopCat.Sheaf CommRingCat.{u} T) :=
  ⟨fun _ ↦ HasColimit.mk ⟨Sheaf.sheafifyCocone (colimit.cocone _),
    Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩⟩

/-- The functor from sheaves of algebras to sheaves of rings preserves monomorphisms. -/
theorem underForget_preservesMonomorphisms (X : Scheme.{u}) :
    (Under.forget X.sheaf).PreservesMonomorphisms :=
  preservesMonomorphisms_of_preservesLimitsOfShape _

/-- The functor from sheaves of commutative rings to presheaves preserves monomorphisms. -/
theorem sheafForget_preservesMonomorphisms (T : TopCat.{u}) :
    (TopCat.Sheaf.forget CommRingCat.{u} T).PreservesMonomorphisms :=
  let : PreservesLimitsOfShape WalkingCospan (TopCat.Sheaf.forget CommRingCat.{u} T) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (sheafToPresheaf _ _))
  preservesMonomorphisms_of_preservesLimitsOfShape _

/-- A monomorphism of sheaves of algebras is injective on the sections over every open. -/
theorem injective_app_of_mono {A B : AlgebraSheaf X} (i : B ⟶ A) [Mono i] (U : X.Opens) :
    Function.Injective (i.right.hom.app (op U)).hom := by
  have := underForget_preservesMonomorphisms X
  have : Mono i.right := (Under.forget X.sheaf).map_mono i
  have := sheafForget_preservesMonomorphisms (T := (X : TopCat))
  have : Mono i.right.hom :=
    (TopCat.Sheaf.forget CommRingCat.{u} (X : TopCat)).map_mono i.right
  have : Mono (i.right.hom.app (op U)) := inferInstance
  exact ConcreteCategory.injective_of_mono_of_preservesPullback _

/-- The structure map of `A` on sections is that of `B` followed by `i : B ⟶ A`. -/
theorem app_eq_comp_of_hom {A B : AlgebraSheaf X} (i : B ⟶ A) (U : X.Opens) :
    (A.hom.hom.app (op U)).hom =
      (i.right.hom.app (op U)).hom.comp (B.hom.hom.app (op U)).hom := by
  rw [← Under.w i]; rfl

/-- A subalgebra of an integral sheaf of algebras is integral. -/
theorem isIntegral_of_mono {A B : AlgebraSheaf X} (hA : A.IsIntegral) (i : B ⟶ A) [Mono i] :
    B.IsIntegral := by
  intro U hU
  refine RingHom.IsIntegral.tower_bot (B.hom.hom.app (op U)).hom (i.right.hom.app (op U)).hom
    (injective_app_of_mono i U) ?_
  rw [← app_eq_comp_of_hom i U]
  exact hA U hU

/-- A subalgebra of finite type of an integral sheaf of algebras is finite. -/
theorem isFinite_of_mono {A B : AlgebraSheaf X} (hA : A.IsIntegral) (i : B ⟶ A) [Mono i]
    (hB : B.IsFiniteType) : B.IsFinite :=
  (isIntegral_of_mono hA i).isFinite_of_isFiniteType hB

/-- A subobject of finite type of an integral sheaf of algebras is finite. -/
theorem isFinite_subobject {A : AlgebraSheaf X} (hA : A.IsIntegral) (B : Subobject A)
    (hB : (B : AlgebraSheaf X).IsFiniteType) : (B : AlgebraSheaf X).IsFinite :=
  isFinite_of_mono hA B.arrow hB

end DCAG.AlgebraicGeometry.IntegralSubalgebras
