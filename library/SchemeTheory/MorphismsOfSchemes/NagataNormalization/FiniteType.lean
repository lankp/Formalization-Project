/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NagataNormalization/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.List.TFAE
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import SchemeTheory.PropertiesOfSchemes.NagataNormalization.LocalProperty
public import Preliminaries.CommutativeAlgebra.Nagata.Examples

/-!
# Nagata schemes and morphisms locally of finite type

## Main results

* `AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType`: a scheme locally of finite type over a
  Nagata scheme is Nagata.
* `AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType_over_field`: a scheme locally of finite
  type over a field is Nagata.

## References

* [Stacks Project, Tag 035A](https://stacks.math.columbia.edu/tag/035A)
* [Stacks Project, Tag 035B](https://stacks.math.columbia.edu/tag/035B)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A scheme locally of finite type over a Nagata scheme is Nagata ([Stacks, Tag 035A]). -/
@[stacks 035A "nagata", ega "IV 7.7.2" "finite type stability"]
theorem isNagataScheme_of_locallyOfFiniteType {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (hS : IsNagataScheme S) : IsNagataScheme X := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hS (f.base x)
  obtain ⟨V, hVaff, hxV, hVsub⟩ :=
    exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U.1) (by simpa using hxU)
  refine ⟨⟨V, hVaff⟩, hxV, ?_⟩
  let : Algebra Γ(S, U.1) Γ(X, V) := (f.appLE U.1 V hVsub).hom.toAlgebra
  let : Algebra.FiniteType Γ(S, U.1) Γ(X, V) :=
    LocallyOfFiniteType.finiteType_appLE f U.2 hVaff hVsub
  have h : ∀ (T : Type u) [CommRing T] [Algebra Γ(S, U.1) T]
      [Algebra.FiniteType Γ(S, U.1) T], IsNagataRing T :=
    ((isNagataRing_tfae (R := Γ(S, U.1))).out 1 2).mp hU
  exact h Γ(X, V)

/-- The spectrum of a field is a Nagata scheme. -/
theorem isNagataScheme_spec_of_field (k : Type u) [Field k] :
    IsNagataScheme (Spec (.of k)) := fun _ ↦
  ⟨⟨⊤, isAffineOpen_top _⟩, Set.mem_univ _,
    CommRing.isNagataRing_propertyIsLocal.of_ringEquiv
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv IsNagataRing.of_field⟩

/-- A scheme locally of finite type over a field is Nagata ([Stacks, Tag 035B]). -/
@[stacks 035B "field"]
theorem isNagataScheme_of_locallyOfFiniteType_over_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : IsNagataScheme X :=
  isNagataScheme_of_locallyOfFiniteType f (isNagataScheme_spec_of_field k)

end AlgebraicGeometry
