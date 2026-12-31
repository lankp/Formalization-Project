/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SingularLocus/JTwoStandardClasses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Nagata.Defs
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoCriteria

/-!
# Schemes over a field are J-2

## Main results

* `AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType_over_field`: a scheme locally of finite type
  over a field is J-2.

## References

* [Stacks Project, Tag 07R5](https://stacks.math.columbia.edu/tag/07R5)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme locally of finite type over a Noetherian J-2 ring is J-2. -/
private theorem isJ2_of_locallyOfFiniteType_of_isJ2 (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hR : _root_.IsJ2 R) {X : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ Spec (.of R))
    [LocallyOfFiniteType f] : IsJ2 X :=
  isJ2_of_locallyOfFiniteType_of_isLocallyNoetherian ((isJ2_Spec_iff R).mpr hR) f

/-- A scheme locally of finite type over a field is J-2 ([Stacks, Tag 07R5]). -/
@[stacks 07R5 "field_case", ega "IV 6.12.6" "(ii), field base", sga "5 I 3.1.1" "field base"]
theorem isJ2_of_locallyOfFiniteType_over_field (k : Type u) [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : IsJ2 X :=
  isJ2_of_locallyOfFiniteType_of_isJ2 k ((isJ2_of_standard_classes_and_finiteType.{u, u}).1 k) f

end AlgebraicGeometry.Scheme
