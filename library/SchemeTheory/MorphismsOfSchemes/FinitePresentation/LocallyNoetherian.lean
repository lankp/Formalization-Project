/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/LocallyNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Finite presentation over locally Noetherian schemes

* `AlgebraicGeometry.finitePresentation_of_finiteType`: a morphism of finite type to a locally
  Noetherian scheme is of finite presentation.

## References

* [Stacks Project, Tag 01TX](https://stacks.math.columbia.edu/tag/01TX)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory LocallyOfFiniteType

universe u

add_to_stacks 01TX "part (1)"
  AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType
add_to_sga "1 IX 4.10" "more general"
  AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType
add_to_sga "1 IX 4.12" "partial"
  AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType
add_to_sga "1 IX 4.7" "partial"
  AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType
add_to_sga "3 V 6.1" "partial"
  AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType

/-- **Stacks 01TX, (2).** A morphism of finite type to a locally Noetherian scheme is of finite
presentation. -/
@[stacks 01TX "part (2)"]
theorem finitePresentation_of_finiteType {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] [QuasiCompact f] :
    AlgebraicGeometry.FinitePresentation f :=
  ⟨inferInstance, inferInstance, by
    let _ := isLocallyNoetherian f; infer_instance⟩

end AlgebraicGeometry
