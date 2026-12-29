/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedExtensionScalarsCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp

/-!
# The comparison of derived extension of scalars, transported along an equality of ring maps

For a homomorphism `ψ : A →+* C` of commutative rings,
`CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.comparison` compares derived
extension of scalars along `ψ` with the degreewise one followed by localization. This file states
the comparison with its target spelled as that composite, and its compatibility with equalities of
ring maps and with composites of ring maps.

## Main definitions

* `CochainComplex.DerivedExtensionScalars.extendScalarsComparison`: the comparison, with its
  target spelled as degreewise extension of scalars followed by the localization functor.

## References

* [Stacks Project, Tag 06Y5](https://stacks.math.columbia.edu/tag/06Y5)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u wA wC

namespace CochainComplex.DerivedExtensionScalars

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [HasDerivedCategory.{wA} (ModuleCat.{u} A)] [HasDerivedCategory.{wC} (ModuleCat.{u} C)]

/-- The comparison from derived extension of scalars along `ψ` to degreewise extension of scalars
followed by the localization functor. -/
def extendScalarsComparison (ψ : A →+* C) [(ModuleCat.extendScalars.{u, u, u} ψ).Additive] :
    DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} ψ).functor ⟶
      (ModuleCat.extendScalars.{u, u, u} ψ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  (totalDerivedExtensionScalars.{u, u, u} ψ).comparison

end CochainComplex.DerivedExtensionScalars

end
