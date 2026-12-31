/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Morphism.Composition
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBaseChangeTwist.SectionIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Hom
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChangeCompAlgebra
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Chart
public import SchemeTheory.Divisors.NormInvertible.Recognition

/-!
# Homomorphisms of graded algebras from unital homomorphisms

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.ofSituationHom`: a unital
  homomorphism of the sheaves of graded algebras underlying two `SheafGradedAlgebra`s, as a
  `SheafGradedAlgebraHom`.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

/-- A unital homomorphism of the underlying sheaves of graded algebras, as a homomorphism of
`SheafGradedAlgebra`s. -/
def ofSituationHom
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A) (situationAlgebra B)) :
    SheafGradedAlgebraHom A B where
  app := Φ.app
  app_mul i j U x y := Φ.map_mul i j (op U) x y
  app_one U := Φ.map_one (op U)

/-- The components of `ofSituationHom Φ` are those of `Φ`. -/
@[simp] theorem ofSituationHom_app
    (Φ : SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A) (situationAlgebra B))
    (n : ℤ) : (ofSituationHom Φ).app n = Φ.app n := rfl

end DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom
