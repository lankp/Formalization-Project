/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjF1Dehomogenization/Universal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import SchemeTheory.ConstructionsOfSchemes.ProjF1Dehomogenization.Basic

/-!
# Restriction of a multiplicative family along a homomorphism of graded algebras

## Main definitions

* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.GradedSectionAlgebraHom.precomp`: a multiplicative
  family of maps out of a graded algebra `G'`, composed with a unital homomorphism `G ⟶ G'`.
  Together with the universal property of the tensor algebra it gives families out of the tensor
  algebra of an invertible sheaf.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01CI](https://stacks.math.columbia.edu/tag/01CI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjRepresentsF1
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.ProjF1Dehomogenization

universe w t a v u

section Datum

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}
  {G G' : SheafOfModules.GradedAlgebra.{t, a} R} {W : Cᵒᵖ} {B : Type w} [CommRing B]

/-- The composite of a multiplicative family of maps out of `G'` with a unital homomorphism of
graded algebras `G ⟶ G'`. -/
def GradedSectionAlgebraHom.precomp (φ : SheafOfModules.GradedAlgebra.UnitalHom G G')
    (Θ : GradedSectionAlgebraHom G' W B) : GradedSectionAlgebraHom G W B where
  toFun n := (Θ.toFun n).comp
    { toFun := (φ.app n).val.app W
      map_zero' := map_zero _
      map_add' := map_add _ }
  map_gmul i j x y :=
    Eq.trans (congrArg (Θ.toFun (i + j)) (φ.map_mul i j W x y)) (Θ.map_gmul i j _ _)
  map_gone := Eq.trans (congrArg (Θ.toFun 0) (φ.map_one W)) Θ.map_gone

/-- The degree-`n` coefficient map of `Θ.precomp φ` sends a section `x` of `G.piece n` over `W` to
`Θ.toFun n` applied to the component of `φ` at `n`, evaluated at `x`. -/
@[simp]
theorem GradedSectionAlgebraHom.precomp_toFun
    (φ : SheafOfModules.GradedAlgebra.UnitalHom G G') (Θ : GradedSectionAlgebraHom G' W B)
    (n : ℤ) (x : (G.piece n).val.obj W) :
    (Θ.precomp φ).toFun n x = Θ.toFun n ((φ.app n).val.app W x) :=
  rfl

end Datum

end DCAG.AlgebraicGeometry.ProjF1Dehomogenization

end
