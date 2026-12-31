/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedOnComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris

/-!
# The complement of the open subspace of an elementary distinguished square

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of algebraic spaces.

## Main definitions

* `AlgebraicGeometry.Space.edsComplementPoints`: the set `T = |X| \ |U|`.
* `AlgebraicGeometry.Space.edsEtalePreimageComplementPoints`: its preimage in `|V|`.

## References

* [Stacks Project, Tag 08GG](https://stacks.math.columbia.edu/tag/08GG)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The set `T = |X| \ |U|` of the points of an algebraic space `X` outside an open subspace `U`. -/
def edsComplementPoints {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Uo : Subfunctor X) :
    Set (points B S hS X) :=
  (Set.range (pointsMap B S hS Uo.toFunctor Uo.ι))ᶜ

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The points of the open subspace of an elementary distinguished square are the image of `|U|`. -/
theorem range_pointsMap_edsOpenHom :
    Set.range (pointsMap B S hS (edsOpen B S hS hsq).1 (edsOpenHom B S hS hsq).hom) =
      Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) :=
  rfl

/-- The image of `|U ×_X V|` in `|X|` lies in that of `|U|`. -/
theorem range_pointsMap_edsInterHom_subset :
    Set.range (pointsMap B S hS (edsInter B S hS hsq).1 (edsInterHom B S hS hsq).hom) ⊆
      Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) := by
  have h : (edsInterHom B S hS hsq).hom =
      (edsFst B S hS hsq).hom ≫ (edsOpenHom B S hS hsq).hom := rfl
  rw [h, pointsMap_comp]
  exact Set.range_comp_subset_range _ _

/-- The set `j^{-1}T` of the points of `V` over `T = |X| \ |U|`. -/
def edsEtalePreimageComplementPoints :
    Set (points B S hS (edsEtale B S hS hsq).1) :=
  pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹'
    edsComplementPoints B S hS Uo

end Square

end AlgebraicGeometry.Space
