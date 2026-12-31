/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAlgebra/GradedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# Pullback of sheaves of graded algebras

## Main definitions

* `DCAG.Conormal.gradedPullback`: the pullback of a sheaf of graded algebras along a morphism of
  schemes.

## Main results

* `DCAG.Conormal.gradedPullback_mul_pullbackSection`, `DCAG.Conormal.gradedPullback_one_eval`:
  products and the unit are those of the pulled back sections.
* `DCAG.Conormal.gradedPullback_isQuasicoherent`: the pieces stay quasi-coherent.

## References

* [Stacks Project, Tag 0630](https://stacks.math.columbia.edu/tag/0630)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.Conormal

variable {Z X : Scheme.{u}} (g : Z ⟶ X)

/-- Over the whole preimage of an open the pullback of a section is the image of the section
under the unit of `g^* ⊣ g_*`. -/
lemma pullbackSection_self (M : X.Modules) (U : X.Opens) (a : M.val.obj (op U)) :
    Scheme.Modules.pullbackSection g M U (g ⁻¹ᵁ U) le_rfl a =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (op U) a := by
  have hid : (homOfLE (le_refl (g ⁻¹ᵁ U))).op = 𝟙 (op (g ⁻¹ᵁ U)) := Subsingleton.elim _ _
  exact ConcreteCategory.congr_hom
    ((congrArg ((Scheme.Modules.pullback g).obj M).presheaf.map hid).trans
      (((Scheme.Modules.pullback g).obj M).presheaf.map_id _)) _

variable (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)

/-- The pullback of a sheaf of graded algebras along a morphism of schemes. -/
noncomputable def gradedPullback : SheafOfModules.GradedAlgebra.{u, u} Z.ringCatSheaf :=
  DCAG.RingedSpace.pullbackGradedAlgebra g.toLRSHom.toShHom A

/-- The degree-`n` piece of the pullback is the pullback of the degree-`n` piece. -/
@[simp] lemma gradedPullback_piece (n : ℤ) :
    (gradedPullback g A).piece n = (Scheme.Modules.pullback g).obj (A.piece n) := rfl

/-- The graded pieces of the pullback are quasi-coherent if the given pieces are ([Stacks, Tag
01BG]). -/
lemma gradedPullback_isQuasicoherent (hA : ∀ n : ℤ, (A.piece n).IsQuasicoherent) (n : ℤ) :
    ((gradedPullback g A).piece n).IsQuasicoherent :=
  have := hA n
  AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g (A.piece n)

/-- A piece of the pullback is zero wherever the corresponding piece is. -/
lemma gradedPullback_isZero {n : ℤ} (hn : Limits.IsZero (A.piece n)) :
    Limits.IsZero ((gradedPullback g A).piece n) :=
  (Scheme.Modules.pullback g).map_isZero hn

/-- The product of the pullbacks of two homogeneous sections over an open `U` of the target is the
pullback of their product. -/
lemma gradedPullback_mul_pullbackSection (i j : ℤ) (U : X.Opens)
    (a : (A.piece i).val.obj (op U)) (b : (A.piece j).val.obj (op U)) :
    ((gradedPullback g A).mul i j).app (op (g ⁻¹ᵁ U))
        (Scheme.Modules.pullbackSection g (A.piece i) U (g ⁻¹ᵁ U) le_rfl a)
        (Scheme.Modules.pullbackSection g (A.piece j) U (g ⁻¹ᵁ U) le_rfl b) =
      Scheme.Modules.pullbackSection g (A.piece (i + j)) U (g ⁻¹ᵁ U) le_rfl
        ((A.mul i j).app (op U) a b) := by
  rw [pullbackSection_self g (A.piece i) U a, pullbackSection_self g (A.piece j) U b,
    pullbackSection_self g (A.piece (i + j)) U ((A.mul i j).app (op U) a b)]
  exact DCAG.RingedSpace.pullbackGradedAlgebra_mul_pullbackUnit g.toLRSHom.toShHom A i j U a b

/-- The unit of the pulled-back algebra is the pullback of the unit. -/
lemma gradedPullback_one_eval (U : X.Opens) :
    (gradedPullback g A).one.eval (op (g ⁻¹ᵁ U)) =
      Scheme.Modules.pullbackSection g (A.piece 0) U (g ⁻¹ᵁ U) le_rfl (A.one.eval (op U)) := by
  rw [pullbackSection_self g (A.piece 0) U (A.one.eval (op U))]
  exact DCAG.RingedSpace.pullbackGradedAlgebra_one_eval g.toLRSHom.toShHom A U

end DCAG.Conormal

end
