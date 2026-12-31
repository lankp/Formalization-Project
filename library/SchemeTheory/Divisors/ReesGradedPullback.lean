/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesGradedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.SheavesOfModules.SymmetricPullback.Commutes
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.Divisors.ConormalAlgebra.Pieces
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.ReesAlgebraComap

/-!
# The pullback of the Rees algebra

Let `g : Z ⟶ X` be a morphism of schemes and `ℐ` an ideal sheaf on `X`. The functions `g^♯` give a
homomorphism of graded algebras from `g^* ⨁ₙ ℐⁿ` to the Rees algebra of `ℐ 𝒪_Z`.

## Main definitions

* `DCAG.Blowup.reesComapUnitalHom`: the homomorphism from `⨁ₙ ℐⁿ` to `g_* ⨁ₙ (ℐ 𝒪_Z)ⁿ`.
* `DCAG.Blowup.reesGradedPullbackHom`: its adjoint, from `g^* ⨁ₙ ℐⁿ` to `⨁ₙ (ℐ 𝒪_Z)ⁿ`.

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open SheafOfModules.GradedAlgebra

universe u

namespace DCAG.Blowup

variable {Z X : Scheme.{u}} (g : Z ⟶ X) (I : X.IdealSheafData)

/-- The homomorphism of graded algebras from `⨁ₙ ℐⁿ` to `g_* ⨁ₙ (ℐ 𝒪_Z)ⁿ`. -/
noncomputable def reesComapUnitalHom :
    UnitalHom (reesGradedAlgebra I)
      (DCAG.RingedSpace.pushforwardAlgebra g.toLRSHom.toShHom
        (reesGradedAlgebra (I.comap g))) where
  app n := reesPieceComap g I n
  map_mul i j U x y := by
    obtain ⟨U⟩ := U
    exact reesPieceComap_mul g I i j U x y
  map_one U := by
    obtain ⟨U⟩ := U
    exact reesPieceComap_one g I U

/-- The component of `reesComapUnitalHom` in degree `n` is `reesPieceComap`. -/
@[simp] lemma reesComapUnitalHom_app (n : ℤ) :
    (reesComapUnitalHom g I).app n = reesPieceComap g I n := rfl

/-- The homomorphism of graded algebras from `g^* ⨁ₙ ℐⁿ` to `⨁ₙ (ℐ 𝒪_Z)ⁿ`, adjoint to
`reesComapUnitalHom`. -/
noncomputable def reesGradedPullbackHom :
    UnitalHom (DCAG.Conormal.gradedPullback g (reesGradedAlgebra I))
      (reesGradedAlgebra (I.comap g)) :=
  DCAG.RingedSpace.transposeUnitalHom g.toLRSHom.toShHom (reesComapUnitalHom g I)

/-- On the pullback of a section of `ℐⁿ`, the homomorphism `reesGradedPullbackHom` is
`reesPieceComap`. -/
lemma reesGradedPullbackHom_pullbackSection (n : ℤ) (V : X.Opens)
    (a : (reesPiece I n).val.obj (op V)) :
    ((reesGradedPullbackHom g I).app n).val.app (op (g ⁻¹ᵁ V))
        (Scheme.Modules.pullbackSection g (reesPiece I n) V (g ⁻¹ᵁ V) le_rfl a) =
      (reesPieceComap g I n).val.app (op V) a := by
  rw [DCAG.Conormal.pullbackSection_self g (reesPiece I n) V a]
  exact DCAG.RingedSpace.transposeApp_pullbackUnit g.toLRSHom.toShHom
    (reesComapUnitalHom g I) n V a

/-- As a function, the image of the pullback of a section `a` of `ℐⁿ` is the pullback of the
function `a`. -/
lemma reesPieceAmbient_reesGradedPullbackHom_pullbackSection (n : ℤ) (V : X.Opens)
    (a : (reesPiece I n).val.obj (op V)) :
    reesPieceAmbient (I.comap g) n (g ⁻¹ᵁ V)
        (((reesGradedPullbackHom g I).app n).val.app (op (g ⁻¹ᵁ V))
          (Scheme.Modules.pullbackSection g (reesPiece I n) V (g ⁻¹ᵁ V) le_rfl a)) =
      (g.app V) (reesPieceAmbient I n V a) :=
  (congrArg (reesPieceAmbient (I.comap g) n (g ⁻¹ᵁ V))
      (reesGradedPullbackHom_pullbackSection g I n V a)).trans
    (reesPieceAmbient_comap g I n V a)

/-- The homomorphism `reesGradedPullbackHom` for the graded algebras of `reesSituation`. -/
noncomputable def reesSituationGradedPullbackHom :
    UnitalHom (DCAG.Conormal.gradedPullback g (reesSituation I).algebra)
      (reesSituation (I.comap g)).algebra :=
  reesGradedPullbackHom g I

end DCAG.Blowup

end
