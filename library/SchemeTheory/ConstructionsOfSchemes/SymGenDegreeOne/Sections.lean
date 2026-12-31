/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymGenDegreeOne/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.SitesAndSheaves.SymGenDegreeOne.Unit
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic

/-!
# Sections of a homogeneous piece of a symmetric algebra over an affine open

Let `X` be a scheme and `E` a quasi-coherent `𝒪_X`-module. The piece of degree `n` of `Sym(E)` is
the sheaf associated to `U ↦ Sym^n_{Γ(X, U)}(Γ(E, U))`. Over an affine open `V` the map from
`Sym^n_{Γ(X, V)}(Γ(E, V))` to the sections of the associated sheaf is surjective: the presheaf,
restricted to `V`, is locally isomorphic to the presheaf of base changes of
`Sym^n_{Γ(X, V)}(Γ(E, V))`, whose associated sheaf is the quasi-coherent sheaf of this module.

## Main results

* `DCAG.SymGraded.AffinePieces.surjective_sheafifyUnit_image_top`: the surjectivity over an affine
  open of `X`.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ImmersionRestrict
open scoped TensorProduct

namespace DCAG.SymGraded.AffinePieces

universe u

/-- The map from the presheaf of base changes of an `R`-module to its associated sheaf is surjective
on global sections. -/
theorem surjective_toTilde_top {R : CommRingCat.{u}} (N : ModuleCat.{u} R) :
    Function.Surjective fun x ↦ PresheafOfModules.Hom.app (AffineBaseChange.toTilde N)
      (op (⊤ : (Spec R).Opens)) x := by
  rw [show (⊤ : (Spec R).Opens) = AffineBaseChange.specBasicOpen (1 : R) from
    PrimeSpectrum.basicOpen_one.symm]
  exact AffineBaseChange.surjective_toTildeₗ_basicOpen N 1

variable {X : Scheme.{u}} (E : X.Modules) {V : X.Opens} (hV : IsAffineOpen V) (n : ℤ)

/-- The map from the presheaf of base changes of `Sym^n_{Γ(X, V)}(Γ(E, V))` to its sheafification is
surjective on the global sections of `Spec Γ(X, V)`. -/
theorem surjective_sheafifyUnit_affineBaseChange [E.IsQuasicoherent] :
    Function.Surjective fun x ↦ PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
        (AffineBaseChange.presheaf (pieceAt E V n))) (op (⊤ : (Spec Γ(X, V)).Opens)) x := by
  refine (DCAG.PresheafOfModules.surjective_sheafifyUnit_app_iff
    (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj) (tilde (pieceAt E V n))
    (AffineBaseChange.toTilde (pieceAt E V n))
    (AffineBaseChange.isLocallyInjective_toTilde (pieceAt E V n))
    (AffineBaseChange.isLocallySurjective_toTilde (pieceAt E V n)) (op ⊤)).2 ?_
  exact surjective_toTilde_top _

/-- Restrict the presheaf of symmetric powers of degree `n` along `Spec Γ(X, V) ⟶ X`. The map from
it to its sheafification is surjective on global sections. -/
theorem surjective_sheafifyUnit_presheafRestrict [E.IsQuasicoherent] :
    Function.Surjective fun x ↦ PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
        ((presheafRestrict hV.fromSpec).obj (siteGradedPiece E.val n)))
      (op (⊤ : (Spec Γ(X, V)).Opens)) x :=
  DCAG.PresheafOfModules.surjective_sheafifyUnit_app_of_isLocallyBijective _
    (toPiece E hV n) (isLocallyInjective_toPiece E hV n) (isLocallySurjective_toPiece E hV n)
    (op ⊤) (surjective_sheafifyUnit_affineBaseChange E n)

/-- Every section of the piece of degree `n` of `Sym(E)` over an affine open `V` is the image of an
element of `Sym^n_{Γ(X, V)}(Γ(E, V))`. The open is given as `W`, equal to the image of
`Spec Γ(X, V)`. -/
theorem surjective_sheafifyUnit_image_top [E.IsQuasicoherent] (W : X.Opens)
    (hW : hV.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V)).Opens) = W) :
    Function.Surjective fun x ↦ PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n))
      (op W) x := by
  subst hW
  have hunitinj := DCAG.AlgebraicGeometry.SheafifyRestrict.isLocallyInjective_sheafifyUnit
    (siteGradedPiece E.val n)
  have hunitsurj := DCAG.AlgebraicGeometry.SheafifyRestrict.isLocallySurjective_sheafifyUnit
    (siteGradedPiece E.val n)
  exact (DCAG.PresheafOfModules.surjective_sheafifyUnit_app_iff
    (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
    ((Scheme.Modules.restrictFunctor hV.fromSpec).obj
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (siteGradedPiece E.val n)))
    ((presheafRestrict hV.fromSpec).map
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
    (isLocallyInjective_presheafRestrict_map hV.fromSpec
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
    (isLocallySurjective_presheafRestrict_map hV.fromSpec
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
    (op ⊤)).1 (surjective_sheafifyUnit_presheafRestrict E hV n)

end DCAG.SymGraded.AffinePieces

end
