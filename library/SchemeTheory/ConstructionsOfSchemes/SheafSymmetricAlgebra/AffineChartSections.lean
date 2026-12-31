/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/AffineChartSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationUnitSections
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic

/-!
# The sections of `Sym^n(E)` over an affine open

Let `E` be a quasi-coherent module on a scheme `X` and `V` an affine open. The map `Sym^n_{Γ(X,
V)}(Γ(E, V)) ⟶ Γ(V, Sym^n(E))` is bijective.

## Main results

* `bijective_sheafifyUnit_app_of_isAffineOpen`: over an affine open `V`, `Sym^n_{Γ(X, V)}(Γ(E, V)) ⟶
  Γ(V, Sym^n(E))` is bijective.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open PresheafOfModules
open DCAG.AlgebraicGeometry.ImmersionRestrict

namespace DCAG.SymGraded

universe u

open DCAG.SymGraded.AffinePieces

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {V : X.Opens}
  (hV : IsAffineOpen V) (n : ℤ)

omit [E.IsQuasicoherent] hV in
/-- The global sections on `Spec Γ(X, V)` of the sheaf associated to `Sym^n_{Γ(X, V)}(Γ(E, V))` are
the module itself. -/
theorem bijective_toTilde_app_top : Function.Bijective
    (Hom.app (DCAG.AffineBaseChange.toTilde (pieceAt E V n))
      (op (⊤ : (Spec Γ(X, V)).Opens))) := by
  have h := DCAG.AffineBaseChange.bijective_toTildeₗ_basicOpen (pieceAt E V n) (1 : Γ(X, V))
  rw [show DCAG.AffineBaseChange.specBasicOpen (1 : Γ(X, V)) =
    (⊤ : (Spec Γ(X, V)).Opens) from PrimeSpectrum.basicOpen_one] at h
  exact h

include hV in
/-- The map from the presheaf of base changes of `Sym^n_{Γ(X, V)}(Γ(E, V))` to the presheaf of
symmetric powers of sections is bijective on global sections of `Spec Γ(X, V)`. -/
theorem bijective_toPiece_app_top : Function.Bijective
    (Hom.app (toPiece E hV n) (op (⊤ : (Spec Γ(X, V)).Opens))) := by
  have h := bijective_toPieceₗ_basicOpen E hV n (1 : Γ(X, V))
  rw [show DCAG.AffineBaseChange.specBasicOpen (1 : Γ(X, V)) =
    (⊤ : (Spec Γ(X, V)).Opens) from PrimeSpectrum.basicOpen_one] at h
  exact h

omit [E.IsQuasicoherent] hV in
/-- The presheaf of base changes of `Sym^n_{Γ(X, V)}(Γ(E, V))` and its sheafification have the same
global sections on `Spec Γ(X, V)`. -/
theorem bijective_sheafifyUnit_app_baseChange_top :
    Function.Bijective (Hom.app (sheafifyUnit (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
      (DCAG.AffineBaseChange.presheaf (pieceAt E V n)))
      (op (⊤ : (Spec Γ(X, V)).Opens))) :=
  (DCAG.PresheafOfModules.bijective_sheafifyUnit_app_iff
    (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj) (tilde (pieceAt E V n))
    (DCAG.AffineBaseChange.toTilde (pieceAt E V n))
    (DCAG.AffineBaseChange.isLocallyInjective_toTilde (pieceAt E V n))
    (DCAG.AffineBaseChange.isLocallySurjective_toTilde (pieceAt E V n))
    (op (⊤ : (Spec Γ(X, V)).Opens))).2 (bijective_toTilde_app_top E n)

include hV in
/-- The restriction to `Spec Γ(X, V)` of the presheaf of `n`-th symmetric powers and its
sheafification have the same global sections. -/
theorem bijective_sheafifyUnit_app_restrict_top :
    Function.Bijective (Hom.app (sheafifyUnit (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
      ((presheafRestrict hV.fromSpec).obj (siteGradedPiece E.val n)))
      (op (⊤ : (Spec Γ(X, V)).Opens))) :=
  DCAG.PresheafOfModules.bijective_sheafifyUnit_app_of_isLocallyBijective
    (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj) (toPiece E hV n)
    (isLocallyInjective_toPiece E hV n) (isLocallySurjective_toPiece E hV n)
    (op (⊤ : (Spec Γ(X, V)).Opens)) (bijective_sheafifyUnit_app_baseChange_top E n)
    (bijective_toPiece_app_top E hV n).2

include hV in
/-- Over an affine open `V`, `Sym^n_{Γ(X, V)}(Γ(E, V)) ⟶ Γ(V, Sym^n(E))` is bijective. -/
theorem bijective_sheafifyUnit_app_of_isAffineOpen :
    Function.Bijective (Hom.app
      (sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n))
      (op V)) := by
  have h : Function.Bijective (Hom.app
      (sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n))
      (op (hV.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V)).Opens)))) := by
    have _hi := DCAG.AlgebraicGeometry.SheafifyRestrict.isLocallyInjective_sheafifyUnit
      (siteGradedPiece E.val n)
    have _hs := DCAG.AlgebraicGeometry.SheafifyRestrict.isLocallySurjective_sheafifyUnit
      (siteGradedPiece E.val n)
    exact (DCAG.PresheafOfModules.bijective_sheafifyUnit_app_iff
      (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
      ((Scheme.Modules.restrictFunctor hV.fromSpec).obj
        ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
          (siteGradedPiece E.val n)))
      ((presheafRestrict hV.fromSpec).map
        (sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
      (isLocallyInjective_presheafRestrict_map hV.fromSpec
        (sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
      (isLocallySurjective_presheafRestrict_map hV.fromSpec
        (sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
      (op (⊤ : (Spec Γ(X, V)).Opens))).1 (bijective_sheafifyUnit_app_restrict_top E hV n)
  rw [show hV.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V)).Opens) = V from
    (Scheme.Hom.image_top_eq_opensRange hV.fromSpec).trans hV.opensRange_fromSpec] at h
  exact h

end DCAG.SymGraded

end
