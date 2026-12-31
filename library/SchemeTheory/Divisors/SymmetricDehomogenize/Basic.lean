/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricDehomogenize/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import SchemeTheory.ConstructionsOfSchemes.GoodOpenClose.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjF1Dehomogenization.Trivialization
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme

/-!
# Dehomogenization of the symmetric algebra

Let `g : X ⟶ T` be a morphism of schemes, `F` a module on `T` and `κ : F ⟶ g_*𝒪_X` a morphism. By
the universal property of the symmetric algebra, `κ` induces a morphism of graded algebras `Sym F ⟶
g_*𝒪_X`. For an open `U` of `T` and a ring homomorphism `φ : Γ(X, g⁻¹U) → B` this gives a ring
homomorphism `Γ(U, Sym F) → B`.

## Main definitions

* `DCAG.SymmetricDehomogenize.gradedHom`: the morphism `Sym F ⟶ g_*𝒪_X`.
* `DCAG.SymmetricDehomogenize.datum`: that morphism followed by `φ`, in each degree.
* `DCAG.SymmetricDehomogenize.dehomogenize`: the ring homomorphism `Γ(U, Sym F) → B`.

## Main results

* `DCAG.SymmetricDehomogenize.gradedHom_degree_one`: the morphism is `κ` in degree one.
* `DCAG.SymmetricDehomogenize.dehomogenize_of_one`: the value on the element of degree one given by
  a section of `F`.
* `DCAG.SymmetricDehomogenize.dehomogenize_strHom_app`: the value on functions on `U`.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.SymGraded

universe u

namespace DCAG.SymmetricDehomogenize

variable {X T : Scheme.{u}} (g : X ⟶ T) (F : T.Modules)

/-- The values of a morphism `F ⟶ g_*𝒪_X` commute. -/
theorem pairwiseCommutes_pushforwardUnit (κ : F ⟶ pushforwardUnit g) :
    SheafOfModules.GradedAlgebra.PairwiseCommutes
      (A := pushforwardUnitGradedAlgebra g) κ :=
  fun W _ _ ↦ isCommutativeRingSheaf_scheme X (op (g ⁻¹ᵁ W.unop)) _ _

variable (κ : F ⟶ pushforwardUnit g)

/-- The morphism of graded algebras `Sym F ⟶ g_*𝒪_X` induced by `κ`. -/
def gradedHom :
    SheafOfModules.GradedAlgebra.UnitalHom (Scheme.Modules.symmetricAlgebra T F)
      (pushforwardUnitGradedAlgebra g) :=
  (isSymmetricAlgebra_symmetricAlgebra T F).isUniversal.desc
    (pushforwardUnitGradedAlgebra g) κ (pairwiseCommutes_pushforwardUnit g F κ)

/-- In degree one, `gradedHom g F κ` is `κ`. -/
theorem gradedHom_degree_one :
    symmetricAlgebraGen T F ≫ (gradedHom g F κ).app 1 = κ :=
  (isSymmetricAlgebra_symmetricAlgebra T F).isUniversal.desc_extends _ _ _

variable (U : T.Opens) {B : Type u} [CommRing B]
  (φ : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) →+* B)

/-- The morphism `gradedHom g F κ` on the sections over `U`, followed by `φ`, in each degree. -/
def datum : GradedSectionAlgebraHom (Scheme.Modules.symmetricAlgebra T F) (op U) B :=
  GradedSectionAlgebraHom.precomp (gradedHom g F κ) (pushforwardUnitDatum g φ)

/-- The value of `datum g F κ U φ` on a section of degree `n`. -/
@[simp]
theorem datum_toFun (n : ℤ)
    (x : ((Scheme.Modules.symmetricAlgebra T F).piece n).val.obj (op U)) :
    (datum g F κ U φ).toFun n x =
      φ (ofPushforwardUnit g (((gradedHom g F κ).app n).val.app (op U) x)) :=
  rfl

/-! ### The ring homomorphism out of the graded ring of sections -/

variable (hqc : IsQuasicoherentPieces F)

/-- The component of degree `n` of `datum g F κ U φ`, for a natural number `n`. -/
def pieceHom (n : ℕ) : (schemeSheafGradedAlgebra F hqc).sectionPieces U n →+ B :=
  (datum g F κ U φ).toFun (n : ℤ)

/-- The component of degree zero maps the unit to `1`. -/
theorem pieceHom_one :
    pieceHom g F κ U φ hqc 0 ((schemeSheafGradedAlgebra F hqc).one U) = 1 :=
  (datum g F κ U φ).map_gone

/-- The components are multiplicative. -/
theorem pieceHom_mul (i j : ℕ) (x : (schemeSheafGradedAlgebra F hqc).sectionPieces U i)
    (y : (schemeSheafGradedAlgebra F hqc).sectionPieces U j) :
    pieceHom g F κ U φ hqc (i + j)
        (((schemeSheafGradedAlgebra F hqc).mul (i : ℤ) (j : ℤ)).app U x y) =
      pieceHom g F κ U φ hqc i x * pieceHom g F κ U φ hqc j y :=
  (datum g F κ U φ).map_gmul (i : ℤ) (j : ℤ) x y

/-- The ring homomorphism `Γ(U, Sym F) → B` given by `κ : F ⟶ g_*𝒪_X` and `φ : Γ(X, g⁻¹U) → B`. -/
def dehomogenize : (schemeSheafGradedAlgebra F hqc).sectionRing U →+* B :=
  DirectSum.toSemiring (pieceHom g F κ U φ hqc) (pieceHom_one g F κ U φ hqc)
    (fun {i j} x y ↦ pieceHom_mul g F κ U φ hqc i j x y)

/-- The value of the dehomogenization on a homogeneous element. -/
@[simp]
theorem dehomogenize_of {n : ℕ} (x : (schemeSheafGradedAlgebra F hqc).sectionPieces U n) :
    dehomogenize g F κ U φ hqc
        (DirectSum.of ((schemeSheafGradedAlgebra F hqc).sectionPieces U) n x) =
      (datum g F κ U φ).toFun (n : ℤ) x :=
  DirectSum.toSemiring_of _ _ _ n x

/-- The dehomogenization maps the element of degree one given by a section `m` of `F` to `φ (κ m)`.
-/
@[simp]
theorem dehomogenize_of_one (m : F.val.obj (op U)) :
    dehomogenize g F κ U φ hqc
        (DirectSum.of ((schemeSheafGradedAlgebra F hqc).sectionPieces U) 1
          ((symmetricAlgebraGen T F).val.app (op U) m)) =
      φ (ofPushforwardUnit g (κ.val.app (op U) m)) :=
  (dehomogenize_of g F κ U φ hqc ((symmetricAlgebraGen T F).val.app (op U) m)).trans
    (congrArg (fun n : F ⟶ pushforwardUnit g ↦
      φ (ofPushforwardUnit g (n.val.app (op U) m))) (gradedHom_degree_one g F κ))

/-- The value of the dehomogenization on a function `r` on `U`, in terms of `gradedHom`. -/
theorem dehomogenize_strHom (r : Γ(T, U)) :
    dehomogenize g F κ U φ hqc ((schemeSheafGradedAlgebra F hqc).strHom U r) =
      φ (ofPushforwardUnit g
        (((gradedHom g F κ).app 0).val.app (op U) (r • (schemeSheafGradedAlgebra F hqc).one U))) :=
  dehomogenize_of g F κ U φ hqc (r • (schemeSheafGradedAlgebra F hqc).one U)

/-- In degree zero, `gradedHom g F κ` maps `r • 1` to the pullback of `r` along `g`. -/
theorem gradedHom_app_zero_smul_one (r : Γ(T, U)) :
    ofPushforwardUnit g
        (((gradedHom g F κ).app 0).val.app (op U)
          (r • (schemeSheafGradedAlgebra F hqc).one U)) = (g.app U).hom r := by
  have hΦ := (ConcreteCategory.hom (((gradedHom g F κ).app 0).val.app (op U))).map_smul
  refine (congrArg (ofPushforwardUnit g)
    (hΦ r ((schemeSheafGradedAlgebra F hqc).one U))).trans ?_
  exact ofPushforwardUnit_smul_of_eq_one g U r _
    (congrArg (ofPushforwardUnit g) ((gradedHom g F κ).map_one (op U)))

/-- The dehomogenization maps a function `r` on `U` to `φ` of its pullback along `g`. -/
theorem dehomogenize_strHom_app (r : Γ(T, U)) :
    dehomogenize g F κ U φ hqc ((schemeSheafGradedAlgebra F hqc).strHom U r) =
      φ ((g.app U).hom r) :=
  (dehomogenize_strHom g F κ U φ hqc r).trans
    (congrArg φ (gradedHom_app_zero_smul_one g F κ U hqc r))

end DCAG.SymmetricDehomogenize

end
