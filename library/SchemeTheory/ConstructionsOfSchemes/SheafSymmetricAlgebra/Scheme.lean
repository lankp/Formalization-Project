/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.SheavesOfModules.SheafSymmetricAlgebra.Site
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The symmetric algebra and the projective bundle of a module on a scheme

Let `E` be a module on a scheme `X`. The sheaf of graded algebras `Sym(E)` is commutative and
vanishes in negative degrees. If its homogeneous parts are quasi-coherent, the projective bundle is
`P(E) = Proj_X(Sym(E))` [Stacks, Tag 01OB].

## Main definitions

* `IsQuasicoherentPieces`: every homogeneous part of `Sym(E)` is quasi-coherent.
* `schemeSheafGradedAlgebra`: the algebra `Sym(E)` as a quasi-coherent graded `𝒪_X`-algebra.
* `schemeProjectiveBundle`: the projective bundle `P(E) = Proj_X(Sym(E))` of a module on a scheme.

## Main results

* `isCommutative_symmetricAlgebra`: the multiplication of `Sym(E)` is commutative.
* `vanishesInNegativeDegrees_symmetricAlgebra`: the algebra `Sym(E)` vanishes in negative degrees.
* `isQuasicoherentPieces_of_restrict_affineOpens`: the homogeneous parts of `Sym(E)` are
  quasi-coherent if their restrictions to every affine open are.
* `symmetricAlgebra_mul_unit`: the product in `Sym(E)` of the images of two homogeneous elements of
  the presheaf of symmetric algebras is the image of their product.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra

namespace DCAG.SymGraded

universe u

variable {X : Scheme.{u}} (E : X.Modules)

/-! ### The symmetric algebra -/

/-- The product in `Sym(E)` of the images of two homogeneous elements of the presheaf of symmetric
algebras is the image of their product. -/
theorem symmetricAlgebra_mul_unit (i j : ℤ) (U : (Opens X.carrier)ᵒᵖ)
    (x : (siteGradedPiece E.val i).obj U) (y : (siteGradedPiece E.val j).obj U) :
    ((Scheme.Modules.symmetricAlgebra X E).mul i j).app U
        (PresheafOfModules.Hom.app
          (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val i)) U x)
        (PresheafOfModules.Hom.app
          (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val j)) U y) =
      PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val (i + j))) U
        ((siteMul E.val i j).app U x y) :=
  (sitePresheafAlgebra E.val).sheafify_mul_unit (𝟙 X.ringCatSheaf.obj) i j U x y

/-- The multiplication of `Sym(E)` is commutative. -/
theorem isCommutative_symmetricAlgebra :
    IsCommutative (Scheme.Modules.symmetricAlgebra X E) := fun i j U a b ↦
  (sitePresheafAlgebra E.val).heq_sheafify_mul_comm (𝟙 X.ringCatSheaf.obj)
    (fun i j Y x y ↦ siteMul_comm E.val i j Y x y) i j U.unop a b

/-- The algebra `Sym(E)` vanishes in negative degrees. -/
theorem vanishesInNegativeDegrees_symmetricAlgebra :
    VanishesInNegativeDegrees (Scheme.Modules.symmetricAlgebra X E) := by
  intro n hn U x
  refine DCAG.eq_of_isSeparated ((Scheme.Modules.symmetricAlgebra X E).piece n)
    (DCAG.liftSieve_mem (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n) x) ?_
  rintro Y f ⟨t, ht⟩
  have ht' : PresheafOfModules.Hom.app (PresheafOfModules.sheafifyUnit
      (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)) (op Y) t =
    ((Scheme.Modules.symmetricAlgebra X E).piece n).val.map f.op x := ht
  rw [← ht', siteGradedPiece_eq_zero_of_neg E.val hn (op Y) t]
  exact (map_zero _).trans (map_zero _).symm

/-! ### The projective bundle -/

/-- Every homogeneous part of `Sym(E)` is quasi-coherent. -/
def IsQuasicoherentPieces : Prop :=
  ∀ n : ℤ, (((Scheme.Modules.symmetricAlgebra X E).piece n : X.Modules)).IsQuasicoherent

/-- The homogeneous parts of `Sym(E)` are quasi-coherent if their restrictions to every affine open
are. -/
theorem isQuasicoherentPieces_of_restrict_affineOpens
    (h : ∀ (n : ℤ) (V : X.affineOpens),
      ((Scheme.Modules.restrictFunctor (V : X.Opens).ι).obj
        ((Scheme.Modules.symmetricAlgebra X E).piece n : X.Modules)).IsQuasicoherent) :
    IsQuasicoherentPieces E := fun n ↦
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_of_restrict_affineOpens _ (h n)

variable (hqc : IsQuasicoherentPieces E)

/-- The algebra `Sym(E)` as a quasi-coherent graded `𝒪_X`-algebra. -/
def schemeSheafGradedAlgebra : SheafGradedAlgebra X :=
  toSheafGradedAlgebra (Scheme.Modules.symmetricAlgebra X E) (isCommutative_symmetricAlgebra E)
    (vanishesInNegativeDegrees_symmetricAlgebra E) hqc

/-- The projective bundle `P(E) = Proj_X(Sym(E))` of a module on a scheme. -/
@[ega "II 8.3.1" "special case"]
def schemeProjectiveBundle :
    DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData
      (schemeSheafGradedAlgebra E hqc) :=
  DCAG.AlgebraicGeometry.RelativeProj.relativeProj (schemeSheafGradedAlgebra E hqc)

end DCAG.SymGraded

end
