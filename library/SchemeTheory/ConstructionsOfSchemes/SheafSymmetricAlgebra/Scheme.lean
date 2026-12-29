/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Bridge
public import Preliminaries.SheavesOfModules.SheafSymmetricAlgebra.Site
public import Preliminaries.DifferentialGradedSheaves.SheafSymmetricAlgebra.Transport
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The symmetric algebra of a module on an arbitrary scheme

Let `X` be a scheme and `E` an `𝒪_X`-module. The degreewise sheafification of the sectionwise
symmetric algebra of `E` is `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X E`. This file
proves that it is commutative and concentrated in nonnegative degrees, and exhibits the
projective bundle `P(E) = Proj_X(Sym(E))` as the relative homogeneous spectrum of that algebra
given quasi-coherence of its homogeneous pieces.

Quasi-coherence of all the pieces is equivalent to quasi-coherence of `E`: the degree-one piece
is isomorphic to `E`, and conversely `DCAG.SymGraded.isQuasicoherentPieces_of_isQuasicoherent`
proves it for every quasi-coherent `E`.

## Main definitions

* `DCAG.SymGraded.IsQuasicoherentPieces`: quasi-coherence of all the homogeneous pieces.
* `DCAG.SymGraded.schemeSheafGradedAlgebra`: that algebra as a quasi-coherent graded
  `𝒪_X`-algebra, given quasi-coherence of the pieces.
* `DCAG.SymGraded.schemeProjectiveBundle`: `P(E) = Proj_X(Sym(E))` on an arbitrary scheme,
  with its projection and its affine Proj charts, given the same.

## Main results

* `DCAG.SymGraded.isCommutative_symmetricAlgebra`: the multiplication is commutative in every
  pair of degrees.
* `DCAG.SymGraded.vanishesInNegativeDegrees_symmetricAlgebra`: every local section of a
  negative-degree piece vanishes.
* `DCAG.SymGraded.isQuasicoherentPieces_of_restrict_affineOpens`: the quasi-coherence
  hypothesis is affine-local.
* `DCAG.SymGraded.symmetricAlgebra_one_eval` and `DCAG.SymGraded.symmetricAlgebra_mul_unit`:
  the unit and the multiplication on unit-images of sectionwise sections are the unit-images of
  the sectionwise unit and product.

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

/-! ### The sheafified sectionwise symmetric algebra

`Sym(E)` is `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X E`; the identities below read its
unit, multiplication and pieces off the sectionwise algebra it sheafifies. -/

/-- **The multiplication of `Sym(E)` on the unit-images of two sectionwise homogeneous local
sections is the unit-image of their sectionwise product.** -/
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

/-- **The multiplication of `Sym(E)` is commutative**, in every pair of degrees. -/
theorem isCommutative_symmetricAlgebra :
    IsCommutative (Scheme.Modules.symmetricAlgebra X E) := fun i j U a b =>
  (sitePresheafAlgebra E.val).heq_sheafify_mul_comm (𝟙 X.ringCatSheaf.obj)
    (fun i j Y x y => siteMul_comm E.val i j Y x y) i j U.unop a b

/-- **`Sym(E)` is concentrated in nonnegative degrees**: every local section of a negative-degree
piece vanishes. -/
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
  simp only [map_zero]
  rfl

/-! ### The degree-one generator

The generator `E ⟶ Sym(E)₁` is `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGen X E`. -/

/-! ### The projective bundle, given quasi-coherence -/

/-- **Quasi-coherence of every homogeneous piece of `Sym(E)`.** -/
def IsQuasicoherentPieces : Prop :=
  ∀ n : ℤ, (((Scheme.Modules.symmetricAlgebra X E).piece n : X.Modules)).IsQuasicoherent

/-- **The hypothesis is affine-local.** It suffices that the restriction of every homogeneous
piece to every affine open is quasi-coherent. -/
theorem isQuasicoherentPieces_of_restrict_affineOpens
    (h : ∀ (n : ℤ) (V : X.affineOpens),
      ((Scheme.Modules.restrictFunctor (V : X.Opens).ι).obj
        ((Scheme.Modules.symmetricAlgebra X E).piece n : X.Modules)).IsQuasicoherent) :
    IsQuasicoherentPieces E := fun n =>
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_of_restrict_affineOpens _ (h n)

variable (hqc : IsQuasicoherentPieces E)

/-- **`Sym(E)` as sheaf-level graded algebra data on an arbitrary scheme**: a commutative,
nonnegatively graded, quasi-coherent graded `𝒪_X`-algebra. -/
def schemeSheafGradedAlgebra : SheafGradedAlgebra X :=
  toSheafGradedAlgebra (Scheme.Modules.symmetricAlgebra X E) (isCommutative_symmetricAlgebra E)
    (vanishesInNegativeDegrees_symmetricAlgebra E) hqc

/-- **The projective bundle `P(E) = Proj_X(Sym(E))`** of a module on an arbitrary scheme,
together with its projection to `X` and its affine Proj charts: the relative Proj
`DCAG.AlgebraicGeometry.RelativeProj.relativeProj` of the sheafified sectionwise symmetric
algebra of `E`. -/
@[ega "II 8.3.1" "special case"]
def schemeProjectiveBundle :
    DCAG.AlgebraicGeometry.RelativeProj.RelativeProjData
      (schemeSheafGradedAlgebra E hqc) :=
  DCAG.AlgebraicGeometry.RelativeProj.relativeProj (schemeSheafGradedAlgebra E hqc)

end DCAG.SymGraded

end
