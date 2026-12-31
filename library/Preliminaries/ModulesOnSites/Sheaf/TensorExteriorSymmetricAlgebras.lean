/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExteriorSymmetricAlgebras.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

/-!
# The tensor, exterior and symmetric algebras of a sheaf of modules

Let `F` be a sheaf of modules over a sheaf of commutative rings `O` on a site.

## Main definitions

* `SheafOfModules.tensorPower`: the `n`-th tensor power of `F`.
* `SheafOfModules.TensorExteriorSymmetricAlgebras`: the sheaves of graded algebras `T(F)`, `⋀(F)`
  and `Sym(F)` with their universal properties.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorPower`,
  `SheafOfModules.TensorExteriorSymmetricAlgebras.symmetricPower`: the exterior and symmetric powers
  of `F`.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.tensorAlgebraIso`,
  `SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorAlgebraIso`,
  `SheafOfModules.TensorExteriorSymmetricAlgebras.symmetricAlgebraIso`: two choices of these
  algebras are isomorphic.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

open scoped TensorProduct

universe v u w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The `n`-fold tensor power of a sheaf of modules. -/
noncomputable def tensorPower (F : SheafOfModules.{w} (toRingCat J Osharp)) :
    ℕ → SheafOfModules.{w} (toRingCat J Osharp)
  | 0 => SheafOfModules.unit (toRingCat J Osharp)
  | 1 => F
  | n + 2 => ((DCAG.SheafOfModules.Tensor.sheafTensor Osharp).obj F).obj (tensorPower F (n + 1))

variable (F : SheafOfModules.{w} (toRingCat J Osharp))

/-- Countable coproducts of sheaves of modules, stated directly: instance search for `HasColimit
(Discrete.functor _)` in `SheafOfModules` times out under Lean v4.35.0. -/
local instance : HasColimitsOfShape (Discrete ℕ) (SheafOfModules.{w} (toRingCat J Osharp)) :=
  haveI := PresheafOfModules.hasColimitsOfShape (toRingCat J Osharp).obj (Discrete ℕ)
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf
    (toRingCat J Osharp) (Discrete ℕ)

/-- The tensor algebra of a sheaf of modules together with its exterior and symmetric
quotients. -/
structure TensorExteriorSymmetricAlgebras where
  /-- The tensor algebra. -/
  tensor : GradedAlgebra.{w, w} (toRingCat J Osharp)
  /-- Its canonical degree-one generator. -/
  tensorGenerator : F ⟶ tensor.piece 1
  /-- The tensor algebra universal property. -/
  tensor_isTensorAlgebra : GradedAlgebra.IsTensorAlgebra tensor tensorGenerator
  /-- Identification of its degree `n` piece with the `n`-fold tensor power. -/
  tensorPieceIso (n : ℕ) : tensor.piece (n : ℤ) ≅ tensorPower J F n
  /-- Under the degree-one identification, the generator is the identity. -/
  tensorPieceIso_one : tensorGenerator ≫ (tensorPieceIso 1).hom = 𝟙 F
  /-- The degree-zero identification takes the algebra unit to the structure-sheaf unit. -/
  tensorPieceIso_zero (U : Cᵒᵖ) :
    (tensorPieceIso 0).hom.val.app U (tensor.one.eval U) =
      (1 : (toRingCat J Osharp).obj.obj U)
  /-- Multiplication by a degree-one generator is tensor concatenation under the canonical
  homogeneous identifications. -/
  tensorPieceIso_mul_left (n : ℕ) (U : Cᵒᵖ) (s : F.val.obj U)
      (x : (tensorPower J F (n + 1)).val.obj U) :
    (tensorPieceIso (n + 2)).hom.val.app U
        (Eq.mp (congrArg (fun k : ℤ => ((tensor.piece k).val.obj U : Type w))
            (show 1 + ((n + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) by lia))
          ((tensor.mul 1 ((n + 1 : ℕ) : ℤ)).app U (tensorGenerator.val.app U s)
            ((tensorPieceIso (n + 1)).inv.val.app U x))) =
      ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Osharp).unit.app
      (PresheafOfModules.tensorObj F.val (tensorPower J F (n + 1)).val)).app U
        (s ⊗ₜ[Osharp.obj.obj U] x)
  /-- The underlying graded direct sum is canonically the direct sum of tensor powers. -/
  tensorDirectSumIso :
    (∐ fun n : ℕ => tensorPower J F n) ≅ (∐ fun n : ℕ => tensor.piece (n : ℤ))
  /-- The direct-sum comparison is induced by the homogeneous identifications. -/
  tensorDirectSumIso_ι (n : ℕ) :
    Sigma.ι (fun m : ℕ => tensorPower J F m) n ≫ tensorDirectSumIso.hom =
      (tensorPieceIso n).inv ≫ Sigma.ι (fun m : ℕ => tensor.piece (m : ℤ)) n
  /-- The tensor algebra has no negative-degree sections. -/
  tensorPiece_eq_zero_of_neg (n : ℤ) (hn : n < 0) (U : Cᵒᵖ)
      (x : (tensor.piece n).val.obj U) : x = 0
  /-- The exterior algebra. -/
  exterior : GradedAlgebra.{w, w} (toRingCat J Osharp)
  /-- Its degree-one generator. -/
  exteriorGenerator : F ⟶ exterior.piece 1
  /-- Its universal quotient property. -/
  exterior_isExteriorAlgebra : GradedAlgebra.IsExteriorAlgebra exterior exteriorGenerator
  /-- The exterior quotient has the same degree-zero piece as the tensor algebra. -/
  exteriorPieceIso_zero : exterior.piece 0 ≅ tensorPower J F 0
  /-- The degree-zero identification takes the exterior unit to the structure-sheaf unit. -/
  exteriorPieceIso_zero_one (U : Cᵒᵖ) :
    exteriorPieceIso_zero.hom.val.app U (exterior.one.eval U) =
      (1 : (toRingCat J Osharp).obj.obj U)
  /-- The exterior algebra has no negative-degree sections. -/
  exteriorPiece_eq_zero_of_neg (n : ℤ) (hn : n < 0) (U : Cᵒᵖ)
      (x : (exterior.piece n).val.obj U) : x = 0
  /-- The symmetric algebra. -/
  symmetric : GradedAlgebra.{w, w} (toRingCat J Osharp)
  /-- Its degree-one generator. -/
  symmetricGenerator : F ⟶ symmetric.piece 1
  /-- Its universal quotient property. -/
  symmetric_isSymmetricAlgebra : GradedAlgebra.IsSymmetricAlgebra symmetric symmetricGenerator
  /-- The symmetric algebra has no negative-degree sections. -/
  symmetricPiece_eq_zero_of_neg (n : ℤ) (hn : n < 0) (U : Cᵒᵖ)
      (x : (symmetric.piece n).val.obj U) : x = 0
  /-- The canonical quotient from the tensor algebra to the exterior algebra. -/
  tensorToExterior : GradedAlgebra.UnitalHom tensor exterior
  /-- The exterior quotient map sends the tensor generator to the exterior generator. -/
  tensorToExterior_extends : tensorGenerator ≫ tensorToExterior.app 1 = exteriorGenerator
  /-- The canonical quotient from the tensor algebra to the symmetric algebra. -/
  tensorToSymmetric : GradedAlgebra.UnitalHom tensor symmetric
  /-- The symmetric quotient map sends the tensor generator to the symmetric generator. -/
  tensorToSymmetric_extends : tensorGenerator ≫ tensorToSymmetric.app 1 = symmetricGenerator

namespace TensorExteriorSymmetricAlgebras

variable {J F}

/-! ### The three algebras and their underlying sheaves -/

section Sheaves

variable (A : TensorExteriorSymmetricAlgebras J F)

/-- The degree-`n` exterior power `⋀ⁿ F`. -/
noncomputable abbrev exteriorPower (n : ℕ) : SheafOfModules.{w} (toRingCat J Osharp) :=
  A.exterior.piece (n : ℤ)

/-- The degree-`n` symmetric power `Symⁿ F`. -/
@[sga "3 VIIA 4.3.3" "S^p(A)"]
noncomputable abbrev symmetricPower (n : ℕ) : SheafOfModules.{w} (toRingCat J Osharp) :=
  A.symmetric.piece (n : ℤ)

end Sheaves

/-! ### Elementary consequences of the three universal properties -/

section Generators

variable (A : TensorExteriorSymmetricAlgebras J F)

/-- The isomorphism between the part of degree one of the tensor algebra and the first tensor power
is the identity. -/
theorem tensorPieceIso_one' :
    A.tensorGenerator ≫ (A.tensorPieceIso 1).hom = 𝟙 (tensorPower J F 1) :=
  A.tensorPieceIso_one

/-- The degree-one generator of the tensor algebra is the inverse of the degree-one
identification: the degree-one piece of `T(F)` *is* `F`. -/
theorem tensorGenerator_eq : A.tensorGenerator = (A.tensorPieceIso 1).inv :=
  ((Iso.eq_comp_inv _).2 A.tensorPieceIso_one').trans (Category.id_comp _)

end Generators

/-! ### Degree zero -/

section DegreeZero

variable (A : TensorExteriorSymmetricAlgebras J F)

/-- The part of degree zero of the tensor algebra is the structure sheaf. -/
noncomputable def tensorPieceZeroIsoUnit :
    A.tensor.piece 0 ≅ SheafOfModules.unit (toRingCat J Osharp) :=
  A.tensorPieceIso 0

/-- The part of degree zero of the exterior algebra is the structure sheaf. -/
noncomputable def exteriorPieceZeroIsoUnit :
    A.exterior.piece 0 ≅ SheafOfModules.unit (toRingCat J Osharp) :=
  A.exteriorPieceIso_zero

/-- The degree-zero identification of the tensor algebra takes the unit to `1`. -/
theorem tensorPieceZeroIsoUnit_one (U : Cᵒᵖ) :
    A.tensorPieceZeroIsoUnit.hom.val.app U (A.tensor.one.eval U) =
      (1 : (toRingCat J Osharp).obj.obj U) :=
  A.tensorPieceIso_zero U

/-- The degree-zero identification of the exterior algebra takes the unit to `1`. -/
theorem exteriorPieceZeroIsoUnit_one (U : Cᵒᵖ) :
    A.exteriorPieceZeroIsoUnit.hom.val.app U (A.exterior.one.eval U) =
      (1 : (toRingCat J Osharp).obj.obj U) :=
  A.exteriorPieceIso_zero_one U

/-- A degree-zero section of the tensor algebra is its corresponding scalar times the unit. -/
theorem tensorPieceZeroIsoUnit_smul_one (U : Cᵒᵖ) (x : (A.tensor.piece 0).val.obj U)
    (r : (toRingCat J Osharp).obj.obj U)
    (hr : A.tensorPieceZeroIsoUnit.hom.val.app U x = r) :
    r • A.tensor.one.eval U = x :=
  GradedAlgebra.eq_smul_one_of_isoUnit A.tensor A.tensorPieceZeroIsoUnit
    A.tensorPieceZeroIsoUnit_one U x r hr

/-- A degree-zero exterior section is its corresponding scalar times the unit. -/
theorem exteriorPieceZeroIsoUnit_smul_one (U : Cᵒᵖ) (x : (A.exterior.piece 0).val.obj U)
    (r : (toRingCat J Osharp).obj.obj U)
    (hr : A.exteriorPieceZeroIsoUnit.hom.val.app U x = r) :
    r • A.exterior.one.eval U = x :=
  GradedAlgebra.eq_smul_one_of_isoUnit A.exterior A.exteriorPieceZeroIsoUnit
    A.exteriorPieceZeroIsoUnit_one U x r hr

/-- Degree zero of the exterior algebra is generated by the unit. -/
theorem exists_exterior_eq_smul_one (U : Cᵒᵖ) (x : (A.exterior.piece 0).val.obj U) :
    ∃ r : (toRingCat J Osharp).obj.obj U, r • A.exterior.one.eval U = x :=
  GradedAlgebra.exists_smul_one_of_isoUnit A.exterior A.exteriorPieceZeroIsoUnit
    A.exteriorPieceZeroIsoUnit_one U x

end DegreeZero

/-! ### Independence of the choices -/

section Uniqueness

variable (A B : TensorExteriorSymmetricAlgebras J F)

/-- The canonical comparison between the tensor algebras of two such bundles. -/
noncomputable def tensorAlgebraIso (n : ℤ) : A.tensor.piece n ≅ B.tensor.piece n :=
  A.tensor_isTensorAlgebra.pieceIso B.tensor_isTensorAlgebra n

/-- The canonical comparison between the exterior algebras of two such bundles: the exterior
powers of `F` are well defined up to canonical isomorphism. -/
noncomputable def exteriorAlgebraIso (n : ℤ) : A.exterior.piece n ≅ B.exterior.piece n :=
  A.exterior_isExteriorAlgebra.isUniversal.pieceIso
    B.exterior_isExteriorAlgebra.isUniversal n

/-- The canonical comparison between the symmetric algebras of two such bundles: the symmetric
powers of `F` are well defined up to canonical isomorphism. -/
noncomputable def symmetricAlgebraIso (n : ℤ) : A.symmetric.piece n ≅ B.symmetric.piece n :=
  A.symmetric_isSymmetricAlgebra.pieceIso B.symmetric_isSymmetricAlgebra n

end Uniqueness

end TensorExteriorSymmetricAlgebras

end SheafOfModules
