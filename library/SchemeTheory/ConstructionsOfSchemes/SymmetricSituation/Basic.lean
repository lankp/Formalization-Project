/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricSituation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.CommutativeAlgebra.TensorAlgebra.ToTensorPowerRange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.RelativeProjSectionRings

/-!
# The symmetric algebra of a sheaf of modules as a relative `Proj` situation

A `DCAG.RelativeProj.Situation` is a scheme with a commutative graded algebra whose pieces
are quasi-coherent, and zero in negative degrees.  The symmetric algebra of a module is one if its
pieces of nonnegative degree are quasi-coherent.

## Main definitions

* `DCAG.RelativeProj.symmetricSituation`: the relative `Proj` situation of the symmetric algebra of
  `F`.

## Main results

* `DCAG.GradedAlgebra.mul_comm_sheafify`: the sheafification of a commutative graded algebra is
  commutative.
* `SheafOfModules.mul_comm_sheafifiedSymmetricAlgebra`: the symmetric algebra of a sheaf of modules
  is commutative.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite PresheafOfModules

universe v u t a w

namespace DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]
  {P : ℤ → PresheafOfModules.{a} R₀} (A : GradedAlgebra P)

/-- If the products of homogeneous local sections of a graded algebra of presheaves of modules
commute, so do those of its sheafification. -/
theorem mul_comm_sheafify
    (hc : ∀ (i j : ℤ) (X : Cᵒᵖ) (x : (P i).obj X) (y : (P j).obj X),
      HEq ((A.mul i j).app X x y) ((A.mul j i).app X y x))
    (i j : ℤ) (X : Cᵒᵖ) (x : ((A.sheafify α).piece i).val.obj X)
    (y : ((A.sheafify α).piece j).val.obj X) :
    HEq (((A.sheafify α).mul i j).app X x y) (((A.sheafify α).mul j i).app X y x) := by
  refine DCAG.heq_of_isSeparated
    (congrArg (fun n : ℤ ↦ (A.sheafify α).piece n) (add_comm i j))
    (J.intersection_covering (liftSieve_mem α (P i) x) (liftSieve_mem α (P j) y)) ?_
  rintro Y f ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
  rw [A.sheafify_mul_restrict α i j (X := X) f.op x y x₀ y₀ hx₀ hy₀,
    A.sheafify_mul_restrict α j i (X := X) f.op y x y₀ x₀ hy₀ hx₀]
  exact DCAG.heq_apply _ _
    (fun n s ↦ PresheafOfModules.Hom.app (sheafifyUnit α (P n)) (op Y) s) (add_comm i j)
    (hc i j (op Y) x₀ y₀)

end DCAG.GradedAlgebra

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : SheafOfModules.{w} (toRingCat J Osharp))

/-- The products of homogeneous local sections of the symmetric algebra of a sheaf of modules
commute. -/
theorem mul_comm_sheafifiedSymmetricAlgebra (i j : ℤ) (U : Cᵒᵖ)
    (a : ((sheafifiedSymmetricAlgebra J F).piece i).val.obj U)
    (b : ((sheafifiedSymmetricAlgebra J F).piece j).val.obj U) :
    HEq (((sheafifiedSymmetricAlgebra J F).mul i j).app U a b)
      (((sheafifiedSymmetricAlgebra J F).mul j i).app U b a) :=
  (PresheafOfModules.symPowIntGradedAlgebra F.val).mul_comm_sheafify
    (𝟙 (toRingCat J Osharp).obj)
    (PresheafOfModules.symPowIntMul_comm F.val) i j U a b

/-- The pieces of negative degree of the symmetric algebra are zero. -/
theorem isZero_sheafifiedSymmetricAlgebra_piece_of_neg (n : ℤ) (hn : n < 0) :
    IsZero ((sheafifiedSymmetricAlgebra J F).piece n) :=
  (IsZero.iff_id_eq_zero _).2 (by
    ext U x
    exact symmetricPiece_eq_zero_of_neg_sheafifiedSymmetricAlgebra J F n hn U x)

section Quasicoherent

variable [HasBinaryProducts C] [HasSheafify J AddCommGrpCat.{w}]
  [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{w}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- If the pieces of nonnegative degree of the symmetric algebra are quasi-coherent, all are. -/
theorem isQuasicoherent_sheafifiedSymmetricAlgebra_piece
    (hqc : ∀ n : ℕ, ((sheafifiedSymmetricAlgebra J F).piece (n : ℤ)).IsQuasicoherent)
    (n : ℤ) : ((sheafifiedSymmetricAlgebra J F).piece n).IsQuasicoherent := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact hqc k
  · exact DCAG.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero
      (isZero_sheafifiedSymmetricAlgebra_piece_of_neg J F n hn)

end Quasicoherent

end SheafOfModules

namespace DCAG.RelativeProj

open _root_.AlgebraicGeometry TopologicalSpace

/-- The symmetric algebra of a module `F` on a scheme as a relative `Proj` situation, if its pieces
of nonnegative degree are quasi-coherent.  Its relative `Proj` is the projective bundle of `F`. -/
noncomputable def symmetricSituation (X : Scheme.{u}) (F : X.Modules)
    (hqc : ∀ n : ℕ, ((SheafOfModules.sheafifiedSymmetricAlgebra
      (Opens.grothendieckTopology ↥X) F).piece (n : ℤ)).IsQuasicoherent) :
    Situation.{u} where
  base := X
  algebra := SheafOfModules.sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥X) F
  mul_comm := SheafOfModules.mul_comm_sheafifiedSymmetricAlgebra _ F
  negative_isZero n hn :=
    SheafOfModules.isZero_sheafifiedSymmetricAlgebra_piece_of_neg _ F n hn
  isQuasicoherent :=
    SheafOfModules.isQuasicoherent_sheafifiedSymmetricAlgebra_piece _ F hqc

/-- The base of `symmetricSituation X F hqc` is `X`. -/
@[simp]
theorem symmetricSituation_base (X : Scheme.{u}) (F : X.Modules)
    (hqc : ∀ n : ℕ, ((SheafOfModules.sheafifiedSymmetricAlgebra
      (Opens.grothendieckTopology ↥X) F).piece (n : ℤ)).IsQuasicoherent) :
    (symmetricSituation X F hqc).base = X := rfl

/-- The graded algebra of `symmetricSituation X F hqc` is the symmetric algebra of `F`. -/
@[simp]
theorem symmetricSituation_algebra (X : Scheme.{u}) (F : X.Modules)
    (hqc : ∀ n : ℕ, ((SheafOfModules.sheafifiedSymmetricAlgebra
      (Opens.grothendieckTopology ↥X) F).piece (n : ℤ)).IsQuasicoherent) :
    (symmetricSituation X F hqc).algebra =
      SheafOfModules.sheafifiedSymmetricAlgebra (Opens.grothendieckTopology ↥X) F := rfl

end DCAG.RelativeProj
