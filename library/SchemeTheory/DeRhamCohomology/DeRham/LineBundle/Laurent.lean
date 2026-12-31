/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/Laurent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Preliminaries.ModulesOnSites.Sheaf.LaurentAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerQuasicoherent
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The Laurent algebra of a line bundle

The Laurent algebra of an invertible module `L` on a scheme is the graded algebra
`⨁_{n ∈ ℤ} L^{⊗ n}`.

## Main definitions

* `DCAG.LineBundle.Situation.tensorPower`: the `n`th integer tensor power `L^{⊗ n}` of the line
  bundle of a situation, for `n : ℤ`.
* `DCAG.LineBundle.Situation.laurentAlgebra`: the Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of the line
  bundle, as a sheaf of graded algebras over the structure sheaf.

## Main results

* `DCAG.LineBundle.Situation.isInvertible_tensorPower`: every integer tensor power of the line
  bundle of a situation is invertible.
* `DCAG.LineBundle.Situation.isQuasicoherent_tensorPower`: every integer tensor power of the line
  bundle of a situation is quasi-coherent, being invertible.
* `DCAG.LineBundle.Situation.laurentAlgebra_mul_comm`: homogeneous multiplication in the Laurent
  algebra of the line bundle commutes, in every pair of degrees.
* `DCAG.LineBundle.Situation.isQuasicoherent_coprod_tensorPower`: the direct sum `⨁_{n ∈ ℤ} L^{⊗ n}`
  of the integer tensor powers of the line bundle is quasi-coherent: an open trivializing `L`
  trivializes every tensor power of `L` at once, which is the uniformity of the covering family that
  Tag 01CL requires.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0FUH](https://stacks.math.columbia.edu/tag/0FUH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.LineBundle

variable (D : Situation.{u})

/-- The line bundle of a situation is invertible in the spelling the tensor powers of Tag 01CU are
indexed by. -/
instance Situation.isInvertible_stacks :
    DCAG.SheafOfModules.IsInvertible D.X.sheaf.obj D.X.ringCatSheaf.property D.L := D.invertible

/-- Tensoring by the line bundle of a situation is an autoequivalence of its sheaves of modules,
which is the datum the integer tensor powers are indexed by. -/
instance Situation.isEquivalence_tensorRightFunctor :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨D.X.sheaf.obj, Presheaf.isSheaf_of_isSheaf_comp _ D.X.sheaf.obj
        (forget₂ CommRingCat RingCat) D.X.ringCatSheaf.property⟩).flip.obj D.L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ _

/-- The `n`th integer tensor power `L^{⊗ n}` of the line bundle of a situation, for `n : ℤ`. -/
def Situation.tensorPower (n : ℤ) : D.X.Modules :=
  DCAG.SheafOfModules.TensorPower.tensorPower D.X.sheaf.obj D.X.ringCatSheaf.property D.L n

/-- Every integer tensor power of the line bundle of a situation is invertible. -/
instance Situation.isInvertible_tensorPower (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible D.X.sheaf.obj D.X.ringCatSheaf.property
      (D.tensorPower n) := DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower D.X.sheaf.obj
      D.X.ringCatSheaf.property D.L n

/-- Every integer tensor power of the line bundle of a situation is quasi-coherent, being
invertible. -/
instance Situation.isQuasicoherent_tensorPower (n : ℤ) : (D.tensorPower n).IsQuasicoherent :=
  DCAG.Divisors.isQuasicoherent_of_isInvertible (X := D.X) (D.tensorPower n)

/-- The Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of the line bundle, as a sheaf of graded algebras over
the structure sheaf. -/
def Situation.laurentAlgebra : SheafOfModules.GradedAlgebra.{u, u} D.X.ringCatSheaf :=
  DCAG.SheafOfModules.TensorPower.laurentAlgebra D.X.sheaf.obj D.X.ringCatSheaf.property D.L

/-- The piece of degree `n` of the Laurent algebra is the `n`-th tensor power. -/
@[simp]
theorem Situation.laurentAlgebra_piece (n : ℤ) :
    D.laurentAlgebra.piece n = D.tensorPower n :=
  rfl

/-- Homogeneous multiplication in the Laurent algebra of the line bundle commutes, in every pair of
degrees. -/
theorem Situation.laurentAlgebra_mul_comm (i j : ℤ) (U : (Opens D.X)ᵒᵖ)
    (x : (D.laurentAlgebra.piece i).val.obj U) (y : (D.laurentAlgebra.piece j).val.obj U) :
    HEq ((D.laurentAlgebra.mul i j).app U x y) ((D.laurentAlgebra.mul j i).app U y x) :=
  DCAG.SheafOfModules.TensorPower.laurentAlgebra_mul_comm D.X.sheaf.obj
    D.X.ringCatSheaf.property D.L i j U x y

/-- The line bundle of a situation is locally trivial: its stalks are local rings. -/
@[ega "IV 21.13.16" "partial"]
instance Situation.isLocallyTrivial : DCAG.SheafOfModules.Invertible.IsLocallyTrivial D.L := by
  have : DCAG.SheafOfModules.IsInvertible D.X.toRingedSpace.presheaf
      (structureSheafRing
        D.X.toRingedSpace).property D.L :=
    D.isInvertible_stacks
  exact DCAG.SheafOfModules.Invertible.isLocallyTrivial_of_isInvertible
    (X := D.X.toRingedSpace) D.L

/-- The direct sum `⨁_{n ∈ ℤ} L^{⊗ n}` of the integer tensor powers of the line bundle is
quasi-coherent: an open trivializing `L` trivializes every tensor power of `L` at once, which is the
uniformity of the covering family that Tag 01CL requires. -/
instance Situation.isQuasicoherent_coprod_tensorPower :
    (∐ fun n : ℤ ↦ D.tensorPower n).IsQuasicoherent := by
  have : DCAG.SheafOfModules.Invertible.IsLocallyTrivial
      (R := DCAG.SheafOfModules.TensorSheafification.structureSheaf D.X.sheaf.obj
        D.X.ringCatSheaf.property) D.L :=
    D.isLocallyTrivial
  exact DCAG.SheafOfModules.TensorPower.isQuasicoherent_coprod_tensorPower D.X.sheaf.obj
    D.X.ringCatSheaf.property D.L

end DCAG.LineBundle
