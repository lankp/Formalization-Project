/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/KoszulTensorVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.CommutativeAlgebra.Localization.AwayToAtPrime
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel
public import Preliminaries.DerivedCategories.Resolution.NatIntBridge
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulPowerDefs
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.ProjResComplexFlat
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalar
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjResKFlat

/-!
# The Koszul complex of the empty sequence

The Koszul complex of the empty sequence in a commutative ring `A` is `A` in degree zero.

## Main definitions

* `KoszulTensorVanishing.koszulEmptyIsoSingle`: the isomorphism in the derived category.

## References

* [Stacks Project, Tag 0H83](https://stacks.math.columbia.edu/tag/0H83)
* [Stacks Project, Tag 0G1U](https://stacks.math.columbia.edu/tag/0G1U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

namespace KoszulTensorVanishing

universe u w

/-- The Koszul complex of the empty sequence is `A` in degree zero, in every derived category of
`A`. -/
def koszulEmptyIsoSingle {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (f : Fin 0 → A) :
    DerivedCategory.Q.obj ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) := by
  let S := (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.down ℕ) 0).obj
    (ModuleCat.of A A)
  let e (n : ℕ) : (Koszul.seqComplex f).X n ≅ S.X n := by
    by_cases hn : n = 0
    · subst n
      exact (exteriorPower.zeroEquiv A (Fin 0 → A)).toModuleIso ≪≫
        (HomologicalComplex.singleObjXSelf _ _ _).symm
    · exact (Koszul.seqComplex_isZero_of_lt f n (by lia)).iso
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
  let eK : Koszul.seqComplex f ≅ S :=
    HomologicalComplex.Hom.isoOfComponents e (by
      intro i j hij
      apply (Koszul.seqComplex_isZero_of_lt f i (by change j+1=i at hij; lia)).eq_of_src)
  exact DerivedCategory.Q.mapIso
    ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).mapIso eK ≪≫
      HomologicalComplex.extendSingleIso _ _ 0 0 rfl)

end KoszulTensorVanishing
