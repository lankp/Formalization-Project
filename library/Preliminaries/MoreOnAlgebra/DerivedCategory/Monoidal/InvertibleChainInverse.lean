/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/InvertibleChainInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Invertible
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison

/-!
# Complexes of projectives that are invertible up to homotopy

Let `P` and `P'` be bounded above complexes of projective modules over a commutative ring `R`, such
that `Tot(P ⊗ P')` is homotopy equivalent to `R` in degree `0`.  Then `P` is an invertible object of
`D(R)`.

## Main results

* `DerivedCategory.Invertible.isInvertible_Q_of_homotopyEquiv`: the statement above.

## References

* [Stacks Project, Tag 0FNT](https://stacks.math.columbia.edu/tag/0FNT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace DerivedCategory.Invertible

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

/-- A bounded above complex of projectives is invertible in `D(R)` if its tensor product with
another such complex is homotopy equivalent to `R` in degree `0`. -/
theorem isInvertible_Q_of_homotopyEquiv (P P' : CochainComplex (ModuleCat.{u} R) ℤ)
    (a a' : ℤ) [P.IsStrictlyLE a] [P'.IsStrictlyLE a']
    (hP : ∀ i, Projective (P.X i)) (hP' : ∀ i, Projective (P'.X i))
    (h : HomotopyEquiv (P ⊗ P') (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ))) :
    letI := (derivedCategory_symmetricMonoidalCategory R).choose
    MonoidalCategory.IsInvertible (DerivedCategory.Q.obj P) := by
  let derivedMonoidal := (derivedCategory_symmetricMonoidalCategory R).choose
  let := derivedMonoidal
  let := (derivedCategory_symmetricMonoidalCategory R).choose_spec.choose
  have hPflat : P.KFlat := DCAG.TorAmplitude.kFlat_of_isStrictlyLE_projective P a hP
  have hP'flat : P'.KFlat := DCAG.TorAmplitude.kFlat_of_isStrictlyLE_projective P' a' hP'
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R
  let t := (derivedCategory_symmetricMonoidalCategory R).choose_spec.choose_spec.choose
  let eh : DerivedCategory.Q.obj (P ⊗ P') ≅
      DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)) :=
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app _).symm ≪≫
      DerivedCategory.Qh.mapIso (HomotopyCategory.isoOfHomotopyEquiv h) ≪≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app _
  let e : DerivedCategory.Q.obj P ⊗ DerivedCategory.Q.obj P' ≅
      𝟙_ (DerivedCategory (ModuleCat.{u} R)) :=
    ((t.app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj P')) ≪≫
      T.comparison P P' hPflat hP'flat ≪≫ eh ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app
        (ModuleCat.of R R)).symm ≪≫
      (CochainComplex.DerivedTensor.monoidalUnitIsoSingleFunctorObj R).symm
  exact ⟨⟨DerivedCategory.Q.obj P', e, (β_ (DerivedCategory.Q.obj P') _) ≪≫ e⟩⟩

end DerivedCategory.Invertible
