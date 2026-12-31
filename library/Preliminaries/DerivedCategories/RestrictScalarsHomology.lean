/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RestrictScalarsHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Restriction of scalars commutes with homology

## Main definitions

* `DCAG.Homology.RestrictScalars.mapHomologicalComplexHomologyIso`: an additive functor that
  preserves homology commutes with the homology of complexes.
* `DCAG.Homology.RestrictScalars.restrictScalarsHomologyIso`: the case of the restriction of scalars
  along a ring homomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DCAG.Homology.RestrictScalars

/-- An additive functor that preserves homology commutes with the homology of complexes. -/
def mapHomologicalComplexHomologyIso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Preadditive C₁] [Preadditive C₂] {ι : Type*} {c : ComplexShape ι} (F : C₁ ⥤ C₂)
    [F.Additive] [F.PreservesHomology] (K : HomologicalComplex C₁ c) (q : ι)
    [K.HasHomology q] [((F.mapHomologicalComplex c).obj K).HasHomology q] :
    ((F.mapHomologicalComplex c).obj K).homology q ≅ F.obj (K.homology q) :=
  ShortComplex.mapHomologyIso (K.sc q) F

/-- Restriction of scalars commutes with the homology of complexes of modules. -/
def restrictScalarsHomologyIso {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
    (K : CochainComplex (ModuleCat.{u} S) ℕ) (q : ℕ) :
    (((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K).homology q ≅
      (ModuleCat.restrictScalars.{u} φ).obj (K.homology q) :=
  mapHomologicalComplexHomologyIso (ModuleCat.restrictScalars.{u} φ) K q

end DCAG.Homology.RestrictScalars

end
