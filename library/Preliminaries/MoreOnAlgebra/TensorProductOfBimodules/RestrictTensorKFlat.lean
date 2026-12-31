/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.RestrictFlat
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor

/-!
# K-flatness and quasi-isomorphisms for a tensor product with restricted scalars

Let `a : A → C` and `j : R → C` be homomorphisms of commutative rings, `Y` a complex of `C`-modules
and `M` a K-flat complex of `R`-modules.  The complex `Y ⊗_R M` of `A`-modules preserves
quasi-isomorphisms in `Y`, and it is K-flat when `a` is flat and `Y` is K-flat.

## Main results

* `CochainComplex.ExtendScalars.quasiIso_restrictTensorMap`.
* `CochainComplex.ExtendScalars.kFlat_restrictTensor`.
-/

public section

open CategoryTheory MonoidalCategory ModuleCat

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

variable {A C R : Type u} [CommRing A] [CommRing C] [CommRing R] (a : A →+* C) (j : R →+* C)
  {M : CochainComplex (ModuleCat.{u} R) ℤ}

/-- For a K-flat complex `M` of `R`-modules, `Y ↦ Y ⊗_R M` preserves quasi-isomorphisms
(AxiomMath's `CochainComplex.KFlatBifunctor.quasiIso_of_kFlat` and `kFlat_baseChange`). -/
lemma quasiIso_restrictTensorMap (hM : M.KFlat) {Y Y' : CochainComplex (ModuleCat.{u} C) ℤ}
    (y : Y ⟶ Y') [hy : QuasiIso y] : QuasiIso (restrictTensorMap a j y M) := by
  have : QuasiIso (((KFlatBifunctor.totalBifunctor (curriedTensor (ModuleCat.{u} C))).map y).app
      ((mapCochainComplex j).obj M)) :=
    KFlatBifunctor.quasiIso_of_kFlat (curriedTensor (ModuleCat.{u} C))
      ((mapCochainComplex j).obj M) (kFlat_baseChange j M hM) y hy
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ (ModuleCat.restrictScalars a)

/-- For `a : A → C` flat and K-flat complexes `Y` of `C`-modules and `M` of `R`-modules, the complex
`Y ⊗_R M` of `A`-modules is K-flat (AxiomMath's `kFlat_restrictScalarsLarge_of_flat`,
`KFlat.tensor` and `kFlat_baseChange`). -/
lemma kFlat_restrictTensor (ha : a.Flat) {Y : CochainComplex (ModuleCat.{u} C) ℤ} (hY : Y.KFlat)
    (hM : M.KFlat) : (restrictTensor a j Y M).KFlat :=
  KFlat.kFlat_restrictScalarsLarge_of_flat a ha
    (KFlat.tensor C Y ((mapCochainComplex j).obj M) hY (kFlat_baseChange j M hM))

end CochainComplex.ExtendScalars
