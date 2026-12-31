/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMapFlatChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapMate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapResolution
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.MapDerivedCategoryJunction
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.NilpotentIdeal
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ChangeOfRingsTranspose
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.RestrictScalarsLaxTensor
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.ExtendScalarsComp
public import Preliminaries.MoreOnAlgebra.MilnorPatching.Relative
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel

/-!
# The projection formula for complexes of modules

Let `R → S` be a ring map, `L` a complex of `S`-modules and `K` a complex of `R`-modules.  Then `L
⊗_R K ≅ L ⊗_S (S ⊗_R K)`.

## Main definitions

* `RingTheory.TorIndependence.projectionMap`: the map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CochainComplex.ExtendScalars
open scoped TensorProduct

universe u

namespace RingTheory.TorIndependence

/-! ### The projection formula -/

section ProjectionMap

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The map `L ⊗_R K ⟶ L ⊗_S (S ⊗_R K)` of complexes of `R`-modules. -/
def projectionMap (L : CochainComplex (ModuleCat.{u} S) ℤ)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (CochainComplex.restrictScalarsLarge.{u, u, u} φ).obj L ⊗ K ⟶
      (CochainComplex.restrictScalarsLarge.{u, u, u} φ).obj (L ⊗ (mapCochainComplex φ).obj K) :=
  (𝟙 _ ⊗ₘ (extendRestrictScalarsComplexAdj φ).unit.app K) ≫
    restrictScalarsLaxTensor φ L ((mapCochainComplex φ).obj K)

/-- The map `L ⊗_R K ⟶ L ⊗_S (S ⊗_R K)` is an isomorphism. -/
instance (L : CochainComplex (ModuleCat.{u} S) ℤ) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso (projectionMap φ L K) := by
  rw [projectionMap, ← baseChange_tensor_iso_inv_eq φ K L]
  exact Iso.isIso_inv _

end ProjectionMap

/-! ### Additivity -/

section FlatChain

variable {A A₁ : Type u} [CommRing A] [CommRing A₁] [Algebra A A₁]

omit [Algebra A A₁] in
/-- The tensor product with a complex on the right is additive. -/
instance tensorRight_additive_cochainComplex (E : CochainComplex (ModuleCat.{u} A) ℤ) :
    (tensorRight E).Additive :=
  inferInstanceAs ((CochainComplex.trightCochain E).Additive)

/-- Restriction of scalars of complexes is additive. -/
instance restrictScalarsLarge_additive_flatChain :
    (CochainComplex.restrictScalarsLarge.{u, u, u} (algebraMap A A₁)).Additive :=
  inferInstanceAs ((ModuleCat.restrictScalars.{u} (algebraMap A A₁)).mapHomologicalComplex
    (ComplexShape.up ℤ)).Additive

end FlatChain

end RingTheory.TorIndependence

end
