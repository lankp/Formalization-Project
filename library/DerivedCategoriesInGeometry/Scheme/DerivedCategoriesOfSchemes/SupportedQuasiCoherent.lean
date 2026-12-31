/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/SupportedQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian

/-!
# Complexes with support in a subset

Let `𝒪` be a sheaf of rings on a space `X` and `T ⊆ X`. An `𝒪`-module is supported on `T` if its
stalks outside `T` are zero, and an object of `D(𝒪)` if its cohomology is. The modules supported on
`T` form a weak Serre subcategory. So the objects of `D(𝒪)` supported on `T` form a triangulated
subcategory `D_T(𝒪)`, closed under direct summands; the same holds for `D_{QCoh,T}(𝒪_X)` on a
scheme.

## Main definitions

* `DCAG.Duality.supportedModules`
* `DCAG.Duality.derivedSupported`
* `DCAG.Duality.quasiCoherentSupported`
* `DCAG.Duality.QuasiCoherentSupportedDerivedCategory`

## Main results

* `DCAG.Duality.supportedModules_isWeakSerre`
* `DCAG.Duality.derivedQuasiCoherent_isTriangulated`
* `DCAG.Duality.quasiCoherentSupported_isStableUnderRetracts`

## References

* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 08DA](https://stacks.math.columbia.edu/tag/08DA)
* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
* [Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

-- The locally small derived categories of sheaves of modules.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  TopologicalSpace WeakSerre

universe w u

namespace DCAG.Duality

/-! ### Sheaves of modules supported on a subset -/

section Modules

variable {X : TopCat.{u}} (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X)

/-- An `𝒪`-module is supported on `T` if its stalks at the points outside `T` are zero. -/
def supportedModules : ObjectProperty (SheafOfModules.{u} 𝒪) :=
  fun M ↦ ∀ x : X, x ∉ T → IsZero ((SheafOfModules.stalkAddCommGroupFunctor 𝒪 x).obj M)

/-- A module isomorphic to one supported on `T` is supported on `T`. -/
instance supportedModules_isClosedUnderIsomorphisms :
    (supportedModules 𝒪 T).IsClosedUnderIsomorphisms where
  of_iso e hM x hx :=
    (hM x hx).of_iso ((SheafOfModules.stalkAddCommGroupFunctor 𝒪 x).mapIso e.symm)

/-- A zero module is supported on every subset. -/
theorem supportedModules_of_isZero (M : SheafOfModules.{u} 𝒪) (hM : IsZero M) :
    supportedModules 𝒪 T M :=
  fun _ _ ↦ Functor.map_isZero _ hM

/-- The modules supported on `T` form a weak Serre subcategory. -/
theorem supportedModules_isWeakSerre : IsWeakSerre (supportedModules 𝒪 T) where
  isClosedUnderIsomorphisms := supportedModules_isClosedUnderIsomorphisms 𝒪 T
  nonempty :=
    ⟨(inferInstance : HasZeroObject (SheafOfModules.{u} 𝒪)).zero.choose,
      supportedModules_of_isZero 𝒪 T _
        (inferInstance : HasZeroObject (SheafOfModules.{u} 𝒪)).zero.choose_spec⟩
  mem_of_exact5 E _ h₁ h₃ _ := fun x hx ↦
    (((SheafOfModules.exact_iff_stalkShortComplex_exact 𝒪
      (ShortComplex.mk E.f₁ E.f₂ E.zero₁)).1 E.exact₂) x).isZero_of_both_isZero
      (h₁ x hx) (h₃ x hx)

end Modules

/-! ### The derived category of complexes supported on a subset -/

section Derived

variable {X : TopCat.{u}} (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X)
  [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒪)]

/-- The objects of `D(𝒪)` whose cohomology is supported on `T`. -/
abbrev derivedSupported : ObjectProperty (DerivedCategory (SheafOfModules.{u} 𝒪)) :=
  DerivedCategoryB.derivedCategoryB (supportedModules 𝒪 T)

/-- The subcategory `D_T(𝒪)` is closed under isomorphisms. -/
instance derivedSupported_isClosedUnderIsomorphisms :
    (derivedSupported 𝒪 T).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (supportedModules_isWeakSerre 𝒪 T)

/-- The subcategory `D_T(𝒪)` of `D(𝒪)` is triangulated. -/
instance derivedSupported_isTriangulated : (derivedSupported 𝒪 T).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _ (supportedModules_isWeakSerre 𝒪 T)

/-- The subcategory `D_T(𝒪)` is closed under direct summands. -/
instance derivedSupported_isStableUnderRetracts :
    (derivedSupported 𝒪 T).IsStableUnderRetracts :=
  DerivedCategoryB.derivedCategoryB_isStableUnderRetracts _ (supportedModules_isWeakSerre 𝒪 T)

end Derived

/-! ### Quasi-coherent complexes with support, on a scheme -/

section Scheme

open DCAG.AlgebraicGeometry.QuasicoherentWeakSerre

variable (Z : Scheme.{u}) (T : Set Z)
  [HasDerivedCategory.{w} (SheafOfModules.{u} Z.ringCatSheaf)]

/-- The objects of `D(𝒪_Z)` with quasi-coherent cohomology. -/
abbrev derivedQuasiCoherent :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} Z.ringCatSheaf)) :=
  DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent Z.ringCatSheaf)

/-- The subcategory `D_QCoh(𝒪_Z)` is closed under isomorphisms. -/
instance derivedQuasiCoherent_isClosedUnderIsomorphisms :
    (derivedQuasiCoherent Z).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _ (isQuasicoherent_isWeakSerre Z)

/-- The subcategory `D_QCoh(𝒪_Z)` of `D(𝒪_Z)` is triangulated. -/
instance derivedQuasiCoherent_isTriangulated : (derivedQuasiCoherent Z).IsTriangulated :=
  DerivedCategoryB.derivedCategoryB_isTriangulated _ (isQuasicoherent_isWeakSerre Z)

/-- The subcategory `D_QCoh(𝒪_Z)` is closed under direct summands. -/
instance derivedQuasiCoherent_isStableUnderRetracts :
    (derivedQuasiCoherent Z).IsStableUnderRetracts :=
  DerivedCategoryB.derivedCategoryB_isStableUnderRetracts _ (isQuasicoherent_isWeakSerre Z)

/-- The objects of `D(𝒪_Z)` with quasi-coherent cohomology supported on `T`. -/
abbrev quasiCoherentSupported :
    ObjectProperty (DerivedCategory (SheafOfModules.{u} Z.ringCatSheaf)) :=
  derivedQuasiCoherent Z ⊓ derivedSupported Z.ringCatSheaf T

/-- The category `D_{QCoh,T}(𝒪_Z)`. -/
abbrev QuasiCoherentSupportedDerivedCategory : Type (u + 1) :=
  (quasiCoherentSupported Z T).FullSubcategory

/-- The subcategory `D_{QCoh,T}(𝒪_Z)` is closed under direct summands. -/
instance quasiCoherentSupported_isStableUnderRetracts :
    (quasiCoherentSupported Z T).IsStableUnderRetracts :=
  ⟨fun h hY ↦ ⟨prop_of_retract _ h hY.1, prop_of_retract _ h hY.2⟩⟩

end Scheme

end DCAG.Duality

end
