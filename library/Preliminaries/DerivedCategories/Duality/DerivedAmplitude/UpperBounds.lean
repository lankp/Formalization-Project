/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedAmplitude/UpperBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds

/-!
# Upper bounds for the cohomology of a right derived functor on `X.Modules`

The bounds of [Stacks, Tag 08D4] for a right derived functor `RF` of a functor `F` on the category
`X.Modules` of modules on a scheme `X`: if `Rᵖ F` vanishes on quasi-coherent modules for `p ≥ N`,
then `RF` raises upper bounds by at most `N - 1` on complexes with quasi-coherent cohomology.

## Main results

* `AlgebraicGeometry.isQuasicoherent_homology_truncLE`,
  `AlgebraicGeometry.isQuasicoherent_homology_truncGE`: the truncations of a complex with
  quasi-coherent cohomology have quasi-coherent cohomology.
* `AlgebraicGeometry.isLE_rightDerivedFunctor_obj_of_isZero`: the bound for `RF(E)`.
* `AlgebraicGeometry.isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero`: the map
  `Hⁱ(RF(E)) ⟶ Hⁱ(RF(τ_{≥ b - N + 1} E))` is an isomorphism for `i ≥ b`.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SmallDerivedCategory

universe w u

namespace AlgebraicGeometry

/-- A module isomorphic to a quasi-coherent one is quasi-coherent. -/
theorem isQuasicoherent_of_iso (X : Scheme.{u}) (M M' : X.Modules) (e : M ≅ M')
    (hM : M.IsQuasicoherent) : M'.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e hM

/-- A module that is a zero object is quasi-coherent. -/
theorem isQuasicoherent_of_isZero (X : Scheme.{u}) (M : X.Modules) (hM : IsZero M) :
    M.IsQuasicoherent :=
  have := containsZero_isQuasicoherent X
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isZero hM

/-- If `E` has quasi-coherent cohomology, then so does `τ_{≤ a} E`. -/
theorem isQuasicoherent_homology_truncLE (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
    (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (a i : ℤ) : ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.TStructure.t.truncLE a).obj E)).IsQuasicoherent :=
  let P : ObjectProperty X.Modules := SheafOfModules.isQuasicoherent X.ringCatSheaf
  have : P.IsClosedUnderIsomorphisms :=
    inferInstanceAs (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderIsomorphisms
  have : P.ContainsZero := containsZero_isQuasicoherent X
  prop_homologyFunctor_truncLE_obj P E hE a i

/-- If `E` has quasi-coherent cohomology, then so does `τ_{≥ a} E`. -/
theorem isQuasicoherent_homology_truncGE (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
    (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (a i : ℤ) : ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((DerivedCategory.TStructure.t.truncGE a).obj E)).IsQuasicoherent :=
  let P : ObjectProperty X.Modules := SheafOfModules.isQuasicoherent X.ringCatSheaf
  have : P.IsClosedUnderIsomorphisms :=
    inferInstanceAs (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderIsomorphisms
  have : P.ContainsZero := containsZero_isQuasicoherent X
  prop_homologyFunctor_truncGE_obj P E hE a i

attribute [local instance] HasDerivedCategory.standard

section Scheme

variable (X : Scheme.{u}) {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
  [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B]
  (F : X.Modules ⥤ B) [F.Additive]
  [PreservesLimitsOfShape (Discrete ℕ) F]
  (RF : DerivedCategory X.Modules ⥤ DerivedCategory B)
  (alpha : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor alpha
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]

include F alpha in
/-- Suppose that `Rᵖ F` vanishes on quasi-coherent modules for `p ≥ N`. If `E` has quasi-coherent
cohomology, then `Hⁱ(RF(E)) ⟶ Hⁱ(RF(τ_{≥ b - N + 1} E))` is an isomorphism for `i ≥ b`
([Stacks, Tag 08D4, (2)]). -/
theorem isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero
    (N : ℕ)
    (hRF : ∀ M : X.Modules, M.IsQuasicoherent → ∀ p : ℤ, (N : ℤ) ≤ p →
      IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory X.Modules)
    (hE : ∀ j : ℤ,
      ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map ((DerivedCategory.TStructure.t.truncGEπ (b - (N : ℤ) + 1)).app E))) :=
  @isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero_rightDerivedPlus X B _ _ _ _ _
    F ‹_› ‹_› RF alpha ‹_› N hRF E hE b i hi

include F alpha in
/-- Suppose that `Rᵖ F` vanishes on quasi-coherent modules for `p ≥ N`. If `E` has quasi-coherent
cohomology and lies in degrees `≤ b`, then `RF(E)` lies in degrees `≤ b + N - 1`
([Stacks, Tag 08D4, (3)]). -/
theorem isLE_rightDerivedFunctor_obj_of_isZero
    (N : ℕ)
    (hRF : ∀ M : X.Modules, M.IsQuasicoherent → ∀ p : ℤ, (N : ℤ) ≤ p →
      IsZero ((F.rightDerivedPlus p).obj M))
    (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ,
      ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) : (RF.obj E).IsLE (b + (N : ℤ) - 1) :=
  @isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus X B _ _ _ _ _ F ‹_› ‹_› RF alpha ‹_› N
    hRF E hcoh b hE

end Scheme

end AlgebraicGeometry

end
