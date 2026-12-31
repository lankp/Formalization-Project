/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCertificate
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import Preliminaries.ModulesOnSites.TensorUnit
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat

/-!
# Local boundedness below, and relative perfectness

An object `E` of `D(𝒪_X)` on a ringed space is *locally bounded below* if every point of `X` has an
open neighbourhood `U` and an integer `N` with `H^i(E|_U) = 0` for all `i < N`, as in the criterion
[Stacks, Tag 0GEH] for relative perfectness.  For `f : X ⟶ S` flat and locally of finite
presentation, an `S`-perfect object ([Stacks, Tag 0DI0]) is locally bounded below.

## Main definitions

* `AlgebraicGeometry.RingedSpace.IsLocallyBoundedBelow`: local boundedness below.

## Main results

* `AlgebraicGeometry.isZero_homology_mapDerivedCategory_iff`: the cohomology of `G(E)` for an exact
  functor `G`.
* `AlgebraicGeometry.RingedSpace.isZero_homology_of_hasTorAmplitudeIn`: an object with Tor
  amplitude in `[a, b]` has cohomology only in `[a, b]`.
* `AlgebraicGeometry.isLocallyBoundedBelow_of_isPerfectRelativeTo`: an `S`-perfect object is
  locally bounded below.

## Implementation notes

The derived tensor product is given by a family of certificates, one for each open subspace of the
inverse image ringed space, whose underived tensor product is `- ⊗_{f⁻¹𝒪_S} -`.  By
`AlgebraicGeometry.RingedSpace.locallyHasFiniteTorDimension_congr` the finiteness of the Tor
dimension does not depend on the family.

## References

* [Stacks Project, Tag 0GEH](https://stacks.math.columbia.edu/tag/0GEH)
* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry

/-! ### Exact functors and cohomology -/

/-- For an exact additive functor `G`, the `i`-th cohomology of `G(E)` vanishes if and only if `G`
carries the `i`-th cohomology of `E` to a zero object. -/
theorem isZero_homology_mapDerivedCategory_iff {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (G : A ⥤ B)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (E : DerivedCategory A)
    (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor B i).obj (G.mapDerivedCategory.obj E)) ↔
      IsZero (G.obj ((DerivedCategory.homologyFunctor A i).obj E)) :=
  ⟨fun h ↦ h.of_iso ((G.mapDerivedCategoryHomologyIso i).app E).symm,
    fun h ↦ h.of_iso ((G.mapDerivedCategoryHomologyIso i).app E)⟩

/-- Restriction of scalars along `f⁻¹𝒪_S ⟶ 𝒪_X` reflects zero objects after restriction to an
open subspace. -/
private theorem isZero_restrictModules_of_isZero_scalarRestriction {X S : Scheme.{u}}
    (f : X ⟶ S) (U : Opens X.carrier) (M : OXMod.{u, u} X.toRingedSpace)
    (hM : IsZero ((RingedSpace.restrictModules
        (RingedSpace.inverseImage S.toRingedSpace f.base) U).obj
      ((Scheme.Hom.scalarRestriction f).obj M))) :
    IsZero ((RingedSpace.restrictModules X.toRingedSpace U).obj M) := by
  refine isZero_of_faithful (SheafOfModules.toSheaf
    (structureSheafOfRings (X.toRingedSpace.restrict U.isOpenEmbedding))) ?_
  exact Functor.map_isZero (SheafOfModules.toSheaf
    (structureSheafOfRings ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict
      U.isOpenEmbedding))) hM

namespace RingedSpace

/-! ### Local boundedness below -/

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- **Locally bounded below.**  An object `E` of `D(𝒪_X)` is locally bounded below if every
point of `X` has an open neighbourhood `U` and an integer `N` such that the cohomology sheaves
`H^i(E)` restricted to `U` vanish for all `i < N`.  This is the condition of
[Stacks, Tag 0GEH]. -/
public def IsLocallyBoundedBelow (E : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧ ∃ N : ℤ, ∀ i : ℤ, i < N →
    IsZero ((RingedSpace.restrictModules X U).obj
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj E))

/-! ### Tor amplitude bounds the cohomology -/

/-- **An object of Tor amplitude in `[a, b]` has cohomology only in `[a, b]`**, for a derived
tensor product whose underived tensor product is `- ⊗_{𝒪_X} -`. -/
public theorem isZero_homology_of_hasTorAmplitudeIn (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (D : CertifiedDerivedSheafTensoring.{d, u} X)
    (hD : D.tensor = DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf)
    (E : DerivedCategory (OXMod.{u, u} X)) (a b : ℤ) (hE : D.HasTorAmplitudeIn E a b) (i : ℤ)
    (hi : i ∉ Set.Icc a b) :
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj E) := by
  set F := SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf) with hFdef
  have hunit : D.tensor.flip.obj F ≅ 𝟭 (OXMod.{u, u} X) := by
    rw [hD, hFdef]
    exact DCAG.SheafOfModules.sheafTensorUnitNatIsoFreeSections X.sheaf
  have hex : PreservesFiniteLimits (D.tensor.flip.obj F) ∧
      PreservesFiniteColimits (D.tensor.flip.obj F) := by
    rw [← exactFunctor_iff, hD]
    exact DCAG.SheafOfModules.exactFunctor_sheafTensorFlip_of_isFlat X.sheaf F
      (DCAG.SheafOfModules.isFlat_unit X.sheaf)
  let _ := D.additive F
  obtain ⟨_, _⟩ := hex
  let _ := D.isLeftDerived F
  let _ : ((D.tensor.flip.obj F).mapDerivedCategory).IsLeftDerivedFunctor
      (D.tensor.flip.obj F).mapDerivedCategoryFactors.hom
      (HomologicalComplex.quasiIso (OXMod.{u, u} X) (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ _
  exact (((CertifiedDerivedSheafTensoring.isZero_homology_iff_of_isLeftDerived
    _ _ (D.comparison F) (D.tensor.flip.obj F).mapDerivedCategoryFactors.hom E i).trans
    (isZero_homology_mapDerivedCategory_iff (D.tensor.flip.obj F) E i)).1
      (hE F i hi)).of_iso (hunit.app _).symm

end RingedSpace

/-! ### Relatively perfect objects are locally bounded below -/

/-- **A relatively perfect object is locally bounded below** ([Stacks, Tag 0GEH], a part of (1)
implies (2)).  Let `f : X ⟶ S` be flat and locally of finite presentation.  An object of `D(𝒪_X)`
perfect relative to `S` is locally bounded below.  The derived tensor product over `f⁻¹𝒪_S` is given
by certificates `D U` whose underived tensor product is `- ⊗_{f⁻¹𝒪_S} -`. -/
@[stacks 0GEH "a part of (1) implies (2)"]
public theorem isLocallyBoundedBelow_of_isPerfectRelativeTo {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f]
    [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
    [HasDerivedCategory.{d'} (OXMod.{u, u} (RingedSpace.inverseImage S.toRingedSpace f.base))]
    [∀ U : Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      HasDerivedCategory.{d'}
        (OXMod.{u, u} ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict
          U.isOpenEmbedding))]
    (D : ∀ U : Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      RingedSpace.CertifiedDerivedSheafTensoring.{d', u}
        ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding))
    (hD : ∀ U : Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      (D U).tensor = DCAG.SheafOfModules.Tensor.sheafTensor
        ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding).sheaf)
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (hE : f.IsPerfectRelativeTo D E) :
    RingedSpace.IsLocallyBoundedBelow X.toRingedSpace E := by
  obtain ⟨I, U, hU, hTor⟩ := hE.2
  intro x
  have hx : x ∈ iSup U := by
    rw [hU]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  obtain ⟨a, b, hab⟩ := hTor j
  refine ⟨U j, hj, a, fun i hi ↦ ?_⟩
  have hamp := RingedSpace.isZero_homology_of_hasTorAmplitudeIn _ (D (U j)) (hD (U j)) _ a b hab i
    fun h ↦ absurd h.1 (by lia)
  have h1 := (isZero_homology_mapDerivedCategory_iff
    (RingedSpace.restrictModules (RingedSpace.inverseImage S.toRingedSpace f.base) (U j))
    ((Scheme.Hom.derivedScalarRestriction f).obj E) i).1 hamp
  refine isZero_restrictModules_of_isZero_scalarRestriction f (U j)
    ((DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) i).obj E) ?_
  exact h1.of_iso ((RingedSpace.restrictModules
      (RingedSpace.inverseImage S.toRingedSpace f.base) (U j)).mapIso
    (((Scheme.Hom.scalarRestriction f).mapDerivedCategoryHomologyIso i).app E)).symm

end AlgebraicGeometry

end
