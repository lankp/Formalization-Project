/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedExtOnAnOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom

/-!
# Ext groups over an open as the cohomology of the internal Hom complex

Let `K` and `L` be objects of the derived category of a ringed space `(X, O_X)`, represented by a
K-flat complex `A` and a K-injective complex `I`. The internal Hom complex `SheafHom^•(A, I)` is
K-injective, and the cohomology of degree `n` of its sections over an open `U` is
`Ext^n(K|_U, L|_U)`.

## Main definitions

* `DCAG.SheafOfModules.homSheafComplex`: the internal Hom complex of the representatives.
* `DCAG.SheafOfModules.homSheafComplexSectionHomologyEquiv`: the isomorphism with
  `Ext^n(K|_U, L|_U)`.

## Main results

* `DCAG.SheafOfModules.isKInjective_homSheafComplex`: the internal Hom complex is K-injective.

## References

* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
* [Stacks Project, Tag 0A8T](https://stacks.math.columbia.edu/tag/0A8T)
* [Stacks Project, Tag 08FI](https://stacks.math.columbia.edu/tag/08FI)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology.ModuleSections

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose

/-! ### Section cohomology of the internal Hom complex in every degree -/

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-! ### Vanishing of cohomology is reflected by a faithful exact functor -/

/-- A faithful exact additive functor neither creates nor destroys the vanishing of a cohomology
group: vanishing in degree `n` is exactness at `n`, which such a functor reflects. -/
theorem isZero_homology_mapHomologicalComplex_iff {C D : Type (u + 1)} [Category.{u} C]
    [Category.{u} D] [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive] [G.Faithful]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (N : CochainComplex C ℤ) (n : ℤ) :
    IsZero (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj N).homology n) ↔
      IsZero (N.homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    ← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.exact_map_iff_of_faithful (N.sc n) G

/-- If `I` is K-injective, then the cohomology of degree `n` of the sections over `U` of the
internal Hom complex of `L` and `I` is the group of morphisms `L|_U ⟶ I|_U` of degree `n` in the
derived category of `O_U`-modules. -/
def sheafHomComplexSectionHomologyEquivShiftedHom
    (L I : CochainComplex (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ)
    [I.IsKInjective] (U : Opens X) (n : ℤ) :
    ((sectionComplex Rc (sheafHomComplex Rc L I).obj U).homology n : Type u) ≃+
      ShiftedHom (DerivedCategory.Q.obj (restrictComplex Rc L U))
        (DerivedCategory.Q.obj (restrictComplex Rc I U)) n := by
  letI : (restrictComplex Rc I U).IsKInjective :=
    DCAG.Cohomology.Localization.isKInjective_over (Opens.grothendieckTopology X)
      (Tensor.ringSheaf.{u, u, u} Rc) U I
  letI : ((restrictComplex Rc I U)⟦n⟧).IsKInjective :=
    (CochainComplex.isKInjective_shift_iff _ _).2 inferInstance
  exact (RingedSite.sheafHomComplexSectionHomologyEquivHomotopyCategory
      (ringedSite Rc) L I U n).trans
    ((RingedSite.homotopyHomDerivedCategoryEquiv (restrictComplex Rc L U)
        ((restrictComplex Rc I U)⟦n⟧)).trans
      (CategoryTheory.Linear.homCongr ℤ (Iso.refl _)
        ((DerivedCategory.Q.commShiftIso n).app (restrictComplex Rc I U))).toAddEquiv)

/-! ### The internal Hom complex of chosen representatives -/

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor.{u, u, u, u, u} Rc)
      (ComplexShape.up ℤ)]

variable (K L : DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)))

/-- The chosen K-flat complex representing an object of `D(O_X)` ([Stacks, Tag 06YS]). -/
abbrev kFlatRepresentative :
    CochainComplex (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ :=
  RingedSite.kFlatModel (ringedSite Rc) K

/-- The chosen K-injective complex representing an object of `D(O_X)`. -/
abbrev kInjectiveRepresentative :
    CochainComplex (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ :=
  RingedSite.kInjectiveModel (ringedSite Rc) L

/-- The chosen K-injective representative is K-injective. -/
instance isKInjective_kInjectiveRepresentative :
    (kInjectiveRepresentative Rc L).IsKInjective :=
  RingedSite.isKInjective_kInjectiveModel (ringedSite Rc) L

/-- The internal Hom complex of `K` and `L`. The internal Hom complex from the chosen K-flat
representative of `K` into the chosen K-injective representative of `L`: a single complex of
`O_X`-modules whose cohomology of sections over an open `U` is `Ext^n(K|_U, L|_U)` in every
degree. -/
abbrev homSheafComplex :
    CochainComplex (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ :=
  (sheafHomComplex Rc (kFlatRepresentative Rc K) (kInjectiveRepresentative Rc L)).obj

/-- The internal Hom complex `homSheafComplex` is K-injective. -/
instance isKInjective_homSheafComplex : (homSheafComplex Rc K L).IsKInjective :=
  RingedSite.isKInjective_sheafHomComplex_of_isKFlat (ringedSite Rc) _ _
    (RingedSite.isKFlat_kFlatModel (ringedSite Rc) K)

/-- The object of `D(O_X)` of the complex `homSheafComplex`, which is isomorphic to
`RSheafHom(K, L)`. It is reducible since it only abbreviates the image of the complex. -/
abbrev homSheafObject :
    DerivedCategory (_root_.SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) :=
  DerivedCategory.Q.obj (homSheafComplex Rc K L)

/-- The chosen internal Hom complex does represent the derived internal Hom `RSheafHom(K, L)`. -/
def homSheafObjectIso :
    ((derivedSheafHom Rc).obj (op K)).obj L ≅ homSheafObject Rc K L :=
  RingedSite.derivedSheafHomObjectsModelIso (ringedSite Rc)
      (RingedSite.kFlatModelIso (ringedSite Rc) K)
      (RingedSite.kInjectiveModelIso (ringedSite Rc) L) ≪≫
    @RingedSite.derivedSheafHomComparison (ringedSite Rc) _ _ _
      (RingedSite.isKInjective_kInjectiveModel (ringedSite Rc) L)

section Open

variable (U : Opens X)
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (Tensor.ringSheaf.{u, u, u} Rc) U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (Tensor.ringSheaf.{u, u, u} Rc) U)]

/-- The cohomology of degree `n` of the sections over `U` of `homSheafComplex` is the group
`Ext^n(K|_U, L|_U)` in the derived category of `O_U`-modules. -/
def homSheafComplexSectionHomologyEquiv (n : ℤ) :
    ((sectionComplex Rc (homSheafComplex Rc K L) U).homology n : Type u) ≃+
      ShiftedHom
        ((SheafOfModules.overFunctor.{u} (Tensor.ringSheaf.{u, u, u} Rc) U).mapDerivedCategory.obj
          K)
        ((SheafOfModules.overFunctor.{u} (Tensor.ringSheaf.{u, u, u} Rc) U).mapDerivedCategory.obj
          L)
        n :=
  (sheafHomComplexSectionHomologyEquivShiftedHom Rc _ _ U n).trans
    (CategoryTheory.Linear.homCongr ℤ
      (RingedSite.restrictModelIso (ringedSite Rc) U
        (RingedSite.kFlatModelIso (ringedSite Rc) K))
      ((shiftFunctor _ n).mapIso
        (RingedSite.restrictModelIso (ringedSite Rc) U
          (RingedSite.kInjectiveModelIso (ringedSite Rc) L)))).toAddEquiv

end Open

end DCAG.SheafOfModules

end
