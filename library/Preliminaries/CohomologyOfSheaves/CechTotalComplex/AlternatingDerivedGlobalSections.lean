/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/AlternatingDerivedGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AlternatingInjectiveQuasiIso
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# The alternating Čech complex and derived global sections

Let `(X, O_X)` be a ringed space and `U` a finite open cover of `X`. For every complex `F` of
`O_X`-modules there is a map `Tot(Č_alt(U, F)) ⟶ RΓ(X, F)`, natural in `F` and compatible with the
maps from the global sections of `F`. The derived global sections are the global sections of a
functorial K-injective resolution, which exists by
`DCAG.Injectives.exists_functorial_quasiIso_isKInjective` ([Stacks, Tag 079P]).

## Main definitions

* `DCAG.Cech.globalSectionsUliftDerivedFunctor`, `DCAG.Cech.alternatingCechDerivedFunctor`: the
  global sections and the total alternating Čech complex of a complex of modules, in `D(Ab)`.
* `DCAG.Cech.unboundedDerivedGlobalSectionsFunctor`: the derived global sections.
* `DCAG.Cech.globalSectionsToUnboundedDerived`: the map from the global sections to the derived
  global sections.
* `DCAG.Cech.alternatingCechToDerivedComparison`: the comparison of the alternating Čech complex and
  the derived global sections.

## Main results

* `DCAG.Cech.isIso_globalSectionsToAlternatingCechDerived_of_injective`: the map from the global
  sections to the alternating Čech complex is an isomorphism for a complex of injectives.

## References

* [Stacks Project, Tag 08C1](https://stacks.math.columbia.edu/tag/08C1)
* [Stacks Project, Tag 08C0](https://stacks.math.columbia.edu/tag/08C0)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

universe u

namespace DCAG.Cech

noncomputable section

variable (X : TopCat.{u})

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

attribute [local instance] HasDerivedCategory.standard

/-- Sheaves of modules on a site form a Grothendieck abelian category. -/
local instance modulesIsGrothendieckAbelian
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) :=
  inferInstance

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The functorial K-injective resolution of a complex of modules ([Stacks, Tag 079P]). It is
reducible since it only abbreviates a chosen functor. -/
noncomputable abbrev kInjectiveResolution :
    CochainComplex (SheafOfModules.{u} R) ℤ ⥤ CochainComplex (SheafOfModules.{u} R) ℤ :=
  DCAG.Injectives.kInjectiveResolutionFunctor (SheafOfModules.{u} R)

/-- The map from a complex of modules to its functorial K-injective resolution, as a natural
transformation. It is reducible since it only abbreviates a chosen one. -/
noncomputable abbrev kInjectiveResolutionInclusion :
    Functor.id (CochainComplex (SheafOfModules.{u} R) ℤ) ⟶ kInjectiveResolution X R :=
  DCAG.Injectives.kInjectiveResolutionInclusion (SheafOfModules.{u} R)

/-- The map from a complex of modules to its functorial K-injective resolution. -/
noncomputable def kInjectiveResolutionUnit (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    K ⟶ (kInjectiveResolution X R).obj K :=
  (kInjectiveResolutionInclusion X R).app K

/-- The complex of global sections of a complex of modules, in `D(Ab)`. -/
noncomputable def globalSectionsUliftDerivedFunctor :
    CochainComplex (SheafOfModules.{u} R) ℤ ⥤ DerivedCategory AddCommGrpCat.{u} :=
  underlyingPresheafComplexFunctor X R ⋙ globalSectionsUliftComplexFunctor.{u, u, u} X ⋙
    DerivedCategory.Q

/-- The total alternating Čech complex of a complex of modules, in `D(Ab)`. -/
noncomputable def alternatingCechDerivedFunctor {I : Type u} (U : I → Opens X) :
    CochainComplex (SheafOfModules.{u} R) ℤ ⥤ DerivedCategory AddCommGrpCat.{u} :=
  underlyingPresheafComplexFunctor X R ⋙ alternatingCechTotalComplexFunctor U ⋙
    DerivedCategory.Q

/-- The derived global sections of a complex of modules: the global sections of its functorial
K-injective resolution, in `D(Ab)`. -/
noncomputable def unboundedDerivedGlobalSectionsFunctor :
    CochainComplex (SheafOfModules.{u} R) ℤ ⥤ DerivedCategory AddCommGrpCat.{u} :=
  kInjectiveResolution X R ⋙ globalSectionsUliftDerivedFunctor X R

/-- The map from the global sections of a complex to its total alternating Čech complex, in
`D(Ab)`. -/
noncomputable def globalSectionsToAlternatingCechDerived {I : Type u} (U : I → Opens X) :
    globalSectionsUliftDerivedFunctor X R ⟶ alternatingCechDerivedFunctor X R U :=
  Functor.whiskerRight
    (Functor.whiskerLeft (underlyingPresheafComplexFunctor X R)
      (globalSectionsToAlternatingCech X U))
    DerivedCategory.Q

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat] in
/-- The value of `globalSectionsToAlternatingCechDerived` at a complex. -/
@[simp]
theorem globalSectionsToAlternatingCechDerived_app {I : Type u} (U : I → Opens X)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    (globalSectionsToAlternatingCechDerived X R U).app K =
      DerivedCategory.Q.map ((globalSectionsToAlternatingCech X U).app
        ((underlyingPresheafComplexFunctor X R).obj K)) :=
  rfl

/-- The map from the global sections to the derived global sections of a complex of modules. -/
noncomputable def globalSectionsToUnboundedDerived :
    globalSectionsUliftDerivedFunctor X R ⟶ unboundedDerivedGlobalSectionsFunctor X R :=
  (Functor.leftUnitor (globalSectionsUliftDerivedFunctor X R)).inv ≫
    Functor.whiskerRight (kInjectiveResolutionInclusion X R)
      (globalSectionsUliftDerivedFunctor X R)

/-- The value of `globalSectionsToUnboundedDerived` at a complex. -/
@[simp]
theorem globalSectionsToUnboundedDerived_app (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    (globalSectionsToUnboundedDerived X R).app K =
      (globalSectionsUliftDerivedFunctor X R).map (kInjectiveResolutionUnit X R K) :=
  Category.id_comp _

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat] in
/-- The map from the global sections to the total alternating Čech complex is an isomorphism for a
complex of injective modules. -/
theorem isIso_globalSectionsToAlternatingCechDerived_of_injective
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U)
    (L : CochainComplex (SheafOfModules.{u} R) ℤ) (hL : ∀ n : ℤ, Injective (L.X n)) :
    IsIso ((globalSectionsToAlternatingCechDerived X R U).app L) := by
  have := quasiIso_globalSectionsToAlternatingCech_of_injective X U hU L hL
  change IsIso (DerivedCategory.Q.map
    ((globalSectionsToAlternatingCech X U).app ((underlyingPresheafComplexFunctor X R).obj L)))
  infer_instance

/-- The map from the derived global sections of a complex to the total alternating Čech complex of
its K-injective resolution. -/
noncomputable def kInjectiveResolutionAlternatingCechMap {I : Type u} (U : I → Opens X) :
    unboundedDerivedGlobalSectionsFunctor X R ⟶
      kInjectiveResolution X R ⋙ alternatingCechDerivedFunctor X R U :=
  Functor.whiskerLeft (kInjectiveResolution X R)
    (globalSectionsToAlternatingCechDerived X R U)

/-- The value of `kInjectiveResolutionAlternatingCechMap` at a complex. -/
@[simp]
theorem kInjectiveResolutionAlternatingCechMap_app {I : Type u} (U : I → Opens X)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    (kInjectiveResolutionAlternatingCechMap X R U).app K =
      (globalSectionsToAlternatingCechDerived X R U).app
        ((kInjectiveResolution X R).obj K) :=
  rfl

/-- The map `kInjectiveResolutionAlternatingCechMap` is an isomorphism for a finite cover. -/
theorem isIso_kInjectiveResolutionAlternatingCechMap
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U) :
    IsIso (kInjectiveResolutionAlternatingCechMap X R U) := by
  have happ : ∀ K, IsIso ((kInjectiveResolutionAlternatingCechMap X R U).app K) := fun K ↦
    isIso_globalSectionsToAlternatingCechDerived_of_injective X R U hU
      ((kInjectiveResolution X R).obj K) (fun _ ↦ inferInstance)
  exact NatIso.isIso_of_isIso_app _

/-- The derived global sections of a complex are the total alternating Čech complex of its
K-injective resolution, for a finite cover. -/
noncomputable def kInjectiveResolutionAlternatingCechIso
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U) :
    unboundedDerivedGlobalSectionsFunctor X R ≅
      kInjectiveResolution X R ⋙ alternatingCechDerivedFunctor X R U := by
  have := isIso_kInjectiveResolutionAlternatingCechMap X R U hU
  exact asIso (kInjectiveResolutionAlternatingCechMap X R U)

/-- The value of `kInjectiveResolutionAlternatingCechIso` at a complex. -/
@[simp]
theorem kInjectiveResolutionAlternatingCechIso_hom_app
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    (kInjectiveResolutionAlternatingCechIso X R U hU).hom.app K =
      (globalSectionsToAlternatingCechDerived X R U).app
        ((kInjectiveResolution X R).obj K) :=
  rfl

/-- The map of total alternating Čech complexes, in `D(Ab)`, induced by the map from a complex to
its K-injective resolution. -/
noncomputable def alternatingCechResolutionMap {I : Type u} (U : I → Opens X)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    (alternatingCechDerivedFunctor X R U).obj K ⟶
      (kInjectiveResolution X R ⋙ alternatingCechDerivedFunctor X R U).obj K :=
  (alternatingCechDerivedFunctor X R U).map (kInjectiveResolutionUnit X R K)

/-- The comparison of the total alternating Čech complex of a finite cover with the derived global
sections, through the K-injective resolution ([Stacks, Tag 08C1]). -/
noncomputable def alternatingCechToDerivedComparison
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U) :
    alternatingCechDerivedFunctor X R U ⟶ unboundedDerivedGlobalSectionsFunctor X R :=
  (Functor.leftUnitor (alternatingCechDerivedFunctor X R U)).inv ≫
    Functor.whiskerRight (kInjectiveResolutionInclusion X R)
      (alternatingCechDerivedFunctor X R U) ≫
    (kInjectiveResolutionAlternatingCechIso X R U hU).symm.hom

/-- The value of `alternatingCechToDerivedComparison` at a complex. -/
theorem alternatingCechToDerivedComparison_app
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U)
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    (alternatingCechToDerivedComparison X R U hU).app K =
      alternatingCechResolutionMap X R U K ≫
        (kInjectiveResolutionAlternatingCechIso X R U hU).inv.app K := by
  simp only [alternatingCechToDerivedComparison, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Iso.symm_hom, Category.id_comp]
  rfl

end

end DCAG.Cech

end
