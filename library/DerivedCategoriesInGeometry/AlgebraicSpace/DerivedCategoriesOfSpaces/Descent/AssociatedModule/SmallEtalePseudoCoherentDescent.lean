/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtalePseudoCoherentDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtalePseudoCoherentForward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleSliceBoundedAbove
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.ModuleTypesUnderEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalencePullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackPresentationAssembly
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleSliceFiniteType
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# Pseudo-coherence on the small étale and small Zariski sites of a scheme

Let `ε` be the morphism from the small étale site of a scheme `S` to its small Zariski site.  An
object `E` of `D(𝒪_S)` is `m`-pseudo-coherent if and only if `ε^*E` is.

## Main definitions

* `AlgebraicGeometry.SmallEtale.sliceAssociatedModule`: the functor `ε_V^*` for an open `V` of `S`
* `AlgebraicGeometry.SmallEtale.associatedModuleOverComplexIso`: `ε_V^*(K|_V) ≅ (ε^*K)|_V`
* `AlgebraicGeometry.SmallEtale.opensExtendComplex`: a complex of `𝒪_S`-modules that restricts to a
  given complex on `V`
* `AlgebraicGeometry.SmallEtale.SliceEtaleClause`: `ε_V^*K` is `m`-pseudo-coherent

## Main results

* `AlgebraicGeometry.SmallEtale.isStrictlyPerfect_sliceAssociatedModule`
* `AlgebraicGeometry.SmallEtale.isFiniteType_homology_over_of_sliceEtaleClause`
* `AlgebraicGeometry.SmallEtale.isPseudoCoherentFrom_over_of_gap`
* `AlgebraicGeometry.SmallEtale.isPseudoCoherentFromZariski_of_isPseudoCoherentFromSmallEtale`
* `AlgebraicGeometry.SmallEtale.isPseudoCoherentFromZariski_iff`

## References

* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 08FV](https://stacks.math.columbia.edu/tag/08FV)
* [Stacks Project, Tag 08FX](https://stacks.math.columbia.edu/tag/08FX)
* [Stacks Project, Tag 08HD](https://stacks.math.columbia.edu/tag/08HD)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace

universe u d d' dz de

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Sheafification on the slices of the small étale ringed site -/

/-- Abelian presheaves on a slice of the small étale site have a sheafification. -/
public instance hasSheafify_smallEtaleRingedSiteOver (T : SmallEtale B S hS) :
    HasSheafify ((smallEtaleRingedSite B S hS).over T).J AddCommGrpCat.{u} :=
  hasSheafify_smallEtaleOver B S hS T

/-- On a slice of the small étale site, the maps of abelian presheaves that become isomorphisms of
sheaves are the locally bijective ones. -/
public instance wEqualsLocallyBijective_smallEtaleRingedSiteOver (T : SmallEtale B S hS) :
    ((smallEtaleRingedSite B S hS).over T).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstanceAs (((topology B S hS).over T).WEqualsLocallyBijective AddCommGrpCat.{u})

/-- Abelian presheaves on an iterated slice of the small étale site have a sheafification. -/
public instance hasSheafify_smallEtaleRingedSiteOverOver (T : SmallEtale B S hS) :
    ∀ U : ((smallEtaleRingedSite B S hS).over T).C,
      HasSheafify (((smallEtaleRingedSite B S hS).over T).J.over U) AddCommGrpCat.{u} :=
  fun U ↦ hasSheafify_smallEtaleOverOver B S hS T U

/-- On an iterated slice of the small étale site, the maps of abelian presheaves that become
isomorphisms of sheaves are the locally bijective ones. -/
public instance wEqualsLocallyBijective_smallEtaleRingedSiteOverOver (T : SmallEtale B S hS) :
    ∀ U : ((smallEtaleRingedSite B S hS).over T).C,
      (((smallEtaleRingedSite B S hS).over T).J.over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} :=
  fun U ↦ wEqualsLocallyBijective_smallEtaleOverOver B S hS T U

/-! ### The associated-module functor of the small étale site of an open -/

/-- The functor `ε_V^*` from modules on the small Zariski site of an open `V` of `S` to modules on
its small étale site. -/
public noncomputable abbrev sliceAssociatedModule (V : S.Opens) :
    SheafOfModules.{u} (S.ringCatSheaf.over V) ⥤
      SheafOfModules.{u} ((structureSheaf B S hS).over ((opensToSmallEtale B S hS).obj V)) :=
  SheafOfModules.pullback.{u} (sliceStructureMap B S hS V)

/-- The functor `ε_V^*` is additive. -/
public instance additive_sliceAssociatedModule (V : S.Opens) :
    (sliceAssociatedModule B S hS V).Additive :=
  SheafOfModules.pullback_additive (sliceStructureMap B S hS V)

/-- The functor `ε_V^*` is left exact. -/
public instance preservesFiniteLimits_sliceAssociatedModule (V : S.Opens) :
    PreservesFiniteLimits (sliceAssociatedModule B S hS V) :=
  preservesFiniteLimits_pullback_sliceStructureMap B S hS V

/-- The functor `ε_V^*` is right exact. -/
public instance preservesFiniteColimits_sliceAssociatedModule (V : S.Opens) :
    PreservesFiniteColimits (sliceAssociatedModule B S hS V) :=
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0}
    (F := sliceAssociatedModule B S hS V)

/-- The functor `ε_V^*` takes the structure sheaf to the structure sheaf. -/
public noncomputable def sliceAssociatedModuleUnitIso (V : S.Opens) :
    (sliceAssociatedModule B S hS V).obj (SheafOfModules.unit (S.ringCatSheaf.over V)) ≅
      SheafOfModules.unit ((structureSheaf B S hS).over ((opensToSmallEtale B S hS).obj V)) :=
  asIso (SheafOfModules.pullbackObjUnitToUnit.{u} (sliceStructureMap B S hS V))

/-- The functor `ε_V^*` takes strictly perfect complexes to strictly perfect complexes. -/
public theorem isStrictlyPerfect_sliceAssociatedModule (V : S.Opens)
    {P : CochainComplex (SheafOfModules.{u} (S.ringCatSheaf.over V)) ℤ}
    (hP : IsStrictlyPerfect (S.ringCatSheaf.over V) P) :
    IsStrictlyPerfect ((structureSheaf B S hS).over ((opensToSmallEtale B S hS).obj V))
      (((sliceAssociatedModule B S hS V).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) :=
  SheafOfModules.isStrictlyPerfect_map (sliceAssociatedModule B S hS V)
    (sliceAssociatedModuleUnitIso B S hS V) hP

/-- The functor `ε^*` is additive. -/
public instance additive_pullback_structureMap :
    (SheafOfModules.pullback.{u} (structureMap B S hS)).Additive :=
  SheafOfModules.pullback_additive (structureMap B S hS)

/-- For a complex `K` of `𝒪_S`-modules, `ε_V^*(K|_V) ≅ (ε^*K)|_V`. -/
public noncomputable def associatedModuleOverComplexIso (V : S.Opens) :
    (SheafOfModules.overFunctor.{u} S.ringCatSheaf V).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        (sliceAssociatedModule B S hS V).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (SheafOfModules.pullback.{u} (structureMap B S hS)).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        (SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
          ((opensToSmallEtale B S hS).obj V)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso
      (Iso.refl (SheafOfModules.overFunctor.{u} S.ringCatSheaf V ⋙
        sliceAssociatedModule B S hS V)) (ComplexShape.up ℤ) ≪≫
    NatIso.mapHomologicalComplex (associatedModuleOverIso B S hS V) (ComplexShape.up ℤ) ≪≫
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (SheafOfModules.pullback.{u} (structureMap B S hS) ⋙
          SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
            ((opensToSmallEtale B S hS).obj V))) (ComplexShape.up ℤ)).symm

/-! ### Extending a complex from a Zariski slice to the whole of `S` -/

/-- The direct image along an open immersion `V ↪ S` is additive. -/
public instance additive_opensRestrictionSection (V : S.Opens) :
    (opensRestrictionSection S V).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The direct image of a complex along an open immersion `V ↪ S`. -/
public noncomputable def opensExtendComplex (V : S.Opens)
    (K : CochainComplex (SheafOfModules.{u} (S.ringCatSheaf.over V)) ℤ) :
    CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ :=
  ((opensRestrictionSection S V).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The complex `opensExtendComplex S V K` restricts to `K` on `V`. -/
public noncomputable def opensExtendComplexIso (V : S.Opens)
    (K : CochainComplex (SheafOfModules.{u} (S.ringCatSheaf.over V)) ℤ) :
    S.zariskiRingedSite.restrictComplex (opensExtendComplex S V K) V ≅ K :=
  (Functor.mapHomologicalComplexCompIso (opensRestrictionSectionIso S V)
      (ComplexShape.up ℤ) ≪≫
    Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).app K

/-! ### Cohomology of a restriction -/

/-- The cohomology of `𝒦|_V` is the restriction to `V` of the cohomology of `𝒦`. -/
public noncomputable def restrictComplexHomologyIso (V : S.Opens)
    (𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ) (j : ℤ) :
    (S.zariskiRingedSite.restrictComplex 𝒦 V).homology j ≅ (𝒦.homology j).over V :=
  have : PreservesFiniteLimits (SheafOfModules.overFunctor.{u} S.ringCatSheaf V) :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits V
  have : PreservesFiniteColimits (SheafOfModules.overFunctor.{u} S.ringCatSheaf V) :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits V
  have : (SheafOfModules.overFunctor.{u} S.ringCatSheaf V).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  ShortComplex.mapHomologyIso (𝒦.sc j) (SheafOfModules.overFunctor.{u} S.ringCatSheaf V)

/-- For an exact functor `F` and an isomorphism `K ≅ E` in the derived category, for a complex `K`,
the isomorphism `F(K) ≅ F(E)`. -/
private noncomputable def mapDerivedCategoryIso {C₁ C₂ : Type*} [Category* C₁] [Abelian C₁]
    [HasDerivedCategory C₁] [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : CochainComplex C₁ ℤ} {E : DerivedCategory C₁} (e : DerivedCategory.Q.obj K ≅ E) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      F.mapDerivedCategory.obj E :=
  (F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e

/-! ### Étale pseudo-coherence at an open of `S` -/

section Descent

variable [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))]
  [hZar : ∀ W : S.Opens, HasDerivedCategory.{dz} (SheafOfModules.{u} (S.ringCatSheaf.over W))]
  [hEt : ∀ T : SmallEtale B S hS,
    HasDerivedCategory.{de} (SheafOfModules.{u} ((structureSheaf B S hS).over T))]

/-- A derived category of modules on the slice of the small Zariski site over an open `W`. -/
local instance zariskiOverHasDerivedCategory (W : S.Opens) :
    HasDerivedCategory.{dz} (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (S.zariskiRingedSite.over W).O)) :=
  hZar W

/-- A derived category of modules on the slice of the small étale site over an object `T`. -/
local instance smallEtaleOverHasDerivedCategory (T : SmallEtale B S hS) :
    HasDerivedCategory.{de}
      (SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((smallEtaleRingedSite B S hS).over T).O)) :=
  hEt T

/-- Derived categories of modules over the restrictions of the structure sheaf of the small étale
site. -/
local instance smallEtaleRingSheafOverHasDerivedCategory :
    ∀ T : (smallEtaleRingedSite B S hS).C, HasDerivedCategory.{de}
      (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS).O).over T)) :=
  fun T ↦ hEt T

/-- Derived categories of modules over the restrictions of the structure sheaf of the small Zariski
site. -/
local instance zariskiRingSheafOverHasDerivedCategory :
    ∀ V : S.zariskiRingedSite.C, HasDerivedCategory.{dz}
      (SheafOfModules.{u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O).over V)) :=
  fun V ↦ hZar V

/-- For a complex `K` of modules on an open `V` of `S`, the complex `ε_V^*K` is `m`-pseudo-coherent
on the small étale site of `V`. -/
public abbrev SliceEtaleClause (V : S.Opens)
    (K : CochainComplex (SheafOfModules.{u} (S.ringCatSheaf.over V)) ℤ) (m : ℤ) : Prop :=
  ((smallEtaleRingedSite B S hS).over ((opensToSmallEtale B S hS).obj V)).IsPseudoCoherentFrom
    (DerivedCategory.Q.obj
      (((sliceAssociatedModule B S hS V).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) m

omit [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))] hZar hEt in
/-- For a complex `𝒦` of `𝒪_S`-modules, `H^j(ε_V^*(𝒦|_V)) ≅ ε_V^*(H^j(𝒦)|_V)`. -/
private noncomputable def homologySliceAssociatedModuleIso (V : S.Opens)
    (𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ) (j : ℤ) :
    (((sliceAssociatedModule B S hS V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (S.zariskiRingedSite.restrictComplex 𝒦 V)).homology j ≅
        (sliceAssociatedModule B S hS V).obj ((𝒦.homology j).over V) :=
  let F := sliceAssociatedModule B S hS V
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  @ShortComplex.mapHomologyIso _ _ _ _ _ _
      ((S.zariskiRingedSite.restrictComplex 𝒦 V :
        CochainComplex (SheafOfModules.{u} (S.ringCatSheaf.over V)) ℤ).sc j) F
      (Functor.preservesZeroMorphisms_of_additive F) inferInstance inferInstance
      (@Functor.PreservesHomology.preservesLeftHomologyOf _ _ _ _ _ _ F
        (Functor.preservesZeroMorphisms_of_additive F)
        ((S.zariskiRingedSite.restrictComplex 𝒦 V :
          CochainComplex (SheafOfModules.{u} (S.ringCatSheaf.over V)) ℤ).sc j) this) ≪≫
    F.mapIso (restrictComplexHomologyIso S V 𝒦 j)

omit [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))] hZar in
/-- Let `𝒦` be a complex of `𝒪_S`-modules and `V` an open of `S` with `ε_V^*(𝒦|_V)`
`m`-pseudo-coherent. If `m ≤ b` and `H^j(𝒦)|_V = 0` for `j > b`, then `H^b(𝒦)|_V` is of finite type.
-/
public theorem isFiniteType_homology_over_of_sliceEtaleClause (V : S.Opens)
    (𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ) (m b : ℤ) (hmb : m ≤ b)
    (hét : SliceEtaleClause B S hS V (S.zariskiRingedSite.restrictComplex 𝒦 V) m)
    (hvanish : ∀ j : ℤ, b < j → IsZero ((𝒦.homology j).over V)) :
    SheafOfModules.IsFiniteType ((𝒦.homology b).over V) := by
  set L := ((sliceAssociatedModule B S hS V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (S.zariskiRingedSite.restrictComplex 𝒦 V)
  have hLhom (j : ℤ) := homologySliceAssociatedModuleIso B S hS V 𝒦 j
  have hLb : ((smallEtaleRingedSite B S hS).over
      ((opensToSmallEtale B S hS).obj V)).IsPseudoCoherentFrom (DerivedCategory.Q.obj L) b :=
    RingedSite.isPseudoCoherentFrom_mono _ _ hét hmb
  have hvan : ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
          ((smallEtaleRingedSite B S hS).over ((opensToSmallEtale B S hS).obj V)).O)) i).obj
            (DerivedCategory.Q.obj L)) := by
    intro i hi
    refine IsZero.of_iso (IsZero.of_iso ((sliceAssociatedModule B S hS V).map_isZero (hvanish i hi))
      (hLhom i)) ?_
    exact (DerivedCategory.homologyFunctorFactors _ i).app L
  have hftL := RingedSite.isFiniteType_homology
    (X := (smallEtaleRingedSite B S hS).over ((opensToSmallEtale B S hS).obj V))
    (DerivedCategory.Q.obj L) b hLb hvan
  refine isFiniteType_over_of_isFiniteType_over_associatedModule B S hS V (𝒦.homology b) ?_
  refine DCAG.SheafOfModules.Intrinsic.isFiniteType_of_iso ?_ hftL
  exact (DerivedCategory.homologyFunctorFactors _ b).app L ≪≫ hLhom b ≪≫
    (associatedModuleOverIso B S hS V).app (𝒦.homology b)

omit [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))] hZar in
/-- Let `𝒦` be a complex of `𝒪_S`-modules and `V` an open of `S` with `ε_V^*(𝒦|_V)`
`m`-pseudo-coherent.  If `m ≤ b` and `H^j(𝒦)|_V = 0` for `j > b`, then `𝒦|_V` is
`b`-pseudo-coherent. -/
private theorem isPseudoCoherentComplexFrom_over_of_sliceEtaleClause (V : S.Opens)
    (𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ) (m b : ℤ) (hmb : m ≤ b)
    (hét : SliceEtaleClause B S hS V (S.zariskiRingedSite.restrictComplex 𝒦 V) m)
    (hvanish : ∀ j : ℤ, b < j → IsZero ((𝒦.homology j).over V)) :
    (S.zariskiRingedSite.over V).IsPseudoCoherentComplexFrom
      (S.zariskiRingedSite.restrictComplex 𝒦 V) b :=
  RingedSite.isPseudoCoherentComplexFrom_of_isFiniteType_homology
    (X := S.zariskiRingedSite.over V) (K := S.zariskiRingedSite.restrictComplex 𝒦 V) b
    (fun j hj ↦ IsZero.of_iso (hvanish j hj) (restrictComplexHomologyIso S V 𝒦 j))
    (DCAG.SheafOfModules.Intrinsic.isFiniteType_of_iso (restrictComplexHomologyIso S V 𝒦 b).symm
      (isFiniteType_homology_over_of_sliceEtaleClause B S hS V 𝒦 m b hmb hét hvanish))

omit [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))] in
/-- Let `P ⟶ 𝒦|_W ⟶ 𝒞|_W` be part of a distinguished triangle with `P` strictly perfect, and let
`W'` be an open of `W`.  If `ε_{W'}^*(𝒦|_{W'})` is `m`-pseudo-coherent, then so is
`ε_{W'}^*(𝒞|_{W'})`. -/
private theorem sliceEtaleClause_of_distinguished {W W' : S.Opens} (h : W' ⟶ W)
    (𝒦 𝒞 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ) (m : ℤ)
    {P : CochainComplex (SheafOfModules.{u} (S.ringCatSheaf.over W)) ℤ}
    (hP : IsStrictlyPerfect (S.ringCatSheaf.over W) P)
    {C : DerivedCategory (SheafOfModules.{u} (S.ringCatSheaf.over W))}
    {α : DerivedCategory.Q.obj P ⟶
      DerivedCategory.Q.obj (S.zariskiRingedSite.restrictComplex 𝒦 W)}
    {β : DerivedCategory.Q.obj (S.zariskiRingedSite.restrictComplex 𝒦 W) ⟶ C}
    {γ : C ⟶ (DerivedCategory.Q.obj P)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk α β γ ∈ distinguishedTriangles)
    (eC : DerivedCategory.Q.obj (S.zariskiRingedSite.restrictComplex 𝒞 W) ≅ C)
    (hét : SliceEtaleClause B S hS W' (S.zariskiRingedSite.restrictComplex 𝒦 W') m) :
    SliceEtaleClause B S hS W' (S.zariskiRingedSite.restrictComplex 𝒞 W') m := by
  set R := SheafOfModules.overMap.{u} S.ringCatSheaf h
  set G := sliceAssociatedModule B S hS W'
  have : PreservesFiniteLimits R :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits h
  have : PreservesFiniteColimits R :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits h
  have : R.Additive := Functor.additive_of_preserves_binary_products R
  have e (𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ) :=
    DerivedCategory.Q.mapIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      ((DCAG.SheafOfModules.overFunctorMapComplexIso.{u} S.ringCatSheaf h).app 𝒦))
  refine RingedSite.isPseudoCoherentFrom_of_iso _ m
    (RingedSite.isPseudoCoherentFrom_of_distinguished_one _ m _
      (G.mapDerivedCategory.map_distinguished _ (R.mapDerivedCategory.map_distinguished _ hT))
        (RingedSite.isPseudoCoherentFrom_of_iso _ (m + 1)
          (RingedSite.isPseudoCoherentFrom_Q_of_isStrictlyPerfect
            ((smallEtaleRingedSite B S hS).over ((opensToSmallEtale B S hS).obj W')) _
            (isStrictlyPerfect_sliceAssociatedModule B S hS W'
              (SheafOfModules.isStrictlyPerfect_overMap S.ringCatSheaf h hP)) (m + 1))
          (mapDerivedCategoryIso G (mapDerivedCategoryIso R (Iso.refl _))).symm)
        (RingedSite.isPseudoCoherentFrom_of_iso _ m hét
          ((mapDerivedCategoryIso G (mapDerivedCategoryIso R (Iso.refl _))).symm ≪≫
            e 𝒦))) ?_
  exact (e 𝒞).symm ≪≫ mapDerivedCategoryIso G (mapDerivedCategoryIso R eC)

omit [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)] in
/-- Every object of the derived category of modules on an open `W` is represented by the restriction
of a complex of `𝒪_S`-modules. -/
private theorem exists_restrictComplex_iso (W : S.Opens)
    (C : DerivedCategory (SheafOfModules.{u} (S.ringCatSheaf.over W))) :
    ∃ 𝒞 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ,
      Nonempty (DerivedCategory.Q.obj (S.zariskiRingedSite.restrictComplex 𝒞 W) ≅ C) :=
  ⟨opensExtendComplex S W (DerivedCategory.Q.objPreimage C),
    ⟨DerivedCategory.Q.mapIso (opensExtendComplexIso S W _) ≪≫
      DerivedCategory.Q.objObjPreimageIso C⟩⟩

omit [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))] in
/-- Let `𝒦` be a complex of `𝒪_S`-modules and `V` an open of `S` with `ε_W^*(𝒦|_W)`
`m`-pseudo-coherent for all opens `W ≤ V`.  If `H^j(𝒦)|_V = 0` for `j > m + k`, then `𝒦|_V` is
`m`-pseudo-coherent. -/
public theorem isPseudoCoherentFrom_over_of_gap (k : ℕ) :
    ∀ (m : ℤ) (V : S.Opens) (𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ),
      (∀ W : S.Opens, W ≤ V →
        SliceEtaleClause B S hS W (S.zariskiRingedSite.restrictComplex 𝒦 W) m) →
      (∀ j : ℤ, m + (k : ℤ) < j → IsZero ((𝒦.homology j).over V)) →
      (S.zariskiRingedSite.over V).IsPseudoCoherentFrom
        (DerivedCategory.Q.obj (S.zariskiRingedSite.restrictComplex 𝒦 V)) m := by
  induction k with
  | zero =>
    intro m V 𝒦 hét hvan
    exact ⟨_, isPseudoCoherentComplexFrom_over_of_sliceEtaleClause B S hS V 𝒦 m m le_rfl
      (hét V le_rfl) fun j hj ↦ hvan j (by push_cast; lia), ⟨Iso.refl _⟩⟩
  | succ k ih =>
    intro m V 𝒦 hét hvan
    refine RingedSite.isPseudoCoherentFrom_over_restrictComplex_of_locally
      S.zariskiRingedSite 𝒦 m V _
      ((RingedSite.isPseudoCoherentComplexFrom_over_iff
        S.zariskiRingedSite 𝒦 (m + (k : ℤ) + 1) V).1
        (isPseudoCoherentComplexFrom_over_of_sliceEtaleClause B S hS V 𝒦 m (m + (k : ℤ) + 1)
          (by lia) (hét V le_rfl) fun j hj ↦ hvan j (by push_cast; lia))) ?_
    rintro W g ⟨P, hP, α, hαiso, hαepi⟩
    obtain ⟨C, β, γ, hT⟩ := distinguished_cocone_triangle (DerivedCategory.Q.map α)
    obtain ⟨𝒞, ⟨eC⟩⟩ := exists_restrictComplex_iso S W C
    refine RingedSite.isPseudoCoherentFrom_of_distinguished_two
      (S.zariskiRingedSite.over W) m _ hT
      (RingedSite.isPseudoCoherentFrom_Q_of_isStrictlyPerfect
        (S.zariskiRingedSite.over W) P hP m) ?_
    refine RingedSite.isPseudoCoherentFrom_of_iso _ m (ih m W 𝒞 (fun W' hW' ↦
      sliceEtaleClause_of_distinguished B S hS (homOfLE hW') 𝒦 𝒞 m hP hT eC
        (hét W' (hW'.trans (leOfHom g)))) fun j hj ↦ ?_) eC.symm
    refine ((DerivedCategory.isLE_iff _ _).1
      (DerivedCategory.triangle_obj₃_isLE_of_approximation _ hT
      (m + (k : ℤ) + 1)
      (fun j hj ↦ (DerivedCategory.isIso_homologyFunctor_map_Q_map_iff α j).2 (hαiso j hj))
      ((DerivedCategory.epi_homologyFunctor_map_Q_map_iff α (m + (k : ℤ) + 1)).2 hαepi))
      j (by lia)).of_iso ?_
    exact (restrictComplexHomologyIso S W 𝒞 j).symm ≪≫ ((DerivedCategory.homologyFunctorFactors
      (SheafOfModules.{u} (S.ringCatSheaf.over W)) j).app _).symm ≪≫
        (DerivedCategory.homologyFunctor (SheafOfModules.{u} (S.ringCatSheaf.over W)) j).mapIso eC

/-! ### Eliminating the induction variable -/

omit hZar in
/-- Let `𝒦` be a complex that represents an object `E` of `D(𝒪_S)`.  If `ε^*E` is
`m`-pseudo-coherent, then so is `ε_W^*(𝒦|_W)` for every open `W` of `S`. -/
public theorem sliceEtaleClause_of_isPseudoCoherentFromSmallEtale
    (E : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS).IsPseudoCoherentFrom
      ((associatedModuleOfSheaf B S hS).mapDerivedCategory.obj E) m)
    (𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ)
    (eK : DerivedCategory.Q.obj 𝒦 ≅ E) (W : S.Opens) :
    SliceEtaleClause B S hS W (S.zariskiRingedSite.restrictComplex 𝒦 W) m := by
  have : PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
      ((opensToSmallEtale B S hS).obj W)) :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits _
  have : PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
      ((opensToSmallEtale B S hS).obj W)) :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits _
  refine RingedSite.isPseudoCoherentFrom_of_iso _ m
    (RingedSite.isPseudoCoherentFrom_derivedRestriction
      (smallEtaleRingedSite B S hS)
      ((associatedModuleOfSheaf B S hS).mapDerivedCategory.obj E) m hE
      ((opensToSmallEtale B S hS).obj W)) ?_
  refine (DerivedCategory.Q.mapIso
    ((associatedModuleOverComplexIso B S hS W).app 𝒦)) ≪≫ ?_
  exact mapDerivedCategoryIso (SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
      ((opensToSmallEtale B S hS).obj W))
    (mapDerivedCategoryIso (associatedModuleOfSheaf B S hS) eK)

/-- Let `𝒦` be a complex that represents an object `E` of `D(𝒪_S)` with `ε^*E` `m`-pseudo-coherent.
If the cohomology of `E` vanishes on an open `V` in degrees above `b`, then `𝒦|_V` is
`m`-pseudo-coherent. -/
private theorem isPseudoCoherentFrom_over_of_isZero_homology
    (E : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS).IsPseudoCoherentFrom
      ((associatedModuleOfSheaf B S hS).mapDerivedCategory.obj E) m)
    (𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ)
    (eK : DerivedCategory.Q.obj 𝒦 ≅ E) (V : S.Opens) (b : ℤ)
    (hb : ∀ j : ℤ, b < j → IsZero ((((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} S.ringCatSheaf) j).obj E)).over V)) :
    (S.zariskiRingedSite.over V).IsPseudoCoherentFrom
      (DerivedCategory.Q.obj (S.zariskiRingedSite.restrictComplex 𝒦 V)) m := by
  refine isPseudoCoherentFrom_over_of_gap B S hS (b - m).toNat m V 𝒦 (fun W _ ↦
    sliceEtaleClause_of_isPseudoCoherentFromSmallEtale B S hS E m hE 𝒦 eK W) fun j hj ↦ ?_
  have := Int.self_le_toNat (b - m)
  exact (hb j (by lia)).of_iso ((SheafOfModules.overFunctor.{u} S.ringCatSheaf V).mapIso
    (((DerivedCategory.homologyFunctorFactors
      (SheafOfModules.{u} S.ringCatSheaf) j).app 𝒦).symm ≪≫
        (DerivedCategory.homologyFunctor (SheafOfModules.{u} S.ringCatSheaf) j).mapIso eK))

/-- If `ε^*E` is `m`-pseudo-coherent, then so is `E`, for any derived categories of modules on the
slices of the two sites. -/
public theorem isPseudoCoherentFromZariski_of_slices
    (E : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS).IsPseudoCoherentFrom
      ((associatedModuleOfSheaf B S hS).mapDerivedCategory.obj E) m) :
    @RingedSite.IsPseudoCoherentFrom.{_, _, _, u, d} S.zariskiRingedSite
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      (inferInstance : HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)) E m := by
  classical
  obtain ⟨𝒦, eK⟩ : Σ' 𝒦 : CochainComplex (SheafOfModules.{u} S.ringCatSheaf) ℤ,
      DerivedCategory.Q.obj 𝒦 ≅ E :=
    ⟨DerivedCategory.Q.objPreimage E, DerivedCategory.Q.objObjPreimageIso E⟩
  refine @RingedSite.isPseudoCoherentFrom_of_locally.{_, _, _, d, dz}
    S.zariskiRingedSite inferInstance inferInstance (fun openSet ↦ hZar openSet) inferInstance
    inferInstance (inferInstance : HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf))
    E m fun U ↦ ?_
  refine ⟨(Sieve.ofObjects
    (Subtype.val : {V : S.Opens // ∃ b : ℤ, ∀ j : ℤ, b < j →
      IsZero ((((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} S.ringCatSheaf) j).obj E)).over V)} → S.Opens) U).arrows, ?_, ?_⟩
  · rw [Sieve.generate_sieve]
    exact boundedOpens_mem_grothendieckTopology B S hS E m hE U
  · intro V f hf
    obtain ⟨⟨V', b, hb⟩, ⟨c⟩⟩ := (Sieve.mem_ofObjects_iff _ f).mp hf
    refine RingedSite.isPseudoCoherentFrom_of_iso _ m
      (isPseudoCoherentFrom_over_of_isZero_homology B S hS E m hE 𝒦 eK V b fun j hj ↦
        DCAG.SheafOfModules.isZero_over_of_hom _ c (hb j hj)) ?_
    exact (mapDerivedCategoryIso (SheafOfModules.overFunctor.{u} S.ringCatSheaf V) eK).symm

end Descent

/-! ### Pseudo-coherence on the small Zariski and small étale sites -/

section Main

variable [HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))]

/-- A derived category of `𝒪_S`-modules, as one of modules on the small Zariski ringed site of `S`.
-/
local instance hasDerivedCategory_zariskiRingedSite :
    HasDerivedCategory.{d}
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O)) :=
  inferInstanceAs (HasDerivedCategory.{d} (SheafOfModules.{u} S.ringCatSheaf))

/-- Let `E` be an object of `D(𝒪_S)`.  If `ε^*E` is `m`-pseudo-coherent on the small étale site of
`S`, then `E` is `m`-pseudo-coherent. -/
@[stacks 08HE "(2) ⇒ (1)"]
public theorem isPseudoCoherentFromZariski_of_isPseudoCoherentFromSmallEtale
    (E : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf)) (m : ℤ) :
    IsPseudoCoherentFromSmallEtale B S hS E m → IsPseudoCoherentFromZariski S E m := by
  intro hE
  have hZar : ∀ W : S.Opens, HasDerivedCategory (SheafOfModules.{u} (S.ringCatSheaf.over W)) :=
    fun _ ↦ HasDerivedCategory.standard _
  have hEt : ∀ T : SmallEtale B S hS,
      HasDerivedCategory (SheafOfModules.{u} ((structureSheaf B S hS).over T)) :=
    fun _ ↦ HasDerivedCategory.standard _
  exact isPseudoCoherentFromZariski_of_slices B S hS E m hE

/-- An object `E` of `D(𝒪_S)` is `m`-pseudo-coherent if and only if `ε^*E` is `m`-pseudo-coherent on
the small étale site of `S`. -/
@[stacks 08HE]
public theorem isPseudoCoherentFromZariski_iff
    (E : DerivedCategory (SheafOfModules.{u} S.ringCatSheaf)) (m : ℤ) :
    IsPseudoCoherentFromZariski S E m ↔ IsPseudoCoherentFromSmallEtale B S hS E m :=
  ⟨isPseudoCoherentFromSmallEtale_of_isPseudoCoherentFromZariski B S hS E m,
    isPseudoCoherentFromZariski_of_isPseudoCoherentFromSmallEtale B S hS E m⟩

end Main

end AlgebraicGeometry.SmallEtale
