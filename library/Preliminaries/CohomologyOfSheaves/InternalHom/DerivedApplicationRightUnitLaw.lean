/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationRightUnitLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.Categories.Monoidal.RigidJointlyFaithful
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectCoevaluation
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomRepresentation
public import Preliminaries.CohomologyOnSites.DerivedTensor.TotalComplexNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingRightUnitLaw
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationPerfect
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex

/-!
# The right unit law of the evaluation morphism

Let `(X, O_X)` be a ringed space and let `M` be an object of `D(O_X)`. The isomorphism
`M ≅ RSheafHom(O_X, M)` tensored with `O_X` and followed by the evaluation
`RSheafHom(O_X, M) ⊗^L O_X ⟶ M` is the right unitor of `D(O_X)`.

## Main definitions

* `DCAG.SheafOfModules.derivedRightUnitorHom`: the right unitor `K ⊗^L O_X ⟶ K` of `D(O_X)`.

## Main results

* `DCAG.SheafOfModules.homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso`: the currying
  isomorphism at `O_X` is induced by the right unitor.
* `DCAG.SheafOfModules.derivedStructureSheafHomIso_inv_whiskerRight_comp_derivedSheafHomCounit`: the
  statement above.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FVB](https://stacks.math.columbia.edu/tag/0FVB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
  Opposite AlgebraicGeometry DCAG.Cohomology.ModuleSections

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance_reducible] CategoryTheory.sheafCompose
  DCAG.SheafOfModules.Tensor.ringSheaf

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] DCAG.SheafOfModules.monoidalSpace'
  DCAG.SheafOfModules.symmetricSpace' DCAG.SheafOfModules.monoidalPreadditiveSpace'
  DCAG.SheafOfModules.monoidalClosedSpace'

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.monoidalPreadditiveSheafTensor SheafOfModules.symmetricCategorySheafTensor
  SheafOfModules.monoidalClosedSheafTensor

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryModUL
  DCAG.SheafOfModules.monoidalClosedModUL DCAG.SheafOfModules.monoidalPreadditiveModUL
  DCAG.SheafOfModules.symmetricCategoryModUL

variable [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

attribute [local instance 10000] CochainComplex.symmetricCategory

/-- The tensor product of complexes of modules on a ringed space. -/
local instance (priority := 100000) monoidalCategoryStructComplexesRU :
    MonoidalCategoryStruct (DerivedMonoidal.Complexes Rc) := inferInstance

/-! ### The right unitor -/

/-- The right unitor `K ⊗^L O_X ⟶ K` of `D(O_X)`. -/
def derivedRightUnitorHom (K : DerivedCategory (StructureSheafModules Rc)) :
    ((derivedTensor Rc).obj K).obj (RingedSite.derivedStructureSheaf (ringedSite Rc)) ⟶ K :=
  letI := derivedMonoidalStructure Rc
  (ρ_ K).hom

/-- The comparison `Q(A) ⊗^L O_X ⟶ Q(Tot(A ⊗ O_X[0]))`, where only `O_X[0]` has to be K-flat. -/
def unitComparisonRightHom (A : CochainComplex (StructureSheafModules Rc) ℤ)
    (hO : IsKFlat Rc (RingedSite.structureSheafComplex (ringedSite Rc))) :
    ((derivedTensor Rc).obj (DerivedCategory.Q.obj A)).obj
        (RingedSite.derivedStructureSheaf (ringedSite Rc)) ⟶
      DerivedCategory.Q.obj
        (((Tensor.tensorComplex (ringedSite Rc).O).obj A).obj
          (RingedSite.structureSheafComplex (ringedSite Rc))) :=
  ((canonicalDerivedTensorProduct (ringedSite Rc)).comparisonRight A
    (RingedSite.structureSheafComplex (ringedSite Rc)) hO).hom

/-- For a K-flat complex `A`, the comparison `unitComparisonRightHom` is the comparison of two
K-flat complexes. -/
theorem unitComparisonRightHom_eq (A : CochainComplex (StructureSheafModules Rc) ℤ)
    (hA : IsKFlat Rc A)
    (hO : IsKFlat Rc (RingedSite.structureSheafComplex (ringedSite Rc))) :
    unitComparisonRightHom Rc A hO =
      ((derivedTensorAsSiteDatum Rc).comparison A (𝟙_ (DerivedMonoidal.Complexes Rc)) hA
        (DerivedMonoidal.kFlat_tensorUnit_complexes Rc)).hom :=
  congrArg Iso.hom ((derivedTensorAsSiteDatum Rc).comparisonRight_eq_comparison
    A (𝟙_ (DerivedMonoidal.Complexes Rc)) hA (DerivedMonoidal.kFlat_tensorUnit_complexes Rc))

/-- On a K-flat complex `A`, the right unitor of `D(O_X)` is the comparison
`Q(A) ⊗^L O_X ⟶ Q(Tot(A ⊗ O_X[0]))` followed by the right unitor of complexes. -/
theorem derivedRightUnitorHom_eq_comparison (A : CochainComplex (StructureSheafModules Rc) ℤ)
    (hA : IsKFlat Rc A)
    (hO : IsKFlat Rc (RingedSite.structureSheafComplex (ringedSite Rc))) :
    derivedRightUnitorHom Rc (DerivedCategory.Q.obj A) =
      unitComparisonRightHom Rc A hO ≫
        DerivedCategory.Q.map
          (RingedSite.structureSheafComplexTensorRightIso (ringedSite Rc) A).hom :=
  letI : MonoidalCategory (DerivedCategory (StructureSheafModules Rc)) :=
    DerivedMonoidal.derivedMonoidal Rc
  reseat_rightUnitor_comp_of_unitality (derivedTensorMonoidalIso Rc)
    (DerivedMonoidal.canonicalUnitIso Rc)
    (DerivedCategory.Q.map
      (RingedSite.structureSheafComplexTensorRightIso (ringedSite Rc) A).hom)
    ((congrArg (fun v ↦ (reseatIso (derivedTensorMonoidalIso Rc)
            (DerivedCategory.Q.obj A)
            (DerivedCategory.Q.obj (𝟙_ (DerivedMonoidal.Complexes Rc)))).hom ≫ v)
          (unitComparisonRightHom_eq Rc A hA hO)).trans
      (DerivedMonoidal.reseatIso_comp_comparison Rc (derivedTensorAsSiteDatum Rc)
        A (𝟙_ (DerivedMonoidal.Complexes Rc)) hA
        (DerivedMonoidal.kFlat_tensorUnit_complexes Rc)))
    (CochainComplex.KFlatMonoidal.rightUnitor_derivedTensorIso (DerivedMonoidal.Mod Rc)
      (DerivedMonoidal.exists_kFlat_resolution Rc) hA)

/-! ### The right unitor and currying on complexes -/

/-- The isomorphism between `RSheafHom(QA ⊗^L O_X, QI)` and the internal Hom complex of
`Tot(A ⊗ O_X[0])` and `I`, for K-injective `I`, in terms of the two comparisons. -/
theorem tensorHomRepresentativeIso_unit_inv_right
    (A I : CochainComplex (StructureSheafModules Rc) ℤ)
    (hO : IsKFlat Rc (RingedSite.structureSheafComplex (ringedSite Rc))) [I.IsKInjective] :
    (RingedSite.tensorHomRepresentativeIso (ringedSite Rc) A
        (RingedSite.structureSheafComplex (ringedSite Rc)) I hO).inv =
      (RingedSite.derivedSheafHomComparison (ringedSite Rc)
          (((Tensor.tensorComplex (ringedSite Rc).O).obj A).obj
            (RingedSite.structureSheafComplex (ringedSite Rc))) I).inv ≫
        ((derivedSheafHom Rc).map (unitComparisonRightHom Rc A hO).op).app
          (DerivedCategory.Q.obj I) :=
  rfl

/-- Under the comparisons with internal Hom complexes, the right unitor of complexes induces the
morphism on `RSheafHom` that the right unitor of `D(O_X)` induces. -/
theorem derivedSheafHomComparison_comp_homMap_unitCollapse_right
    (A I : CochainComplex (StructureSheafModules Rc) ℤ) (hA : IsKFlat Rc A)
    (hO : IsKFlat Rc (RingedSite.structureSheafComplex (ringedSite Rc))) [I.IsKInjective] :
    (RingedSite.derivedSheafHomComparison (ringedSite Rc) A I).hom ≫
        DerivedCategory.Q.map (RingedSite.homMap (ringedSite Rc)
            (RingedSite.structureSheafComplexTensorRightIso (ringedSite Rc) A).hom (𝟙 I)) ≫
          (RingedSite.tensorHomRepresentativeIso (ringedSite Rc) A
            (RingedSite.structureSheafComplex (ringedSite Rc)) I hO).inv =
      ((derivedSheafHom Rc).map (derivedRightUnitorHom Rc (DerivedCategory.Q.obj A)).op).app
        (DerivedCategory.Q.obj I) := by
  have hnat := RingedSite.derivedSheafHomComparison_naturality (ringedSite Rc)
    (RingedSite.structureSheafComplexTensorRightIso (ringedSite Rc) A).hom (𝟙 I)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  rw [← Category.assoc, ← hnat, tensorHomRepresentativeIso_unit_inv_right]
  refine (paste_cancel _ _ _).trans ?_
  refine (map_op_app_comp _ _ _ _).trans ?_
  exact congrArg (fun v ↦ ((derivedSheafHom Rc).map (Opposite.op v)).app
    (DerivedCategory.Q.obj I)) (derivedRightUnitorHom_eq_comparison Rc A hA hO).symm

/-- Let `A` be K-flat and `I` K-injective. The inverse of `RSheafHom(O_X, QI) ≅ QI` inside
`RSheafHom(QA, -)`, followed by the currying isomorphism, is induced by the right unitor of `QA`. -/
theorem homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso_model
    (A I : CochainComplex (StructureSheafModules Rc) ℤ) (hA : IsKFlat Rc A)
    (hO : IsKFlat Rc (RingedSite.structureSheafComplex (ringedSite Rc))) [I.IsKInjective] :
    ((derivedSheafHom Rc).obj (op (DerivedCategory.Q.obj A))).map
          (RingedSite.derivedStructureSheafHomIso (ringedSite Rc)
            (DerivedCategory.Q.obj I)).inv ≫
        (derivedCurryIso Rc (DerivedCategory.Q.obj A)
          (RingedSite.derivedStructureSheaf (ringedSite Rc))
            (DerivedCategory.Q.obj I)).hom =
      ((derivedSheafHom Rc).map (derivedRightUnitorHom Rc (DerivedCategory.Q.obj A)).op).app
        (DerivedCategory.Q.obj I) :=
  DCAG.Cohomology.DualityDescent.leg_of_inv_comp
    (RingedSite.derivedSheafHomComparison (ringedSite Rc) A I) _ _
    (RingedSite.tensorHomRepresentativeIso (ringedSite Rc) A
      (RingedSite.structureSheafComplex (ringedSite Rc)) I hO)
    (RingedSite.homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso' (ringedSite Rc)
      A I hO)
    (derivedSheafHomComparison_comp_homMap_unitCollapse_right Rc A I hA hO)

/-! ### The right unitor and currying in `D(O_X)` -/

/-- The morphism `k ⊗ 1` of derived tensor products with `O_X` is the one induced by `k`. -/
theorem derivedTensorMap_unit_right
    {K K' : DerivedCategory (StructureSheafModules Rc)} (k : K ⟶ K') :
    derivedTensorMap Rc k (𝟙 (RingedSite.derivedStructureSheaf (ringedSite Rc))) =
      ((derivedTensor Rc).map k).app (RingedSite.derivedStructureSheaf (ringedSite Rc)) :=
  RingedSite.derivedTensorMap_id_right (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) k _

/-- The right unitor of `D(O_X)` is natural. -/
theorem derivedRightUnitorHom_naturality
    {A A' : DerivedCategory (StructureSheafModules Rc)} (a : A' ⟶ A) :
    ((derivedTensor Rc).map a).app (RingedSite.derivedStructureSheaf (ringedSite Rc)) ≫
        derivedRightUnitorHom Rc A =
      derivedRightUnitorHom Rc A' ≫ a :=
  letI := derivedMonoidalStructure Rc
  MonoidalCategory.rightUnitor_naturality a

/-- The morphism on `RSheafHom` induced by the right unitor is natural in both variables. -/
private lemma rhs_naturality_right
    {A A' M M' : DerivedCategory (StructureSheafModules Rc)} (a : A' ⟶ A) (m : M ⟶ M') :
    ((derivedSheafHom Rc).map (derivedRightUnitorHom Rc A).op).app M ≫
        derivedSheafHomMap Rc
          (((derivedTensor Rc).map a).app
            (RingedSite.derivedStructureSheaf (ringedSite Rc))) m =
      derivedSheafHomMap Rc a m ≫
        ((derivedSheafHom Rc).map (derivedRightUnitorHom Rc A').op).app M' :=
  hom_bifunctor_paste (derivedSheafHom Rc) (derivedRightUnitorHom Rc A)
    (((derivedTensor Rc).map a).app (RingedSite.derivedStructureSheaf (ringedSite Rc))) a
    (derivedRightUnitorHom Rc A') m (derivedRightUnitorHom_naturality Rc a)

omit [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)] in
/-- The isomorphism `RSheafHom(A, RSheafHom(O_X, M)) ≅ RSheafHom(A, M)` is natural in `A` and
`M`. -/
private lemma source_naturality_right
    {A A' M M' : DerivedCategory (StructureSheafModules Rc)} (a : A' ⟶ A) (m : M ⟶ M') :
    derivedSheafHomMap Rc a
          (((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).map m) ≫
        (((derivedSheafHom Rc).obj (op A')).mapIso
          (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M')).hom =
      (((derivedSheafHom Rc).obj (op A)).mapIso
          (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M)).hom ≫
        derivedSheafHomMap Rc a m :=
  DCAG.Cohomology.DualityDescent.bifunctor_target_naturality (derivedSheafHom Rc) a m _ _ _
    (RingedSite.derivedStructureSheafHomIso_naturality (ringedSite Rc) m)

/-- The currying isomorphism `RSheafHom(A, RSheafHom(O_X, M)) ≅ RSheafHom(A ⊗^L O_X, M)` is natural
in `A` and `M`. -/
private lemma curry_naturality_right
    {A A' M M' : DerivedCategory (StructureSheafModules Rc)} (a : A' ⟶ A) (m : M ⟶ M') :
    derivedSheafHomMap Rc a
          (((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).map m) ≫
        (derivedCurryIso Rc A' (RingedSite.derivedStructureSheaf (ringedSite Rc)) M').hom =
      (derivedCurryIso Rc A (RingedSite.derivedStructureSheaf (ringedSite Rc)) M).hom ≫
        derivedSheafHomMap Rc
          (((derivedTensor Rc).map a).app
            (RingedSite.derivedStructureSheaf (ringedSite Rc))) m :=
  (congrArg
        (fun v ↦ derivedSheafHomMap Rc a v ≫
          (derivedCurryIso Rc A' (RingedSite.derivedStructureSheaf (ringedSite Rc)) M').hom)
        (derivedSheafHomMap_unit_left Rc m).symm).trans
    ((derivedCurryIso_natural Rc a
          (𝟙 (RingedSite.derivedStructureSheaf (ringedSite Rc))) m).trans
      (congrArg
        (fun v ↦
          (derivedCurryIso Rc A (RingedSite.derivedStructureSheaf (ringedSite Rc)) M).hom ≫
            derivedSheafHomMap Rc v m)
        (derivedTensorMap_unit_right Rc a)))

/-- The description of the currying isomorphism at `O_X` for objects represented by a K-flat and a
K-injective complex. -/
private lemma right_unit_law_of_models
    (A M : DerivedCategory (StructureSheafModules Rc))
    (L I : CochainComplex (StructureSheafModules Rc) ℤ) (hL : IsKFlat Rc L)
    (hO : IsKFlat Rc (RingedSite.structureSheafComplex (ringedSite Rc)))
    [I.IsKInjective] (e : DerivedCategory.Q.obj L ≅ A)
    (f : DerivedCategory.Q.obj I ≅ M) :
    ((derivedSheafHom Rc).obj (op A)).map
          (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv ≫
        (derivedCurryIso Rc A (RingedSite.derivedStructureSheaf (ringedSite Rc)) M).hom =
      ((derivedSheafHom Rc).map (derivedRightUnitorHom Rc A).op).app M := by
  have hmap : ∀ {A A' B B' : DerivedCategory (StructureSheafModules Rc)} (a : A' ⟶ A) (b : B ⟶ B'),
      IsIso a → IsIso b → IsIso (derivedSheafHomMap Rc a b) := fun a b _ _ ↦ by
    change IsIso (((derivedSheafHom Rc).map a.op).app _ ≫ ((derivedSheafHom Rc).obj (op _)).map b)
    infer_instance
  have := hmap (((derivedTensor Rc).map e.hom).app
    (RingedSite.derivedStructureSheaf (ringedSite Rc))) f.inv inferInstance inferInstance
  refine (cancel_mono (derivedSheafHomMap Rc
    (((derivedTensor Rc).map e.hom).app
      (RingedSite.derivedStructureSheaf (ringedSite Rc))) f.inv)).1 ?_
  refine Eq.trans (transport_leg _ _ (derivedSheafHomMap Rc e.hom f.inv)
    (derivedSheafHomMap Rc e.hom
      (((derivedSheafHom Rc).obj
        (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).map f.inv)) _ _ _
    (source_naturality_right Rc e.hom f.inv)
    (curry_naturality_right Rc e.hom f.inv)) ?_
  refine Eq.trans (congrArg (fun v ↦ derivedSheafHomMap Rc e.hom f.inv ≫ v)
    (homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso_model Rc L I hL hO)) ?_
  exact (rhs_naturality_right Rc e.hom f.inv).symm

/-- For objects `A` and `M` of `D(O_X)`, the inverse of `RSheafHom(O_X, M) ≅ M` inside
`RSheafHom(A, -)`, followed by the currying isomorphism, is the morphism
`RSheafHom(A, M) ⟶ RSheafHom(A ⊗^L O_X, M)` induced by the right unitor. -/
theorem homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso
    (A M : DerivedCategory (StructureSheafModules Rc)) :
    ((derivedSheafHom Rc).obj (op A)).map
          (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv ≫
        (derivedCurryIso Rc A (RingedSite.derivedStructureSheaf (ringedSite Rc)) M).hom =
      ((derivedSheafHom Rc).map (derivedRightUnitorHom Rc A).op).app M :=
  haveI : (RingedSite.kInjectiveModel (ringedSite Rc) M).IsKInjective :=
    RingedSite.isKInjective_kInjectiveModel (ringedSite Rc) M
  right_unit_law_of_models Rc A M (RingedSite.kFlatModel (ringedSite Rc) A)
    (RingedSite.kInjectiveModel (ringedSite Rc) M)
    (RingedSite.isKFlat_kFlatModel (ringedSite Rc) A)
    (isKFlat_single_unit (ringedSite Rc).O)
    (RingedSite.kFlatModelIso (ringedSite Rc) A)
    (RingedSite.kInjectiveModelIso (ringedSite Rc) M)

/-! ### The right unit law -/

omit [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive] in
/-- The bijection between `H⁰(X, RSheafHom(L, M))` and the morphisms `L ⟶ M` is natural in `M`. -/
private lemma globalSectionsEquiv_naturality_target'
    (L : DerivedCategory (StructureSheafModules Rc))
    {M M' : DerivedCategory (StructureSheafModules Rc)} (φ : M ⟶ M')
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj
        (((derivedSheafHom Rc).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv Rc L M'
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections (ringedSite Rc)).map
            (((derivedSheafHom Rc).obj (op L)).map φ)) x) =
      derivedSheafHomGlobalSectionsEquiv Rc L M x ≫ φ :=
  RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality_target (ringedSite Rc) L φ x

omit [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive] in
/-- The bijection between `H⁰(X, RSheafHom(L, M))` and the morphisms `L ⟶ M` is natural in `L`. -/
private lemma globalSectionsEquiv_naturality_source'
    {L L' : DerivedCategory (StructureSheafModules Rc)}
    (M : DerivedCategory (StructureSheafModules Rc)) (u : L' ⟶ L)
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj
        (((derivedSheafHom Rc).obj (op L)).obj M)) : Type u)) :
    derivedSheafHomGlobalSectionsEquiv Rc L' M
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections (ringedSite Rc)).map
            (((derivedSheafHom Rc).map u.op).app M)) x) =
      u ≫ derivedSheafHomGlobalSectionsEquiv Rc L M x :=
  RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality_source (ringedSite Rc) M u x

/-- The description of the currying isomorphism at `O_X` on a class in `H⁰(X, RSheafHom(A, M))`. -/
theorem homologyMap_homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso
    (A M : DerivedCategory (StructureSheafModules Rc))
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj
        (((derivedSheafHom Rc).obj (op A)).obj M)) : Type u)) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections (ringedSite Rc)).map
          (((derivedSheafHom Rc).map (derivedRightUnitorHom Rc A).op).app M)) x =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections (ringedSite Rc)).map
          (derivedCurryIso Rc A (RingedSite.derivedStructureSheaf (ringedSite Rc)) M).hom)
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections (ringedSite Rc)).map
            (((derivedSheafHom Rc).obj (op A)).map
              (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv)) x) := by
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp,
    homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso]

/-- Let `w ∈ H⁰(X, RSheafHom(M, M))` give the endomorphism `g` of `M`. The morphism
`M ⟶ RSheafHom(O_X, M)` given by `g` and `M ≅ RSheafHom(O_X, M)`, tensored with `O_X` and followed
by the evaluation, is the right unitor followed by `g`. -/
theorem derivedSheafHomCounit_right_unit_law_apply
    (M : DerivedCategory (StructureSheafModules Rc))
    (w : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj
        (((derivedSheafHom Rc).obj (op M)).obj M)) : Type u)) :
    ((derivedTensor Rc).map
            (derivedSheafHomGlobalSectionsEquiv Rc M
              (((derivedSheafHom Rc).obj
                (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).obj M)
              ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
                ((derivedModuleGlobalSections (ringedSite Rc)).map
                  (((derivedSheafHom Rc).obj (op M)).map
                    (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv))
                w))).app (RingedSite.derivedStructureSheaf (ringedSite Rc)) ≫
        derivedSheafHomCounit Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) M =
      derivedRightUnitorHom Rc M ≫ derivedSheafHomGlobalSectionsEquiv Rc M M w := by
  rw [derivedTensor_map_app_comp_derivedSheafHomCounit, derivedSheafHomTensorEquiv_globalSections,
    ← homologyMap_homMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso]
  exact globalSectionsEquiv_naturality_source' Rc M (derivedRightUnitorHom Rc M) w

/-- The isomorphism `M ≅ RSheafHom(O_X, M)` tensored with `O_X` and followed by the evaluation is
the right unitor of `D(O_X)`. -/
theorem derivedStructureSheafHomIso_inv_whiskerRight_comp_derivedSheafHomCounit
    (M : DerivedCategory (StructureSheafModules Rc)) :
    ((derivedTensor Rc).map
          (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv).app
        (RingedSite.derivedStructureSheaf (ringedSite Rc)) ≫
      derivedSheafHomCounit Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) M =
    derivedRightUnitorHom Rc M := by
  have hw : derivedSheafHomGlobalSectionsEquiv Rc M M
      ((derivedSheafHomGlobalSectionsEquiv Rc M M).symm (𝟙 M)) = 𝟙 M :=
    (derivedSheafHomGlobalSectionsEquiv Rc M M).apply_symm_apply (𝟙 M)
  have htgt := globalSectionsEquiv_naturality_target' Rc M
    (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv
    ((derivedSheafHomGlobalSectionsEquiv Rc M M).symm (𝟙 M))
  rw [hw, Category.id_comp] at htgt
  refine Eq.trans (congrArg (fun v ↦ ((derivedTensor Rc).map v).app
      (RingedSite.derivedStructureSheaf (ringedSite Rc)) ≫
    derivedSheafHomCounit Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) M)
      htgt.symm) ?_
  refine Eq.trans (derivedSheafHomCounit_right_unit_law_apply Rc M
    ((derivedSheafHomGlobalSectionsEquiv Rc M M).symm (𝟙 M))) ?_
  rw [hw, Category.comp_id]

end DCAG.SheafOfModules

end
