/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedApplicationUnitLaw.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCurryingOnARingedSpace
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.StructureSheafModulesMonoidal
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingUnitLaw
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DualityDescentDiagrams
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalNaturality
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.CohomologyOnSites.Perfect.DualityPairing

/-!
# The unit law of the evaluation morphism

Let `(X, O_X)` be a ringed space and let `K` and `M` be objects of `D(O_X)`. A morphism
`y : O_X ⟶ RSheafHom(K, M)` gives a morphism `K ⟶ M` by `Hom(O_X, RSheafHom(K, M)) = H⁰(X,
RSheafHom(K, M)) = Hom(K, M)`. The morphism `y` tensored with `K` and followed by the evaluation
`RSheafHom(K, M) ⊗^L K ⟶ M` is the left unitor followed by it.

## Main definitions

* `DCAG.SheafOfModules.derivedLeftUnitorHom`: the left unitor `O_X ⊗^L K ⟶ K` of `D(O_X)`.

## Main results

* `DCAG.SheafOfModules.derivedStructureSheafHomIso_inv_comp_derivedCurryIso`: the currying
  isomorphism at `O_X` is induced by the left unitor.
* `DCAG.SheafOfModules.derivedTensor_map_app_comp_derivedSheafHomCounit`: the bijection between
  morphisms `A ⟶ RSheafHom(K, M)` and `A ⊗^L K ⟶ M` is the tensor product with `K` followed by the
  evaluation.
* `DCAG.SheafOfModules.derivedSheafHomCounit_unit_law`: the statement above.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08J9](https://stacks.math.columbia.edu/tag/08J9)
* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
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

/-- The tensor product of modules on a ringed space. -/
@[instance_reducible]
local instance monoidalCategoryModUL :
    MonoidalCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) :=
  SheafOfModules.monoidalCategorySheafTensor (J := Opens.grothendieckTopology X) Rc

/-- The category of modules on a ringed space is monoidal closed. -/
@[instance_reducible]
local instance monoidalClosedModUL : MonoidalClosed (DerivedMonoidal.Mod Rc) :=
  SheafOfModules.monoidalClosedSheafTensor (J := Opens.grothendieckTopology X) Rc

/-- The tensor product of modules on a ringed space is additive in both variables. -/
local instance monoidalPreadditiveModUL :
    MonoidalPreadditive (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) :=
  SheafOfModules.monoidalPreadditiveSheafTensor (J := Opens.grothendieckTopology X) Rc

/-- The tensor product of modules on a ringed space is symmetric. -/
local instance symmetricCategoryModUL :
    SymmetricCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) :=
  SheafOfModules.symmetricCategorySheafTensor (J := Opens.grothendieckTopology X) Rc

variable [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

attribute [local instance 10000] CochainComplex.symmetricCategory

/-- The tensor product of complexes of modules on a ringed space. -/
local instance (priority := 100000) monoidalCategoryStructComplexesUL :
    MonoidalCategoryStruct (DerivedMonoidal.Complexes Rc) := inferInstance

/-! ### The left unitor -/

/-- The left unitor `O_X ⊗^L K ⟶ K` of `D(O_X)`. -/
def derivedLeftUnitorHom (K : DerivedCategory (StructureSheafModules Rc)) :
    ((derivedTensor Rc).obj (RingedSite.derivedStructureSheaf (ringedSite Rc))).obj K ⟶ K :=
  letI := derivedMonoidalStructure Rc
  (λ_ K).hom

/-- The comparison `O_X ⊗^L Q(L) ⟶ Q(Tot(O_X[0] ⊗ L))` for a K-flat complex `L`. -/
def unitComparisonHom (L : CochainComplex (StructureSheafModules Rc) ℤ) (hL : IsKFlat Rc L) :
    ((derivedTensor Rc).obj (RingedSite.derivedStructureSheaf (ringedSite Rc))).obj
        (DerivedCategory.Q.obj L) ⟶
      DerivedCategory.Q.obj
        (((Tensor.tensorComplex (ringedSite Rc).O).obj
          (RingedSite.structureSheafComplex (ringedSite Rc))).obj L) :=
  ((canonicalDerivedTensorProduct (ringedSite Rc)).comparisonRight
    (RingedSite.structureSheafComplex (ringedSite Rc)) L hL).hom

/-- The comparison `unitComparisonHom` is the comparison of the K-flat complexes `O_X[0]` and
`L`. -/
theorem unitComparisonHom_eq (L : CochainComplex (StructureSheafModules Rc) ℤ)
    (hL : IsKFlat Rc L) :
    unitComparisonHom Rc L hL =
      ((derivedTensorAsSiteDatum Rc).comparison
          (𝟙_ (CochainComplex (StructureSheafModules Rc) ℤ)) L
        (DerivedMonoidal.kFlat_tensorUnit_complexes Rc) hL).hom :=
  congrArg Iso.hom ((derivedTensorAsSiteDatum Rc).comparisonRight_eq_comparison
    (𝟙_ (CochainComplex (StructureSheafModules Rc) ℤ)) L
    (DerivedMonoidal.kFlat_tensorUnit_complexes Rc) hL)

/-- On a K-flat complex `L`, the left unitor of `D(O_X)` is the comparison
`O_X ⊗^L Q(L) ⟶ Q(Tot(O_X[0] ⊗ L))` followed by the left unitor of complexes. -/
theorem derivedLeftUnitorHom_eq_comparison
    (L : CochainComplex (StructureSheafModules Rc) ℤ) (hL : IsKFlat Rc L) :
    derivedLeftUnitorHom Rc (DerivedCategory.Q.obj L) =
      unitComparisonHom Rc L hL ≫
        DerivedCategory.Q.map
          (RingedSite.structureSheafComplexTensorLeftIso (ringedSite Rc) L).hom :=
  letI : MonoidalCategory (DerivedCategory (StructureSheafModules Rc)) :=
    DerivedMonoidal.derivedMonoidal Rc
  reseat_leftUnitor_comp_of_unitality (derivedTensorMonoidalIso Rc)
    (DerivedMonoidal.canonicalUnitIso Rc)
    (DerivedCategory.Q.map
      (RingedSite.structureSheafComplexTensorLeftIso (ringedSite Rc) L).hom)
    ((congrArg (fun v ↦ (reseatIso (derivedTensorMonoidalIso Rc)
            (DerivedCategory.Q.obj (𝟙_ (CochainComplex (StructureSheafModules Rc) ℤ)))
            (DerivedCategory.Q.obj L)).hom ≫ v)
          (unitComparisonHom_eq Rc L hL)).trans
      (DerivedMonoidal.reseatIso_comp_comparison Rc (derivedTensorAsSiteDatum Rc)
        (𝟙_ (CochainComplex (StructureSheafModules Rc) ℤ)) L
        (DerivedMonoidal.kFlat_tensorUnit_complexes Rc) hL))
    (CochainComplex.KFlatMonoidal.leftUnitor_derivedTensorIso (StructureSheafModules Rc)
      (DerivedMonoidal.exists_kFlat_resolution Rc) hL)

/-! ### Diagrams -/

/-- A bifunctor contravariant in the first variable respects composition in it. -/
lemma map_op_app_comp {D E : Type*} [Category D] [Category E]
    (F : Dᵒᵖ ⥤ E ⥤ E) {a b c : D} (x : b ⟶ a) (y : c ⟶ b) (M : E) :
    (F.map x.op).app M ≫ (F.map y.op).app M = (F.map (y ≫ x).op).app M := by
  rw [← NatTrans.comp_app, ← F.map_comp, ← op_comp]

/-- An isomorphism cancels between two morphisms. -/
lemma paste_cancel {D : Type*} [Category D] {a b c e : D}
    (p : a ⟶ b) (i : b ≅ c) (r : b ⟶ e) :
    (p ≫ i.hom) ≫ i.inv ≫ r = p ≫ r := by
  rw [Category.assoc, Iso.hom_inv_id_assoc]

/-! ### The left unitor and currying on complexes -/

/-- The isomorphism between `RSheafHom(O_X ⊗^L QL, QI)` and the internal Hom complex of
`Tot(O_X[0] ⊗ L)` and `I`, for K-flat `L` and K-injective `I`, in terms of the two comparisons. -/
theorem tensorHomRepresentativeIso_unit_inv
    (L I : CochainComplex (StructureSheafModules Rc) ℤ) (hL : IsKFlat Rc L)
    [I.IsKInjective] :
    (RingedSite.tensorHomRepresentativeIso (ringedSite Rc)
        (RingedSite.structureSheafComplex (ringedSite Rc)) L I hL).inv =
      (RingedSite.derivedSheafHomComparison (ringedSite Rc)
          (((Tensor.tensorComplex (ringedSite Rc).O).obj
            (RingedSite.structureSheafComplex (ringedSite Rc))).obj L) I).inv ≫
        ((derivedSheafHom Rc).map (unitComparisonHom Rc L hL).op).app
          (DerivedCategory.Q.obj I) :=
  rfl

/-- Under the comparisons with internal Hom complexes, the left unitor of complexes induces the
morphism on `RSheafHom` that the left unitor of `D(O_X)` induces. -/
theorem derivedSheafHomComparison_comp_homMap_unitCollapse
    (L I : CochainComplex (StructureSheafModules Rc) ℤ) (hL : IsKFlat Rc L)
    [I.IsKInjective] :
    (RingedSite.derivedSheafHomComparison (ringedSite Rc) L I).hom ≫
        DerivedCategory.Q.map (RingedSite.homMap (ringedSite Rc)
            (RingedSite.structureSheafComplexTensorLeftIso (ringedSite Rc) L).hom (𝟙 I)) ≫
          (RingedSite.tensorHomRepresentativeIso (ringedSite Rc)
            (RingedSite.structureSheafComplex (ringedSite Rc)) L I hL).inv =
      ((derivedSheafHom Rc).map (derivedLeftUnitorHom Rc (DerivedCategory.Q.obj L)).op).app
        (DerivedCategory.Q.obj I) := by
  have hnat := RingedSite.derivedSheafHomComparison_naturality (ringedSite Rc)
    (RingedSite.structureSheafComplexTensorLeftIso (ringedSite Rc) L).hom (𝟙 I)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  rw [← Category.assoc, ← hnat, tensorHomRepresentativeIso_unit_inv]
  refine (paste_cancel _ _ _).trans ?_
  refine (map_op_app_comp _ _ _ _).trans ?_
  exact congrArg (fun v ↦ ((derivedSheafHom Rc).map (Opposite.op v)).app
    (DerivedCategory.Q.obj I)) (derivedLeftUnitorHom_eq_comparison Rc L hL).symm

/-- Let `L` be K-flat and `I` K-injective. The inverse of
`RSheafHom(O_X, RSheafHom(QL, QI)) ≅ RSheafHom(QL, QI)` followed by the currying isomorphism is
induced by the left unitor of `QL`. -/
theorem derivedStructureSheafHomIso_inv_comp_derivedCurryIso_model
    (L I : CochainComplex (StructureSheafModules Rc) ℤ) (hL : IsKFlat Rc L)
    [I.IsKInjective] :
    (RingedSite.derivedStructureSheafHomIso (ringedSite Rc)
          (((derivedSheafHom Rc).obj (op (DerivedCategory.Q.obj L))).obj
            (DerivedCategory.Q.obj I))).inv ≫
        (derivedCurryIso Rc (RingedSite.derivedStructureSheaf (ringedSite Rc))
          (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj I)).hom =
      ((derivedSheafHom Rc).map (derivedLeftUnitorHom Rc (DerivedCategory.Q.obj L)).op).app
        (DerivedCategory.Q.obj I) :=
  DCAG.Cohomology.DualityDescent.inv_comp_eq_of_transport _ _
    (RingedSite.derivedSheafHomComparison (ringedSite Rc) L I) _ _
    (RingedSite.tensorHomRepresentativeIso (ringedSite Rc)
      (RingedSite.structureSheafComplex (ringedSite Rc)) L I hL)
    (RingedSite.derivedStructureSheafHomIso_naturality (ringedSite Rc)
      (RingedSite.derivedSheafHomComparison (ringedSite Rc) L I).inv)
    (RingedSite.derivedStructureSheafHomIso_inv_comp_derivedCurryIso' (ringedSite Rc) L I hL)
    (derivedSheafHomComparison_comp_homMap_unitCollapse Rc L I hL)

/-! ### The left unitor and currying in `D(O_X)` -/

/-- Isomorphisms in both variables induce an isomorphism of `RSheafHom`. -/
instance isIsoDerivedSheafHomMapUL
    {A A' B B' : DerivedCategory (StructureSheafModules Rc)}
    (a : A' ⟶ A) (b : B ⟶ B') [IsIso a] [IsIso b] :
    IsIso (derivedSheafHomMap Rc a b) := by
  change IsIso (((derivedSheafHom Rc).map a.op).app B ≫
    ((derivedSheafHom Rc).obj (op A')).map b)
  infer_instance

omit [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)] in
/-- The morphism of `RSheafHom(O_X, -)` with the identity in the source is the one induced by the
target. -/
theorem derivedSheafHomMap_unit_left
    {A B : DerivedCategory (StructureSheafModules Rc)} (ψ : A ⟶ B) :
    derivedSheafHomMap Rc (𝟙 (RingedSite.derivedStructureSheaf (ringedSite Rc))) ψ =
      ((derivedSheafHom Rc).obj
        (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).map ψ :=
  RingedSite.derivedSheafHomMap_id_left (ringedSite Rc) (derivedInternalHom Rc) _ ψ

/-- The morphism `1 ⊗ k` of derived tensor products with `O_X` is the one induced by `k`. -/
theorem derivedTensorMap_unit_left
    {K K' : DerivedCategory (StructureSheafModules Rc)} (k : K' ⟶ K) :
    derivedTensorMap Rc (𝟙 (RingedSite.derivedStructureSheaf (ringedSite Rc))) k =
      ((derivedTensor Rc).obj (RingedSite.derivedStructureSheaf (ringedSite Rc))).map k :=
  RingedSite.derivedTensorMap_id_left (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) _ k

/-- The left unitor of `D(O_X)` is natural. -/
theorem derivedLeftUnitorHom_naturality
    {K K' : DerivedCategory (StructureSheafModules Rc)} (k : K' ⟶ K) :
    ((derivedTensor Rc).obj (RingedSite.derivedStructureSheaf (ringedSite Rc))).map k ≫
        derivedLeftUnitorHom Rc K =
      derivedLeftUnitorHom Rc K' ≫ k :=
  letI := derivedMonoidalStructure Rc
  MonoidalCategory.leftUnitor_naturality k

/-- A commutative square in the first variable of a bifunctor, which is contravariant in it, and a
morphism in the second variable give a commutative square. -/
lemma hom_bifunctor_paste {D : Type*} [Category D] (F : Dᵒᵖ ⥤ D ⥤ D)
    {A P Q R M M' : D} (p : P ⟶ A) (q : Q ⟶ P) (s : R ⟶ A) (r : Q ⟶ R) (m : M ⟶ M')
    (h : q ≫ p = r ≫ s) :
    (F.map p.op).app M ≫ (F.map q.op).app M ≫ (F.obj (op Q)).map m =
      ((F.map s.op).app M ≫ (F.obj (op R)).map m) ≫ (F.map r.op).app M' := by
  rw [← Category.assoc, map_op_app_comp, h, ← map_op_app_comp, Category.assoc, Category.assoc,
    (F.map r.op).naturality m]

/-- The morphism on `RSheafHom` induced by the left unitor is natural in both variables. -/
private lemma rhs_naturality
    {K K' M M' : DerivedCategory (StructureSheafModules Rc)} (k : K' ⟶ K) (m : M ⟶ M') :
    ((derivedSheafHom Rc).map (derivedLeftUnitorHom Rc K).op).app M ≫
        derivedSheafHomMap Rc
          (((derivedTensor Rc).obj
            (RingedSite.derivedStructureSheaf (ringedSite Rc))).map k) m =
      derivedSheafHomMap Rc k m ≫
        ((derivedSheafHom Rc).map (derivedLeftUnitorHom Rc K').op).app M' :=
  hom_bifunctor_paste (derivedSheafHom Rc) (derivedLeftUnitorHom Rc K)
    (((derivedTensor Rc).obj (RingedSite.derivedStructureSheaf (ringedSite Rc))).map k) k
    (derivedLeftUnitorHom Rc K') m (derivedLeftUnitorHom_naturality Rc k)

/-- The currying isomorphism `RSheafHom(O_X, RSheafHom(K, M)) ≅ RSheafHom(O_X ⊗^L K, M)` is natural
in `K` and `M`. -/
private lemma curry_naturality
    {K K' M M' : DerivedCategory (StructureSheafModules Rc)} (k : K' ⟶ K) (m : M ⟶ M') :
    ((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).map
          (derivedSheafHomMap Rc k m) ≫
        (derivedCurryIso Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) K' M').hom =
      (derivedCurryIso Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) K M).hom ≫
        derivedSheafHomMap Rc
          (((derivedTensor Rc).obj
            (RingedSite.derivedStructureSheaf (ringedSite Rc))).map k) m :=
  (congrArg
        (fun v ↦ v ≫
          (derivedCurryIso Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) K' M').hom)
        (derivedSheafHomMap_unit_left Rc (derivedSheafHomMap Rc k m)).symm).trans
    ((derivedCurryIso_natural Rc (𝟙 (RingedSite.derivedStructureSheaf (ringedSite Rc))) k
          m).trans
      (congrArg
        (fun v ↦
          (derivedCurryIso Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) K M).hom ≫
            derivedSheafHomMap Rc v m)
        (derivedTensorMap_unit_left Rc k)))

/-- The inverse of an isomorphism followed by a morphism is compatible with commutative squares for
both. -/
lemma transport_leg {D : Type*} [Category D] {FH FH' H H' T T' : D}
    (A : FH ≅ H) (A' : FH' ≅ H') (ψ : H ⟶ H') (w : FH ⟶ FH')
    (q : FH ⟶ T) (q' : FH' ⟶ T') (χ : T ⟶ T')
    (hnat : w ≫ A'.hom = A.hom ≫ ψ)
    (hq : w ≫ q' = q ≫ χ) :
    (A.inv ≫ q) ≫ χ = ψ ≫ A'.inv ≫ q' := by
  have hAw : A.inv ≫ w = ψ ≫ A'.inv := by
    rw [← Iso.eq_comp_inv] at hnat
    rw [hnat, Category.assoc, Iso.inv_hom_id_assoc]
  rw [Category.assoc, ← hq, ← Category.assoc, hAw, Category.assoc]

/-- The description of the currying isomorphism at `O_X` for objects represented by a K-flat and a
K-injective complex. -/
private lemma unit_law_of_models
    (K M : DerivedCategory (StructureSheafModules Rc))
    (L I : CochainComplex (StructureSheafModules Rc) ℤ) (hL : IsKFlat Rc L)
    [I.IsKInjective] (e : DerivedCategory.Q.obj L ≅ K)
    (f : DerivedCategory.Q.obj I ≅ M) :
    (RingedSite.derivedStructureSheafHomIso (ringedSite Rc)
          (((derivedSheafHom Rc).obj (op K)).obj M)).inv ≫
        (derivedCurryIso Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) K M).hom =
      ((derivedSheafHom Rc).map (derivedLeftUnitorHom Rc K).op).app M := by
  refine (cancel_mono (derivedSheafHomMap Rc
    (((derivedTensor Rc).obj
      (RingedSite.derivedStructureSheaf (ringedSite Rc))).map e.hom) f.inv)).1 ?_
  refine Eq.trans (transport_leg _ _ (derivedSheafHomMap Rc e.hom f.inv)
    (((derivedSheafHom Rc).obj
      (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).map
        (derivedSheafHomMap Rc e.hom f.inv)) _ _ _
    (RingedSite.derivedStructureSheafHomIso_naturality (ringedSite Rc)
      (derivedSheafHomMap Rc e.hom f.inv))
    (curry_naturality Rc e.hom f.inv)) ?_
  refine Eq.trans (congrArg (fun v ↦ derivedSheafHomMap Rc e.hom f.inv ≫ v)
    (derivedStructureSheafHomIso_inv_comp_derivedCurryIso_model Rc L I hL)) ?_
  exact (rhs_naturality Rc e.hom f.inv).symm

/-- For objects `K` and `M` of `D(O_X)`, the inverse of
`RSheafHom(O_X, RSheafHom(K, M)) ≅ RSheafHom(K, M)` followed by the currying isomorphism is the
morphism `RSheafHom(K, M) ⟶ RSheafHom(O_X ⊗^L K, M)` induced by the left unitor. -/
theorem derivedStructureSheafHomIso_inv_comp_derivedCurryIso
    (K M : DerivedCategory (StructureSheafModules Rc)) :
    (RingedSite.derivedStructureSheafHomIso (ringedSite Rc)
          (((derivedSheafHom Rc).obj (op K)).obj M)).inv ≫
        (derivedCurryIso Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) K M).hom =
      ((derivedSheafHom Rc).map (derivedLeftUnitorHom Rc K).op).app M :=
  haveI : (RingedSite.kInjectiveModel (ringedSite Rc) M).IsKInjective :=
    RingedSite.isKInjective_kInjectiveModel (ringedSite Rc) M
  unit_law_of_models Rc K M (RingedSite.kFlatModel (ringedSite Rc) K)
    (RingedSite.kInjectiveModel (ringedSite Rc) M)
    (RingedSite.isKFlat_kFlatModel (ringedSite Rc) K)
    (RingedSite.kFlatModelIso (ringedSite Rc) K)
    (RingedSite.kInjectiveModelIso (ringedSite Rc) M)

/-! ### The unit law -/

omit [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive] in
/-- The bijection between `H⁰(X, Z)` and the morphisms `O_X ⟶ Z` is given by `Z ≅ RSheafHom(O_X, Z)`
and the bijection for `RSheafHom(O_X, Z)`. -/
theorem derivedStructureSheafGlobalSectionsEquiv_apply
    (Z : DerivedCategory (StructureSheafModules Rc))
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj Z) : Type u)) :
    RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc) Z x =
      derivedSheafHomGlobalSectionsEquiv Rc
        (RingedSite.derivedStructureSheaf (ringedSite Rc)) Z
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections (ringedSite Rc)).map
            (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) Z).inv) x) :=
  rfl

/-- The evaluation morphism corresponds to the identity of `RSheafHom(K, M)`. -/
theorem derivedSheafHomCounit_eq (K M : DerivedCategory (StructureSheafModules Rc)) :
    derivedSheafHomCounit Rc K M =
      derivedSheafHomTensorEquiv Rc (((derivedSheafHom Rc).obj (op K)).obj M) K M
        (𝟙 (((derivedSheafHom Rc).obj (op K)).obj M)) :=
  rfl

/-- For `y : A ⟶ RSheafHom(K, M)`, the tensor product of `y` with `K` followed by the evaluation is
the morphism `A ⊗^L K ⟶ M` that corresponds to `y`. -/
theorem derivedTensor_map_app_comp_derivedSheafHomCounit
    (A K M : DerivedCategory (StructureSheafModules Rc))
    (y : A ⟶ ((derivedSheafHom Rc).obj (op K)).obj M) :
    ((derivedTensor Rc).map y).app K ≫ derivedSheafHomCounit Rc K M =
      derivedSheafHomTensorEquiv Rc A K M y := by
  rw [derivedSheafHomCounit_eq, derivedSheafHomTensorEquiv_eq, derivedSheafHomTensorEquiv_eq,
    RingedSite.derivedCurryHomEquiv_apply (ringedSite Rc) A K M y,
    RingedSite.derivedSheafHomCounit_eq]

/-- The description of the currying isomorphism at `O_X` on a class in `H⁰(X, RSheafHom(K, M))`. -/
theorem homologyMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso
    (K M : DerivedCategory (StructureSheafModules Rc))
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj
        (((derivedSheafHom Rc).obj (op K)).obj M)) : Type u)) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections (ringedSite Rc)).map
          (((derivedSheafHom Rc).map (derivedLeftUnitorHom Rc K).op).app M)) x =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections (ringedSite Rc)).map
          (derivedCurryIso Rc (RingedSite.derivedStructureSheaf (ringedSite Rc)) K M).hom)
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections (ringedSite Rc)).map
            (RingedSite.derivedStructureSheafHomIso (ringedSite Rc)
              (((derivedSheafHom Rc).obj (op K)).obj M)).inv) x) := by
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp,
    derivedStructureSheafHomIso_inv_comp_derivedCurryIso]

/-- Let `x ∈ H⁰(X, RSheafHom(K, M))`. The morphism `O_X ⟶ RSheafHom(K, M)` of `x`, tensored with `K`
and followed by the evaluation, is the left unitor followed by the morphism `K ⟶ M` of `x`. -/
theorem derivedSheafHomCounit_unit_law_apply
    (K M : DerivedCategory (StructureSheafModules Rc))
    (x : ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      ((derivedModuleGlobalSections (ringedSite Rc)).obj
        (((derivedSheafHom Rc).obj (op K)).obj M)) : Type u)) :
    ((derivedTensor Rc).map (RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc)
            (((derivedSheafHom Rc).obj (op K)).obj M) x)).app K ≫
        derivedSheafHomCounit Rc K M =
      derivedLeftUnitorHom Rc K ≫ derivedSheafHomGlobalSectionsEquiv Rc K M x := by
  rw [derivedTensor_map_app_comp_derivedSheafHomCounit,
    derivedStructureSheafGlobalSectionsEquiv_apply,
    derivedSheafHomTensorEquiv_globalSections,
    ← homologyMap_derivedStructureSheafHomIso_inv_comp_derivedCurryIso]
  exact RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality_source
    (ringedSite Rc) M (derivedLeftUnitorHom Rc K) x

/-- Let `y : O_X ⟶ RSheafHom(K, M)`. The tensor product of `y` with `K` followed by the evaluation
is the left unitor followed by the morphism `K ⟶ M` that corresponds to `y` by
`H⁰(X, RSheafHom(K, M))`. -/
theorem derivedSheafHomCounit_unit_law
    (K M : DerivedCategory (StructureSheafModules Rc))
    (y : RingedSite.derivedStructureSheaf (ringedSite Rc) ⟶
      ((derivedSheafHom Rc).obj (op K)).obj M) :
    ((derivedTensor Rc).map y).app K ≫ derivedSheafHomCounit Rc K M =
      derivedLeftUnitorHom Rc K ≫
        derivedSheafHomGlobalSectionsEquiv Rc K M
          ((RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc)
            (((derivedSheafHom Rc).obj (op K)).obj M)).symm y) := by
  obtain ⟨x, rfl⟩ : ∃ x, RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc)
      (((derivedSheafHom Rc).obj (op K)).obj M) x = y :=
    ⟨_, (RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc)
      (((derivedSheafHom Rc).obj (op K)).obj M)).apply_symm_apply y⟩
  rw [AddEquiv.symm_apply_apply]
  exact derivedSheafHomCounit_unit_law_apply Rc K M x

section Monoidal

attribute [local instance] derivedMonoidalStructure

/-- The unit law in the monoidal category `D(O_X)`. For `y : 𝟙_ ⟶ RSheafHom(K, M)`, the composite
`y ▷ K ≫ ε` is the left unitor followed by the morphism `K ⟶ M` that corresponds to `y`. -/
theorem derivedSheafHomCounit_unit_law_monoidal'
    (K M : DerivedCategory (StructureSheafModules Rc)) :
    ∀ y : 𝟙_ (DerivedCategory (StructureSheafModules Rc)) ⟶
        ((derivedSheafHom Rc).obj (op K)).obj M,
      y ▷ K ≫ derivedSheafHomCounit Rc K M =
        (λ_ K).hom ≫ RingedSite.derivedSheafHomGlobalSectionsEquiv (ringedSite Rc) K M
          ((RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc)
            (((derivedSheafHom Rc).obj (op K)).obj M)).symm y) :=
  fun y ↦ derivedSheafHomCounit_unit_law Rc K M y

end Monoidal

end DCAG.SheafOfModules

end
