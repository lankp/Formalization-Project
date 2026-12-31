/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPullbackComparisonCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import Preliminaries.Categories.Shift.CommShiftOfConjugation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaSnd
public import Preliminaries.Categories.Shift.RestrictFullyFaithfulCommShift
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorCommShift
public import Preliminaries.CohomologyOnSites.DerivedTensor.ComparisonCommShift
public import Preliminaries.DerivedCategories.KGroup.Ring
public import Preliminaries.DerivedCategories.KGroup.LiftBifunctorFlip

/-!
# The map from `Lf^* K ⊗ a(𝒪_Y)` to `a(K)` for algebraic spaces

Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated algebraic spaces and `a` the right
adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. The derived tensor products, the derived pullback and
the derived direct image restrict to `D_QCoh`, and give the map `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)`. It is
natural in `K` and commutes with the shift.

## Main definitions

* `AlgebraicGeometry.Space.quasicoherentDerivedTensor`: the derived tensor product of `D_QCoh(𝒪_X)`.
* `AlgebraicGeometry.Space.quasicoherentDerivedPullbackTensorComparison`: the map
  `Lf^*(K ⊗ L) ⟶ Lf^* K ⊗ Lf^* L` on `D_QCoh`.
* `AlgebraicGeometry.Space.quasicoherentPullbackComparisonData`: these functors and maps together.
* `AlgebraicGeometry.Space.quasicoherentDerivedTensorRightUnitor`: the isomorphism `K ⊗ 𝒪_X ≅ K` on
  `D_QCoh`.
* `AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullbackTensor`: the map
  `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)`.
* `AlgebraicGeometry.Space.quasicoherentDerivedCompareWithPullback`: the map `Lf^* K ⊗ a(𝒪_Y) ⟶
  a(K)`.

## References

* [Stacks Project, Tag 0E5P](https://stacks.math.columbia.edu/tag/0E5P)
* [Stacks Project, Tag 0E55](https://stacks.math.columbia.edu/tag/0E55)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 08F5](https://stacks.math.columbia.edu/tag/08F5)
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated.K0
open scoped CategoryTheory.Prod

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- The derived tensor product of `D_QCoh(𝒪_X)`. -/
def quasicoherentDerivedTensor (X : AlgebraicSpaces B S hS) :
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
        QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
  liftBifunctor (QcohDerived B S hS X) (smallEtaleDerivedTensor B S hS X)
    (fun K L hK hL => qcohDerived_smallEtaleDerivedTensor X K L hK hL)

variable {X Y : AlgebraicSpaces B S hS}

/-- The map `Lf^*(K₂ ⊗ K₁) ⟶ Lf^* K₂ ⊗ Lf^* K₁` on `D_QCoh`, natural in `(K₁, K₂)`. -/
def quasicoherentDerivedPullbackTensorComparison (f : X ⟶ Y) :
    (CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj (quasicoherentDerivedTensor B S hS Y)) ⋙
        quasicoherentDerivedModulePullback f ⟶
      (quasicoherentDerivedModulePullback f).prod (quasicoherentDerivedModulePullback f) ⋙
        (CategoryTheory.Prod.swap _ _ ⋙
          Functor.uncurry.obj (quasicoherentDerivedTensor B S hS X)) where
  app K := ObjectProperty.homMk ((smallEtaleDerivedPullbackTensorIso f).hom.app (K.2.obj, K.1.obj))
  naturality {K K'} g := by
    ext
    exact (smallEtaleDerivedPullbackTensorIso f).hom.naturality
      ((g.2.hom, g.1.hom) : ((K.2.obj, K.1.obj) : _ × _) ⟶ (K'.2.obj, K'.1.obj))

/-- The derived tensor products of `D_QCoh`, the adjunction `Lf^* ⊣ Rf_*` and the comparison of
`Lf^*` with the tensor products, for a quasi-compact quasi-separated morphism `f`. -/
abbrev quasicoherentPullbackComparisonData (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    PullbackComparisonData B S hS f where
  isQuasiCompact := hfqc
  isQuasiSeparated := hfqs
  tensorX := quasicoherentDerivedTensor B S hS X
  tensorY := quasicoherentDerivedTensor B S hS Y
  pullback := quasicoherentDerivedModulePullback f
  pushforward := quasicoherentDerivedPushforward B S hS f hfqc hfqs
  adj := quasicoherentDerivedModuleAdjunction B S hS f hfqc hfqs
  tensorPullbackComparison := quasicoherentDerivedPullbackTensorComparison f

/-! ### Compatibility of the data with the shift -/

attribute [local instance 5000] SheafOfModules.instAbelian

/-- The functor `- ⊗ T` on `D_QCoh(𝒪_X)` commutes with the shift. -/
instance quasicoherentDerivedTensorFlipObjCommShift (X : AlgebraicSpaces B S hS)
    (T : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    ((quasicoherentDerivedTensor B S hS X).flip.obj T).CommShift ℤ :=
  liftBifunctorCommShiftLeft (QcohDerived B S hS X) (smallEtaleDerivedTensor B S hS X)
    (fun K L hK hL => qcohDerived_smallEtaleDerivedTensor X K L hK hL)
    (smallEtaleDerivedTensorProduct B S hS X).commShift_left T

/-- The natural transformation `- ⊗ T ⟶ - ⊗ T'` of a morphism `T ⟶ T'` commutes with the shift. -/
instance quasicoherentDerivedTensor_flip_map_commShift (X : AlgebraicSpaces B S hS)
    {T T' : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2} (g : T ⟶ T') :
    NatTrans.CommShift ((quasicoherentDerivedTensor B S hS X).flip.map g) ℤ :=
  liftBifunctor_flip_map_commShift (QcohDerived B S hS X) (smallEtaleDerivedTensor B S hS X)
    (fun K L hK hL => qcohDerived_smallEtaleDerivedTensor X K L hK hL)
    (smallEtaleDerivedTensorProduct B S hS X).commShift_left
    (fun g => (smallEtaleDerivedTensorProduct B S hS X).commShift₂.commShift_flip_map g) g

/-- The inclusion of `D_QCoh(𝒪_Y)` followed by `Lf^*` commutes with the shift. -/
instance ιCompSmallEtaleDerivedModulePullbackCommShift (f : X ⟶ Y) :
    ((QcohDerived B S hS Y).ι ⋙ smallEtaleDerivedModulePullback B S hS f).CommShift ℤ :=
  @Functor.CommShift.comp _ _ _ _ _ _ _ _ ℤ _ _ _ _ inferInstance
    (instCommShiftSmallEtaleDerivedModulePullback B S hS f)

/-- The functor `Lf^*` on `D_QCoh` commutes with the shift. -/
instance commShiftQuasicoherentDerivedModulePullback (f : X ⟶ Y) :
    (quasicoherentDerivedModulePullback f).CommShift ℤ :=
  @Functor.CommShift.ofComp _ _ _ _ _ _ _ _ _ (quasicoherentDerivedModulePullbackCompιIso f) _ _
    ℤ _ _ _ _ inferInstance (ιCompSmallEtaleDerivedModulePullbackCommShift f)

/-- The adjunction `Lf^* ⊣ Rf_*` on `D_QCoh` commutes with the shift. -/
instance quasicoherentDerivedModuleAdjunction_commShift (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    (quasicoherentDerivedModuleAdjunction B S hS f hfqc hfqs).CommShift ℤ :=
  Adjunction.commShift_restrictFullyFaithful_of_adjunction
    (smallEtaleDerivedModuleAdjunction B S hS f)
    (ObjectProperty.fullyFaithfulι (QcohDerived B S hS Y))
    (ObjectProperty.fullyFaithfulι (QcohDerived B S hS X))
    (quasicoherentDerivedModulePullbackCompιIso f).symm
    (quasicoherentDerivedPushforwardCompιIso B S hS f hfqc hfqs).symm ℤ
    (hiCs := (inferInstance : (QcohDerived B S hS Y).ι.CommShift ℤ))
    (hiDs := (inferInstance : (QcohDerived B S hS X).ι.CommShift ℤ))
    (hLs := commShiftQuasicoherentDerivedModulePullback f)
    (hRs := commShift_quasicoherentDerivedPushforward B S hS f hfqc hfqs)
    (hL's := instCommShiftSmallEtaleDerivedModulePullback B S hS f)
    (hR's := derivedModulePushforward_commShift B S hS f)
    (hadj := smallEtaleDerivedModuleAdjunction_commShift B S hS f)
    (h1 := @NatTrans.CommShift.of_iso_inv _ _ _ _ _ _
      (quasicoherentDerivedModulePullbackCompιIso f) ℤ _ _ _
      (@Functor.CommShift.comp _ _ _ _ _ _ _ _ ℤ _ _ _ _
        (commShiftQuasicoherentDerivedModulePullback f) inferInstance)
      (ιCompSmallEtaleDerivedModulePullbackCommShift f)
      (@Functor.CommShift.ofComp_compatibility _ _ _ _ _ _ _ _ _
        (quasicoherentDerivedModulePullbackCompιIso f) _ _ ℤ _ _ _ _ inferInstance
          (ιCompSmallEtaleDerivedModulePullbackCommShift f)))
    (h2 := @NatTrans.CommShift.of_iso_inv _ _ _ _ _ _
      (quasicoherentDerivedPushforwardCompιIso B S hS f hfqc hfqs) ℤ _ _ _ _ _
        (Functor.CommShift.ofComp_compatibility _ _))

/-! ### The projection formula on `D_QCoh` -/

/-- The map of the projection formula on `D_QCoh` is the map `K ⊗ Rf_* E ⟶ Rf_*(Lf^* K ⊗ E)` in the
derived category of modules. -/
theorem quasicoherentPullbackComparisonData_projectionFormulaMap_hom (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    ((quasicoherentPullbackComparisonData f hfqc hfqs).projectionFormulaMap E K).hom =
      smallEtaleProjectionFormulaMapSnd f K.obj E.obj := by
  refine (ι_map_quasicoherentDerivedModuleAdjunction_homEquiv B S hS f hfqc hfqs _ _ _).trans ?_
  have h2 := ι_map_quasicoherentDerivedModuleAdjunction_counit_app B S hS f hfqc hfqs E
  change (smallEtaleDerivedModuleAdjunction B S hS f).homEquiv _ _
      ((smallEtaleDerivedPullbackTensorIso f).hom.app (K.obj, _) ≫
        ((smallEtaleDerivedTensor B S hS X).map (𝟙 _)).app _ ≫
          ((smallEtaleDerivedTensor B S hS X).obj _).map
            ((quasicoherentDerivedModuleAdjunction B S hS f hfqc hfqs).counit.app E).hom) =
    (smallEtaleDerivedModuleAdjunction B S hS f).homEquiv _ _
      ((smallEtaleDerivedPullbackTensorIso f).hom.app (K.obj, _) ≫
        ((smallEtaleDerivedTensor B S hS X).map (𝟙 _)).app _ ≫
          ((smallEtaleDerivedTensor B S hS X).obj _).map
            ((smallEtaleDerivedModuleAdjunction B S hS f).counit.app E.obj))
  exact congrArg ((smallEtaleDerivedModuleAdjunction B S hS f).homEquiv _ _)
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (((smallEtaleDerivedTensor B S hS X).obj _).map) h2)))

/-- The map of the projection formula on `D_QCoh` is an isomorphism. -/
instance isIso_quasicoherentPullbackComparisonData_projectionFormulaMap (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso ((quasicoherentPullbackComparisonData f hfqc hfqs).projectionFormulaMap E K) := by
  have h := isIso_smallEtaleProjectionFormulaMapSnd B S hS f hfqc hfqs K.obj K.property E.obj
    E.property
  rw [← quasicoherentPullbackComparisonData_projectionFormulaMap_hom f hfqc hfqs E K] at h
  exact (ObjectProperty.isIso_hom_iff _).1 h

/-! ### The right unitor on `D_QCoh` -/

variable (B S hS) in
/-- The isomorphism `K ⊗ 𝒪_X ≅ K` on `D_QCoh(𝒪_X)`. -/
def quasicoherentDerivedTensorRightUnitor (X : AlgebraicSpaces B S hS) :
    (quasicoherentDerivedTensor B S hS X).flip.obj (derivedStructureSheaf B S hS X.1 X.2) ≅
      𝟭 _ :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk _
      ((smallEtaleDerivedTensorProduct B S hS X).unitComplexNatIso.app K.obj))
    (fun h => ObjectProperty.hom_ext _
      ((smallEtaleDerivedTensorProduct B S hS X).unitComplexNatIso.hom.naturality h.hom))

/-- The functor `- ⊗ T` on `D(𝒪_X)` commutes with the shift. -/
@[instance_reducible]
private def commShiftSmallEtaleDerivedTensorFlipObj (X : AlgebraicSpaces B S hS)
    (T : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    ((smallEtaleDerivedTensor B S hS X).flip.obj T).CommShift ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift_left T

section

attribute [local instance] commShiftSmallEtaleDerivedTensorFlipObj

/-- The isomorphism `K ⊗ 𝒪_X ≅ K` on `D(𝒪_X)`, restricted to `D_QCoh(𝒪_X)`, commutes with the
shift. -/
private theorem whiskerLeft_ι_unitComplexNatIso_commShift (X : AlgebraicSpaces B S hS) :
    NatTrans.CommShift (Functor.whiskerLeft (QcohDerived B S hS X).ι
        (smallEtaleDerivedTensorProduct B S hS X).unitComplexNatIso.hom ≫
      (Functor.rightUnitor (QcohDerived B S hS X).ι).hom) ℤ :=
  have := DCAG.SheafOfModules.unitNatIso_commShift (smallEtaleRingedSite B S hS X.1 X.2)
  inferInstance

/-- The isomorphism `K ⊗ 𝒪_X ≅ K` on `D_QCoh(𝒪_X)` commutes with the shift. -/
instance quasicoherentDerivedTensorRightUnitor_commShift (X : AlgebraicSpaces B S hS) :
    NatTrans.CommShift (quasicoherentDerivedTensorRightUnitor B S hS X).hom ℤ :=
  NatTrans.commShift_of_conj_app (QcohDerived B S hS X).ι
    (liftBifunctorFlipObjCompιIso (QcohDerived B S hS X) (smallEtaleDerivedTensor B S hS X)
      (fun K L hK hL => qcohDerived_smallEtaleDerivedTensor X K L hK hL)
      (derivedStructureSheaf B S hS X.1 X.2))
    (Functor.leftUnitor (QcohDerived B S hS X).ι)
    (Functor.whiskerLeft (QcohDerived B S hS X).ι
        (smallEtaleDerivedTensorProduct B S hS X).unitComplexNatIso.hom ≫
      (Functor.rightUnitor (QcohDerived B S hS X).ι).hom)
    (quasicoherentDerivedTensorRightUnitor B S hS X).hom
    (hF := quasicoherentDerivedTensorFlipObjCommShift X (derivedStructureSheaf B S hS X.1 X.2))
    (heF := Functor.CommShift.ofComp_compatibility _ _)
    (hθ := whiskerLeft_ι_unitComplexNatIso_commShift X)
    (fun K => by
      simp only [liftBifunctorFlipObjCompιIso_hom_app, NatTrans.comp_app,
        Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app]
      refine Eq.trans ?_ (Category.id_comp _).symm
      refine Eq.trans ?_ (Category.comp_id _).symm
      refine Eq.trans ?_ (Category.comp_id _).symm
      rfl)

end

/-! ### The comparison map -/

section RightAdjoint

variable (f : X ⟶ Y) (hXqc : IsQuasiCompactSpace B S hS X.1)
  (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)

/-- The tensor products, functors and maps on `D_QCoh`, for a morphism of quasi-compact
quasi-separated algebraic spaces. -/
abbrev quasicoherentDualityData : PullbackComparisonData B S hS f :=
  quasicoherentPullbackComparisonData f
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)

/-- The adjunction `Rf_* ⊣ a` on `D_QCoh`. -/
abbrev quasicoherentDualityAdjunction :
    (quasicoherentDualityData f hXqc hXqs hYqs).pushforward ⊣
      quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs :=
  quasicoherentDerivedRightAdjointAdjunction f hXqc hXqs hYqs
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom)

/-- The right adjoint `a` of `Rf_*` on `D_QCoh` commutes with the shift. -/
instance quasicoherentDerivedRightAdjointCommShift :
    (quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).CommShift ℤ :=
  (quasicoherentDualityAdjunction f hXqc hXqs hYqs).rightAdjointCommShift ℤ

/-- The adjunction `Rf_* ⊣ a` commutes with the shift. -/
instance quasicoherentDualityAdjunction_commShift :
    (quasicoherentDualityAdjunction f hXqc hXqs hYqs).CommShift ℤ :=
  (quasicoherentDualityAdjunction f hXqc hXqs hYqs).commShift_of_leftAdjoint ℤ

/-- The map `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)`, for `K` and `L` in `D_QCoh(𝒪_Y)`. It is adjoint to the
inverse of the projection formula `K ⊗ Rf_* a(L) ≅ Rf_*(Lf^* K ⊗ a(L))`, followed by `K` tensored
with the trace `Rf_* a(L) ⟶ L`. -/
def quasicoherentDerivedCompareWithPullbackTensor
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    ((quasicoherentDerivedTensor B S hS X).obj ((quasicoherentDerivedModulePullback f).obj K)).obj
        ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj L) ⟶
      (quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj
        (((quasicoherentDerivedTensor B S hS Y).obj K).obj L) :=
  (quasicoherentDualityData f hXqc hXqs hYqs).compareWithPullbackTensor
    (quasicoherentDualityAdjunction f hXqc hXqs hYqs) K L

/-- The map `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)`, natural in `K`, for a morphism `f : X ⟶ Y` of quasi-compact
quasi-separated algebraic spaces and the right adjoint `a` of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. -/
@[stacks 0E5P]
def quasicoherentDerivedCompareWithPullback :
    quasicoherentDerivedModulePullback f ⋙ (quasicoherentDerivedTensor B S hS X).flip.obj
        ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj
          (derivedStructureSheaf B S hS Y.1 Y.2)) ⟶
      quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs :=
  (quasicoherentDualityData f hXqc hXqs hYqs).compareWithPullbackNatTrans
    (quasicoherentDualityAdjunction f hXqc hXqs hYqs)
    (quasicoherentDerivedTensorRightUnitor B S hS Y)

/-- The map `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)` is the map `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K ⊗ 𝒪_Y)` followed by `a` of
the isomorphism `K ⊗ 𝒪_Y ≅ K`. -/
theorem quasicoherentDerivedCompareWithPullback_app
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (quasicoherentDerivedCompareWithPullback f hXqc hXqs hYqs).app K =
      quasicoherentDerivedCompareWithPullbackTensor f hXqc hXqs hYqs K
          (derivedStructureSheaf B S hS Y.1 Y.2) ≫
        (quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).map
          ((quasicoherentDerivedTensorRightUnitor B S hS Y).hom.app K) :=
  rfl

end RightAdjoint

end AlgebraicGeometry.Space

end
