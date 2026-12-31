/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/AffinePerfectSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Properties.Charts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ChartSlicePerfectness
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedSectionsHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.Perfect.PseudoCoherenceAndTorAmplitudeGeneral
public import Preliminaries.MoreOnAlgebra.Perfect.FiniteFlatCoverDescent
public import SchemeTheory.Descent.LocalProperties.Regular
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# The sections of a perfect object on an affine algebraic space are perfect

Let `U` be an object of the big fppf site over `S` whose underlying scheme is affine, with ring of
global functions `R`, and let `E` be a perfect object of `D(𝒪_{yoneda.obj U})` (Stacks 08G5).
Then `RΓ(E)` is a perfect object of `D(R)`.

## Main results

* `AlgebraicGeometry.Space.representedAffineAssociatedModulePullbackIso`: along a morphism
  `g : U' ⟶ U` of affine representables, `g^*(M^~) ≅ (Γ(U') ⊗_{Γ(U)} M)^~` naturally in `M`.
* `AlgebraicGeometry.Space.exists_isStrictlyPerfect_iso_of_hasStrictlyPerfectQuasiIso`: a strictly
  perfect local model on the slice at an étale chart is a strictly perfect model of the pullback to
  the chart.
* `AlgebraicGeometry.Space.qcohDerived_of_isPerfect`: a perfect object lies in `D_QCoh`.
* `AlgebraicGeometry.Space.isPerfect_representedAffineDerivedSections_obj`: `RΓ` of a perfect object
  is perfect.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08JL](https://stacks.math.columbia.edu/tag/08JL)
* [Stacks Project, Tag 068T](https://stacks.math.columbia.edu/tag/068T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

/-- For an isomorphism `F ⋙ L ≅ T ⋙ G` with `F`, `L` and `G` exact and `T` additive, the derived
functor of `G` at the complex `T(K)` is that of `L` at `F(K)`. -/
def CategoryTheory.Functor.mapDerivedCategoryObjQIsoOfCompIso {A A' M M' : Type*} [Category* A]
    [Category* A'] [Category* M] [Category* M'] [Abelian A] [Abelian A'] [Abelian M] [Abelian M']
    [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory M] [HasDerivedCategory M']
    {F : A ⥤ M} {L : M ⥤ M'} {T : A ⥤ A'} {G : A' ⥤ M'} [F.Additive] [L.Additive] [T.Additive]
    [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ⋙ L ≅ T ⋙ G) (K : CochainComplex A ℤ) :
    G.mapDerivedCategory.obj
        (DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≅
      L.mapDerivedCategory.obj (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) :=
  G.mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ G)) (ComplexShape.up ℤ)).app K ≪≫
        (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).symm.app K ≪≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ L)) (ComplexShape.up ℤ)).app K).symm)
      ≪≫
    (L.mapDerivedCategoryFactors.app _).symm ≪≫
    L.mapDerivedCategory.mapIso (F.mapDerivedCategoryFactors.app K).symm

attribute [local instance] HasDerivedCategory.standard in
/-- **Perfectness descends along finitely many ring maps which are jointly faithfully flat.** -/
theorem DCAG.Perfect.isPerfect_of_extendScalars_of_faithfullyFlat_pi_fin {A : Type u} [CommRing A]
    {n : ℕ} {T : Fin n → Type u} [∀ i, CommRing (T i)] (f : ∀ i, A →+* T i)
    (hf : (RingHom.pi f).FaithfullyFlat) (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (hK : ∀ i, IsPerfect (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (f i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K))) :
    IsPerfect (DerivedCategory.Q.obj K) := by
  let ψ : (∀ i, T i) →+* ∀ j : ULift.{u} (Fin n), T j.down :=
    RingHom.pi fun j ↦ Pi.evalRingHom _ j.down
  have hψ : Function.Bijective ψ :=
    ⟨fun x y h ↦ funext fun i ↦ congrFun h ⟨i⟩, fun y ↦ ⟨fun i ↦ y ⟨i⟩, rfl⟩⟩
  exact isPerfect_of_extendScalars_of_faithfullyFlat_pi (fun j : ULift.{u} (Fin n) ↦ f j.down)
    (RingHom.FaithfullyFlat.stableUnderComposition _ _ hf (RingHom.FaithfullyFlat.of_bijective hψ))
    K fun j ↦ hK j.down

namespace AlgebraicGeometry.Space

open DCAG.AlgebraicGeometry.AffineTilde in
/-- **The associated module commutes with pullback along a morphism of affine representables.**
For `g : U' ⟶ U` with affine underlying schemes, `g^*(M^~) ≅ (Γ(U') ⊗_{Γ(U)} M)^~`, naturally in
the `Γ(U)`-module `M`. -/
def representedAffineAssociatedModulePullbackIso (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U' U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g : U' ⟶ U) :
    representedAffineAssociated B S hS U ⋙ modulePullback B S hS (representedSpaceMap B S hS g) ≅
      ModuleCat.extendScalars.{u, u, u} (Scheme.Hom.appTop (B.inclusion.map g.left)).hom ⋙
        representedAffineAssociated B S hS U' :=
  Functor.associator (tildeOf ((BigFppfOver.toScheme B S hS).obj U))
      (representedAssociatedModuleFunctor B S hS U) _ ≪≫
    Functor.isoWhiskerLeft (tildeOf ((BigFppfOver.toScheme B S hS).obj U))
      (representedAssociatedModulePullbackNatIso B S hS g
        (relativelyRepresentable_yoneda_map B S hS g)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (@tildeOfPullbackIso _ _ ‹IsAffine ((BigFppfOver.toScheme B S hS).obj U')›
        ‹IsAffine ((BigFppfOver.toScheme B S hS).obj U)› (B.inclusion.map g.left))
      (representedAssociatedModuleFunctor B S hS U') ≪≫
    Functor.associator _ _ _

/-! ### Strictly perfect models on étale charts -/

section Model

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- The étale pullback of the structure sheaf is the structure sheaf. -/
def etaleModulePullbackUnitIso {X' : AlgebraicSpaces B S hS} (f : X' ⟶ X)
    (hf : IsEtale B S hS f.hom) :
    (etaleModulePullback.{u, u} B S hS f hf).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O)) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X'.1 X'.2).O) :=
  Iso.refl _

/-- The comparison equivalence of Stacks 04M0 carries the unit of the slice of `X_étale` at a
chart `W` to the structure sheaf of the algebraic space represented by `W`. -/
def chartLocalizationModuleEquivalenceUnitIso (W : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    (chartLocalizationModuleEquivalence B S hS X W).functor.obj
        (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O).over W)) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).O) :=
  ((etaleModulePullbackChartToSpaceNatIso B S hS X W).app
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O))).symm ≪≫
    etaleModulePullbackUnitIso B S hS X (chartToSpace B S hS X W) (isEtale_chartToSpace B S hS X W)

/-- **A strictly perfect local model over a chart is a strictly perfect model of the pullback to the
chart.** If the restriction of the complex `K` to the slice at `W` receives a quasi-isomorphism from
a strictly perfect complex, then the pullback of `K` to the algebraic space represented by `W` is
isomorphic in the derived category to a strictly perfect complex. -/
theorem exists_isStrictlyPerfect_iso_of_hasStrictlyPerfectQuasiIso
    (W : (smallEtaleRingedSite B S hS X.1 X.2).C)
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (h : (smallEtaleRingedSite B S hS X.1 X.2).HasStrictlyPerfectQuasiIso K W) :
    ∃ P : CochainComplex (Modules.{u, u} B S hS (chartSpace B S hS X W).1
        (chartSpace B S hS X W).2) ℤ,
      IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
        (chartSpace B S hS X W).1 (chartSpace B S hS X W).2).O) P ∧
      Nonempty ((etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X W)
        (isEtale_chartToSpace B S hS X W)).mapDerivedCategory.obj (DerivedCategory.Q.obj K) ≅
          DerivedCategory.Q.obj P) := by
  obtain ⟨P, hP, q, hq⟩ := h
  let G := (chartLocalizationModuleEquivalence B S hS X W).functor
  let L := etaleModulePullback.{u, u} B S hS (chartToSpace B S hS X W)
    (isEtale_chartToSpace B S hS X W)
  refine ⟨_, SheafOfModules.isStrictlyPerfect_map G
    (chartLocalizationModuleEquivalenceUnitIso B S hS X W) hP, ⟨?_⟩⟩
  have : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map q) := inferInstance
  let e₁ : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((smallEtaleRingedSite B S hS X.1 X.2).restrictComplex K W) :=
    (NatIso.mapHomologicalComplex (etaleModulePullbackChartToSpaceNatIso B S hS X W)
        (ComplexShape.up ℤ)).app K ≪≫
      ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O) W ⋙ G)) (ComplexShape.up ℤ)).app K).symm
  exact (L.mapDerivedCategoryFactors.app K) ≪≫ DerivedCategory.Q.mapIso e₁ ≪≫
    (asIso (DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map q))).symm

end Model

/-! ### The sections of a perfect object on an affine represented space -/

section Sections

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- **A perfect object of `D(𝒪_{yoneda.obj U})` lies in `D_QCoh`** (compare Stacks 08JL). -/
theorem qcohDerived_of_isPerfect (X : AlgebraicSpaces B S hS)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E) : QcohDerived B S hS X E :=
  derivedCategoryB_of_isPseudoCoherent B S hS X.1 X.2 E
    (RingedSite.isPseudoCoherent_of_isPerfect_general _ hE)

variable {U}

/-- **The associated module commutes with the restriction to an affine étale chart** `V` of an
affine representable `U`: `(M^~)|_V ≅ (Γ(V) ⊗_{Γ(U)} M)^~`. -/
def representedAffineAssociatedChartIso {V : SmallEtale B S hS (yoneda.obj U)}
    (φ : V ⟶ representedAffineFinalChart B S hS U)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS _).obj V))] :
    representedAffineAssociated B S hS U ⋙ etaleModulePullback.{u, u} B S hS
        (chartToSpace B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ V)
        (isEtale_chartToSpace B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ V) ≅
      ModuleCat.extendScalars.{u, u, u} (Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS _).map φ : (SmallEtale.toOver B S hS _).obj V ⟶ U))).hom ⋙
        representedAffineAssociated B S hS ((SmallEtale.toOver B S hS _).obj V) :=
  let g : (SmallEtale.toOver B S hS _).obj V ⟶ U := (SmallEtale.toOver B S hS _).map φ
  let Z : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  have h : chartToSpace B S hS Z V = representedSpaceMap B S hS g :=
    ObjectProperty.hom_ext _ ((CostructuredArrow.w φ.hom).symm.trans (Category.comp_id _))
  have hg : IsEtale B S hS (representedSpaceMap B S hS g).hom := h ▸ isEtale_chartToSpace B S hS Z V
  Functor.isoWhiskerLeft (representedAffineAssociated B S hS U)
      (eqToIso (etaleModulePullback_congr B S hS _ hg h) ≪≫
        (modulePullbackIsoEtaleModulePullback B S hS (representedSpaceMap B S hS g) hg).symm) ≪≫
    representedAffineAssociatedModulePullbackIso B S hS g

/-- **A strictly perfect local model on an affine étale chart gives a perfect complex of modules.**
Let `K^~ ≅ E₀` in `D(𝒪_{yoneda.obj U})` for a complex `K` of `Γ(U)`-modules, and let `E₀` have a
strictly perfect local model on the affine étale chart `V`. Then `Γ(V) ⊗_{Γ(U)} K` is perfect. -/
theorem isPerfect_Q_obj_extendScalars_of_hasStrictlyPerfectQuasiIso
    (K : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ)
    (E₀ : CochainComplex (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) ℤ)
    (e : (representedAffineDerivedAssociated B S hS U).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj E₀)
    {V : SmallEtale B S hS (yoneda.obj U)} (φ : V ⟶ representedAffineFinalChart B S hS U)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS _).obj V)))
    (h : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).HasStrictlyPerfectQuasiIso E₀ V) :
    DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, u, u} (Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS _).map φ : (SmallEtale.toOver B S hS _).obj V ⟶ U))).hom
        ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  let Z : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  let U' := (SmallEtale.toOver B S hS _).obj V
  obtain ⟨P, hP, ⟨eP⟩⟩ :=
    exists_isStrictlyPerfect_iso_of_hasStrictlyPerfectQuasiIso B S hS Z V E₀ h
  let T := ModuleCat.extendScalars.{u, u, u} (Scheme.Hom.appTop
    ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS _).map φ : U' ⟶ U))).hom
  have : T.Additive := ModuleCat.additive_extendScalars.{u, u} _
  have := additive_representedAffineAssociated B S hS U
  have := additive_representedAffineAssociated B S hS U'
  let L : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) ⥤
      Modules.{u, u} B S hS (yoneda.obj U') (isAlgebraicSpace_yoneda B S hS U') :=
    etaleModulePullback.{u, u} B S hS (chartToSpace B S hS Z V) (isEtale_chartToSpace B S hS Z V)
  have : L.Additive := etaleModulePullback_additive B S hS _ _
  have : PreservesFiniteLimits L := preservesFiniteLimits_etaleModulePullback B S hS _ _
  have : PreservesFiniteColimits L := preservesFiniteColimits_etaleModulePullback B S hS _ _
  let e₁ := Functor.mapDerivedCategoryObjQIsoOfCompIso (L := L) (T := T)
      (representedAffineAssociatedChartIso B S hS φ) K ≪≫ L.mapDerivedCategory.mapIso e ≪≫ eP
  exact DCAG.Perfect.isPerfect_of_iso
    ((asIso (representedAffineDerivedAdjunction B S hS U').unit).app _)
    (isPerfect_representedAffineDerivedSections_obj_of_isStrictlyPerfect
      (B := B) (S := S) (hS := hS) (U := U') _ P hP e₁)

/-- **A complex which is locally strictly perfect on an affine representable has strictly perfect
models on the members of a finite affine étale covering.** -/
theorem exists_finite_affine_hasStrictlyPerfectQuasiIso
    (E₀ : CochainComplex (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)) ℤ)
    (h : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPerfectComplex E₀) :
    ∃ (n : ℕ) (V : Fin n → SmallEtale B S hS (yoneda.obj U))
      (φ : ∀ i, V i ⟶ representedAffineFinalChart B S hS U),
      (∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS (yoneda.obj U)).obj (V i)))) ∧
      (∀ i, (smallEtaleRingedSite B S hS (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U)).HasStrictlyPerfectQuasiIso E₀ (V i)) ∧
      Presieve.ofArrows (fun i ↦ (BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS (yoneda.obj U)).obj (V i)))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS _).map (φ i))) ∈
          Scheme.etalePrecoverage ((BigFppfOver.toScheme B S hS).obj
            ((SmallEtale.toOver B S hS _).obj (representedAffineFinalChart B S hS U))) := by
  obtain ⟨Sv, hSv, hmod⟩ := h (representedAffineFinalChart B S hS U)
  let Sm : Sieve (representedAffineFinalChart B S hS U) :=
    { arrows := fun V _ ↦ (smallEtaleRingedSite B S hS _ _).HasStrictlyPerfectQuasiIso E₀ V
      downward_closed := fun h g ↦ RingedSite.hasStrictlyPerfectQuasiIso_of_hom _ E₀ g h }
  have hSm : Sm ∈ SmallEtale.topology B S hS (yoneda.obj U) _ := by
    refine (SmallEtale.topology B S hS (yoneda.obj U)).superset_covering ?_ hSv
    rintro V f ⟨W, a, b, hb, rfl⟩
    exact RingedSite.hasStrictlyPerfectQuasiIso_of_hom _ E₀ a (hmod b hb)
  obtain ⟨n, V, φ, haff, hV, -, hcov⟩ := SmallEtale.exists_finite_affine_etale_ofArrows_le
    B S hS (yoneda.obj U) (isAffineChart_representedAffineFinalChart B S hS U) hSm
  exact ⟨n, V, φ, haff, hV, hcov⟩

variable (U)

/-- **The derived sections of a perfect object on an affine represented algebraic space are
perfect.** If `E` is a perfect object of `D(𝒪_{yoneda.obj U})` and `U` has affine underlying scheme
with ring of global functions `R`, then `RΓ(E)` is a perfect object of `D(R)`. -/
theorem isPerfect_representedAffineDerivedSections_obj
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hE : (smallEtaleRingedSite B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)).IsPerfect E) :
    DCAG.Perfect.IsPerfect ((representedAffineDerivedSections B S hS U).obj E) := by
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E
    (qcohDerived_of_isPerfect B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ E hE)
  let K := DerivedCategory.Q.objPreimage ((representedAffineDerivedSections B S hS U).obj E)
  let eK : DerivedCategory.Q.obj K ≅ (representedAffineDerivedSections B S hS U).obj E :=
    DerivedCategory.Q.objObjPreimageIso _
  obtain ⟨E₀, hE₀, ⟨e₀⟩⟩ := hE
  obtain ⟨n, V, φ, haff, hV, hcov⟩ := exists_finite_affine_hasStrictlyPerfectQuasiIso B S hS E₀ hE₀
  refine DCAG.Perfect.isPerfect_of_iso eK.symm
    (DCAG.Perfect.isPerfect_of_extendScalars_of_faithfullyFlat_pi_fin
      (fun i ↦ (Scheme.Hom.appTop ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS _).map (φ i) : (SmallEtale.toOver B S hS _).obj (V i) ⟶ U))).hom)
      (faithfullyFlat_pi_chartRing B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)
        (isAffineChart_representedAffineFinalChart B S hS U) φ haff hcov) K fun i ↦ ?_)
  exact isPerfect_Q_obj_extendScalars_of_hasStrictlyPerfectQuasiIso B S hS K E₀
    ((representedAffineDerivedAssociated B S hS U).mapIso eK ≪≫
      asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E) ≪≫ e₀.symm)
    (φ i) (haff i) (hV i)

end Sections

end AlgebraicGeometry.Space

end
