/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PerfectnessLocalOnSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.RestrictExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.Perfect.LocalModelsGeneral
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
public import Preliminaries.SitesAndSheaves.CoversTopRefinement
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFpqcDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange

/-!
# Perfectness and étale morphisms

The restriction of a perfect or `m`-pseudo-coherent object of `D(𝒪_X)` along an étale morphism is
perfect or `m`-pseudo-coherent.  Perfectness is local along a family of étale morphisms that covers
`X`.

## Main results

* `AlgebraicGeometry.Space.exists_strictlyPerfect_model_postcomp`,
  `AlgebraicGeometry.Space.exists_strictlyPerfect_model_of_postcomp`: strictly perfect models of
  `E|_Y` over a chart of `Y` and of `E` over the same chart of `X` correspond.
* `AlgebraicGeometry.Space.isPerfect_etaleModulePullback_standard`,
  `AlgebraicGeometry.Space.isPseudoCoherentFrom_etaleModulePullback`
* `AlgebraicGeometry.Space.isPerfect_of_forall_isPerfect_etaleModulePullback`

## References

* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08G6](https://stacks.math.columbia.edu/tag/08G6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace CategoryTheory.GrothendieckTopology

/-- Let `uᵢ : Cᵢ ⥤ D` be continuous functors whose images together cover the final object of `D`,
and let `pᵢ` be a property that holds on a covering of each object of `Cᵢ`.  Then the images of the
objects with the property cover the final object of `D`. -/
theorem coversTop_sigma_subtype {ι : Type w} {C : ι → Type u} [∀ i, Category.{v} (C i)]
    {D : Type u'} [Category.{v'} D] (u : ∀ i, C i ⥤ D) (J : ∀ i, GrothendieckTopology (C i))
    (K : GrothendieckTopology D) [∀ i, (u i).IsContinuous (J i) K]
    (hTop : K.CoversTop (fun x : Σ i, C i ↦ (u x.1).obj x.2)) (p : ∀ i, C i → Prop)
    (hp : ∀ i (U : C i), ∃ S : Presieve U, Sieve.generate S ∈ J i U ∧
      ∀ ⦃V : C i⦄ (g : V ⟶ U), S g → p i V) :
    K.CoversTop (fun x : {x : Σ i, C i // p x.1 x.2} ↦ (u x.1.1).obj x.1.2) := by
  intro U
  apply K.transitive (hTop U)
  rintro V g ⟨⟨i, W⟩, ⟨k⟩⟩
  obtain ⟨S, hS, hpS⟩ := hp i W
  apply K.superset_covering _
    (K.pullback_stable k ((CoverPreserving.of_isContinuous (u i) (J i) K).cover_preserve hS))
  rintro Z q ⟨A, a, b, ⟨A', l, a', ha', -⟩, -⟩
  exact ⟨⟨⟨i, A'⟩, hpS a' ha'⟩, ⟨b ≫ (u i).map l⟩⟩

end CategoryTheory.GrothendieckTopology

namespace AlgebraicGeometry.RingedSite

section ModelRestriction

variable (X : RingedSite.{u, v, w})
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{w}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [hDer : ∀ V : X.C, HasDerivedCategory.{u'} (SheafOfModules.{w}
    ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over V))]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{v'}
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O))]

attribute [local instance] ovFunctorLimits ovFunctorColimits overMapLimits overMapColimits
  locallyOverRingSheafHasDerivedCategory

/-- Let `k : V ⟶ U`.  A strictly perfect complex isomorphic to `E|_U` restricts to one isomorphic to
`E|_V`. -/
theorem exists_strictlyPerfect_model_of_hom
    (E : DerivedCategory
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)))
    {U V : X.C} (k : V ⟶ U)
    (P : CochainComplex (SheafOfModules.{w}
      ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over U)) ℤ)
    (hP : IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over U) P)
    (α : DerivedCategory.Q.obj P ≅
      (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)
        U).mapDerivedCategory.obj E) :
    ∃ P' : CochainComplex (SheafOfModules.{w}
        ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over V)) ℤ,
      IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O).over V) P' ∧
        Nonempty (DerivedCategory.Q.obj P' ≅
          (SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)
            V).mapDerivedCategory.obj E) := by
  let R := DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O
  let M := SheafOfModules.overMap.{w} R k
  refine ⟨(M.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    SheafOfModules.isStrictlyPerfect_overMap R k hP, ⟨?_⟩⟩
  exact (M.mapDerivedCategoryFactors.app P).symm ≪≫ M.mapDerivedCategory.mapIso α ≪≫
    ((Functor.mapDerivedCategoryComp (SheafOfModules.overFunctor.{w} R U) M).app E).symm ≪≫
      (asIso (NatTrans.mapDerivedCategory (SheafOfModules.overFunctorMap.{w} R k).hom)).app E

end ModelRestriction

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance] RingedSite.ovFunctorLimits RingedSite.ovFunctorColimits

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

section Transfer

variable (f : Y ⟶ X) (hf : IsEtale B S hS f.hom) (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C)

/-- The restriction of the structure sheaf of `X` to the chart `V` of `Y`, as a chart of `X`. -/
abbrev postcompSliceRingX :=
  (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over
    ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)

/-- The restriction of the structure sheaf of `Y` to the chart `V`. -/
abbrev postcompSliceRingY :=
  (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).over V

/-- The identity of the structure sheaves, over the equivalence of the slice of `Y` at `V` with that
of `X`. -/
abbrev postcompSliceRingMap :
    postcompSliceRingY B S hS V ⟶
    ((smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).functor.sheafPushforwardContinuous
      RingCat.{u} ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V)
      ((smallEtaleRingedSite B S hS X.1 X.2).J.over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V))).obj
      (postcompSliceRingX B S hS f hf V) :=
  𝟙 _

/-- The identity of the structure sheaves, over the inverse of the equivalence of the slices. -/
abbrev postcompSliceRingMapInv :
    postcompSliceRingX B S hS f hf V ⟶
    ((smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).inverse.sheafPushforwardContinuous
      RingCat.{u} ((smallEtaleRingedSite B S hS X.1 X.2).J.over
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V))
      ((smallEtaleRingedSite B S hS Y.1 Y.2).J.over V)).obj (postcompSliceRingY B S hS V) :=
  𝟙 _

/-- The maps `postcompSliceRingMapInv` and `postcompSliceRingMap` compose to the map of the counit
of the equivalence. -/
theorem postcompSliceRingMap_H₁ :
    Functor.whiskerRight
        (NatTrans.op (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).counit)
      (postcompSliceRingX B S hS f hf V).obj =
      (postcompSliceRingMapInv B S hS f hf V).hom ≫
        (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).inverse.op.whiskerLeft
          (postcompSliceRingMap B S hS f hf V).hom := by
  ext : 2
  exact rfl

/-- The maps `postcompSliceRingMap` and `postcompSliceRingMapInv` compose with the map of the unit
of the equivalence to the identity. -/
theorem postcompSliceRingMap_H₂ :
    (postcompSliceRingMap B S hS f hf V).hom ≫
        (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).functor.op.whiskerLeft
          (postcompSliceRingMapInv B S hS f hf V).hom ≫
        Functor.whiskerRight
            (NatTrans.op (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V).unit)
          (postcompSliceRingY B S hS V).obj =
      𝟙 (postcompSliceRingY B S hS V).obj := by
  ext : 2
  exact rfl

/-- Modules on the slice of `X` at a chart `V` of `Y` are modules on the slice of `Y` at `V`. -/
abbrev postcompSliceModuleEquivalence :
    SheafOfModules.{u} (postcompSliceRingX B S hS f hf V) ≌
      SheafOfModules.{u} (postcompSliceRingY B S hS V) :=
  SheafOfModules.pushforwardPushforwardEquivalence.{u}
    (smallEtaleRingedSitePostcompOverEquivalence B S hS f hf V)
    (postcompSliceRingMap B S hS f hf V) (postcompSliceRingMapInv B S hS f hf V)
    (postcompSliceRingMap_H₁ B S hS f hf V) (postcompSliceRingMap_H₂ B S hS f hf V)

/-- The restriction of an `𝒪_X`-module to `Y` and then to a chart `V` is its restriction to `V` as a
chart of `X`. -/
def overEtaleModulePullbackIso :
    SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
        ((smallEtaleRingedSitePostcomp B S hS f hf).obj V) ⋙
      (postcompSliceModuleEquivalence B S hS f hf V).functor ≅
    etaleModulePullback B S hS f hf ⋙
      SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) V :=
  NatIso.ofComponents
    (fun M ↦ (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext; rfl)))
    (by intro M N g; ext : 3; rfl)

/-- The equivalence from modules on the slice of `Y` to modules on that of `X` takes the structure
sheaf to the structure sheaf. -/
def postcompSliceUnitIso :
    (postcompSliceModuleEquivalence B S hS f hf V).inverse.obj
        (SheafOfModules.unit (postcompSliceRingY B S hS V)) ≅
      SheafOfModules.unit (postcompSliceRingX B S hS f hf V) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext; rfl))

/-- The equivalence from modules on the slice of `Y` to modules on that of `X` is additive. -/
instance postcompSliceModuleEquivalence_inverse_additive :
    (postcompSliceModuleEquivalence B S hS f hf V).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The equivalence from modules on the slice of `X` to modules on that of `Y` is additive. -/
instance postcompSliceModuleEquivalence_functor_additive :
    (postcompSliceModuleEquivalence B S hS f hf V).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- A strictly perfect complex isomorphic to `E|_Y` over a chart `V` of `Y` gives one isomorphic to
`E` over `V` as a chart of `X`. -/
theorem exists_strictlyPerfect_model_postcomp
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (P : CochainComplex (SheafOfModules.{u} (postcompSliceRingY B S hS V)) ℤ)
    (hP : IsStrictlyPerfect (postcompSliceRingY B S hS V) P)
    (α : DerivedCategory.Q.obj P ≅
      (SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
          V).mapDerivedCategory.obj
        ((etaleModulePullback B S hS f hf).mapDerivedCategory.obj E)) :
    ∃ P' : CochainComplex (SheafOfModules.{u} (postcompSliceRingX B S hS f hf V)) ℤ,
      IsStrictlyPerfect (postcompSliceRingX B S hS f hf V) P' ∧
        Nonempty (DerivedCategory.Q.obj P' ≅
          (SheafOfModules.overFunctor.{u}
            (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
              ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)).mapDerivedCategory.obj E) := by
  let e := postcompSliceModuleEquivalence B S hS f hf V
  let G := e.inverse
  let oY := SheafOfModules.overFunctor.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) V
  let oX := SheafOfModules.overFunctor.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)
  let pull := etaleModulePullback B S hS f hf
  -- the module-level identification `oX ≅ pull ⋙ oY ⋙ G`
  let κ : oX ≅ (pull ⋙ oY) ⋙ G :=
    Functor.isoWhiskerLeft oX e.unitIso ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (overEtaleModulePullbackIso B S hS f hf V) G
  refine ⟨(G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    SheafOfModules.isStrictlyPerfect_map G (postcompSliceUnitIso B S hS f hf V) hP, ⟨?_⟩⟩
  exact (G.mapDerivedCategoryFactors.app P).symm ≪≫
    G.mapDerivedCategory.mapIso (α ≪≫ ((Functor.mapDerivedCategoryComp pull oY).app E).symm) ≪≫
      ((Functor.mapDerivedCategoryComp (pull ⋙ oY) G).app E).symm ≪≫
        (asIso (NatTrans.mapDerivedCategory κ.inv)).app E

end Transfer

section Restriction

variable (f : Y ⟶ X) (hf : IsEtale B S hS f.hom)

/-- The equivalence from modules on the slice of `X` to modules on that of `Y` takes the structure
sheaf to the structure sheaf. -/
def postcompSliceUnitIsoFunctor (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C) :
    (postcompSliceModuleEquivalence B S hS f hf V).functor.obj
        (SheafOfModules.unit (postcompSliceRingX B S hS f hf V)) ≅
      SheafOfModules.unit (postcompSliceRingY B S hS V) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (by intro A A' a; ext; rfl))

/-- A strictly perfect complex isomorphic to `E` over a chart `V` of `Y`, as a chart of `X`, gives
one isomorphic to `E|_Y` over `V`. -/
theorem exists_strictlyPerfect_model_of_postcomp
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (V : (smallEtaleRingedSite B S hS Y.1 Y.2).C)
    (P : CochainComplex (SheafOfModules.{u} (postcompSliceRingX B S hS f hf V)) ℤ)
    (hP : IsStrictlyPerfect (postcompSliceRingX B S hS f hf V) P)
    (α : DerivedCategory.Q.obj P ≅
      (SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
          ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)).mapDerivedCategory.obj E) :
    ∃ P' : CochainComplex (SheafOfModules.{u} (postcompSliceRingY B S hS V)) ℤ,
      IsStrictlyPerfect (postcompSliceRingY B S hS V) P' ∧
        Nonempty (DerivedCategory.Q.obj P' ≅
          (SheafOfModules.overFunctor.{u}
            (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)
              V).mapDerivedCategory.obj
            ((etaleModulePullback B S hS f hf).mapDerivedCategory.obj E)) := by
  let F := (postcompSliceModuleEquivalence B S hS f hf V).functor
  let oY := SheafOfModules.overFunctor.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O) V
  let oX := SheafOfModules.overFunctor.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)
  let pull := etaleModulePullback B S hS f hf
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    SheafOfModules.isStrictlyPerfect_map F (postcompSliceUnitIsoFunctor B S hS f hf V) hP, ⟨?_⟩⟩
  exact (F.mapDerivedCategoryFactors.app P).symm ≪≫ F.mapDerivedCategory.mapIso α ≪≫
    ((Functor.mapDerivedCategoryComp oX F).app E).symm ≪≫
      (asIso (NatTrans.mapDerivedCategory (overEtaleModulePullbackIso B S hS f hf V).hom)).app E ≪≫
        (Functor.mapDerivedCategoryComp pull oY).app E

attribute [local instance] smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective RingedSite.overMapLimits RingedSite.overMapColimits

/-- A quasi-isomorphism `P ⟶ F K` and an isomorphism `K ≅ E` in the derived category give an
isomorphism `P ≅ F E` in the derived category. -/
private def isoOfQuasiIsoMapDerivedCategory {C₁ : Type*} [Category C₁] [Abelian C₁]
    [HasDerivedCategory C₁] {C₂ : Type*} [Category C₂] [Abelian C₂] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : CochainComplex C₁ ℤ} {P : CochainComplex C₂ ℤ}
    (q : P ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) [QuasiIso q]
    {E : DerivedCategory C₁} (eK : DerivedCategory.Q.obj K ≅ E) :
    DerivedCategory.Q.obj P ≅ F.mapDerivedCategory.obj E :=
  asIso (DerivedCategory.Q.map q) ≪≫ (F.mapDerivedCategoryFactors.app K).symm ≪≫
    F.mapDerivedCategory.mapIso eK

/-- A covering of a chart of `Y`, as a chart of `X`, gives a covering in `Y`. -/
private theorem generate_functorPullback_postcomp_mem
    (W : (smallEtaleRingedSite B S hS Y.1 Y.2).C)
    (T : Presieve ((smallEtaleRingedSitePostcomp B S hS f hf).obj W))
    (hT : Sieve.generate T ∈ (smallEtaleRingedSite B S hS X.1 X.2).J
      ((smallEtaleRingedSitePostcomp B S hS f hf).obj W)) :
    Sieve.generate
      ((Sieve.generate T).functorPullback (smallEtaleRingedSitePostcomp B S hS f hf)).arrows ∈
        (smallEtaleRingedSite B S hS Y.1 Y.2).J W := by
  rw [Sieve.generate_sieve]
  exact SmallEtale.smallEtalePostcomp_cover_lift B S hS f hf W _ hT

/-- If `E` in `D(𝒪_X)` is perfect, then so is its restriction along an étale morphism `Y ⟶ X`. -/
theorem isPerfect_etaleModulePullback_standard
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((etaleModulePullback B S hS f hf).mapDerivedCategory.obj E) := by
  refine RingedSite.isPerfect_of_forall_coveringFamily_strictlyPerfect_general _ _ (fun W ↦ ?_)
  obtain ⟨K, hK, ⟨eK⟩⟩ := hE
  obtain ⟨T, hT, hmod⟩ := hK ((smallEtaleRingedSitePostcomp B S hS f hf).obj W)
  refine ⟨_, generate_functorPullback_postcomp_mem B S hS f hf W T hT, ?_⟩
  · rintro V g ⟨Z, h, s, hs, -⟩
    obtain ⟨P, hP, q, hq⟩ := hmod s hs
    obtain ⟨P₁, hP₁, ⟨α₁⟩⟩ := RingedSite.exists_strictlyPerfect_model_of_hom _ E h P hP
      (isoOfQuasiIsoMapDerivedCategory _ q eK)
    exact exists_strictlyPerfect_model_of_postcomp B S hS f hf E V P₁ hP₁ α₁

/-- Let `α : P ⟶ K` be a map of complexes that is an isomorphism on cohomology in degrees above `m`
and an epimorphism in degree `m`.  For an exact functor `F` and an isomorphism `F(K) ≅ L`, the
composite `F(P) ⟶ F(K) ≅ L` has the same property. -/
private theorem isIso_and_epi_homologyMap_map_comp_iso {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {P K : CochainComplex C ℤ} {L : CochainComplex D ℤ} (α : P ⟶ K)
    (c : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ≅ L) {m : ℤ}
    (h : (∀ j, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
      Epi (HomologicalComplex.homologyMap α m)) :
    (∀ j, m < j → IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫ c.hom) j)) ∧
      Epi (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫ c.hom) m) :=
  CochainComplex.IsApproximation.comp_iso (CochainComplex.IsApproximation.map (α := α) (m := m) h F)
    c

/-- If `E` in `D(𝒪_X)` is `m`-pseudo-coherent, then so is its restriction along an étale morphism
`Y ⟶ X`. -/
theorem isPseudoCoherentFrom_etaleModulePullback
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E m) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherentFrom
      ((etaleModulePullback B S hS f hf).mapDerivedCategory.obj E) m := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := hE
  let pull := etaleModulePullback B S hS f hf
  refine ⟨(pull.mapHomologicalComplex (ComplexShape.up ℤ)).obj K, fun W ↦ ?_,
    ⟨(pull.mapDerivedCategoryFactors.app K).symm ≪≫ pull.mapDerivedCategory.mapIso eK⟩⟩
  obtain ⟨T, hT, hmod⟩ := hK ((smallEtaleRingedSitePostcomp B S hS f hf).obj W)
  refine ⟨_, generate_functorPullback_postcomp_mem B S hS f hf W T hT, ?_⟩
  · rintro V g ⟨Z, h, s, hs, -⟩
    obtain ⟨P, hP, α, hiso, hepi⟩ := hmod s hs
    let R := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O
    let M := SheafOfModules.overMap.{u} R h
    let F := (postcompSliceModuleEquivalence B S hS f hf V).functor
    let c₁ : (M.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((smallEtaleRingedSite B S hS X.1 X.2).restrictComplex K Z) ≅
        (smallEtaleRingedSite B S hS X.1 X.2).restrictComplex K
          ((smallEtaleRingedSitePostcomp B S hS f hf).obj V) :=
      (DCAG.SheafOfModules.overFunctorMapComplexIso.{u} R h).app K
    let c₂ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((smallEtaleRingedSite B S hS X.1 X.2).restrictComplex K
            ((smallEtaleRingedSitePostcomp B S hS f hf).obj V)) ≅
        (smallEtaleRingedSite B S hS Y.1 Y.2).restrictComplex
          ((pull.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) V :=
      (Functor.mapHomologicalComplexCompIso (overEtaleModulePullbackIso B S hS f hf V)
          (ComplexShape.up ℤ)).app K ≪≫
        ((Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).app K).symm
    exact ⟨_, SheafOfModules.isStrictlyPerfect_map F (postcompSliceUnitIsoFunctor B S hS f hf V)
      (SheafOfModules.isStrictlyPerfect_overMap R h hP), _,
      isIso_and_epi_homologyMap_map_comp_iso F _ c₂
        (isIso_and_epi_homologyMap_map_comp_iso M α c₁ ⟨hiso, hepi⟩)⟩

end Restriction

section Descent

attribute [local instance] smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

/-- Let `fᵢ : Yᵢ ⟶ X` be étale morphisms such that the étale charts of the `Yᵢ` cover the final
object of the small étale site of `X`.  If all restrictions `E|_{Yᵢ}` of an object `E` of `D(𝒪_X)`
are perfect, then `E` is perfect. -/
theorem isPerfect_of_forall_isPerfect_etaleModulePullback {ι : Type*}
    (Y : ι → AlgebraicSpaces B S hS) (f : ∀ i, Y i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)
    (hcov : (smallEtaleRingedSite B S hS X.1 X.2).J.CoversTop
      (fun x : Σ i, (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).C ↦
        (smallEtaleRingedSitePostcomp B S hS (f x.1) (hf x.1)).obj x.2))
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : ∀ i, (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).IsPerfect
      ((etaleModulePullback B S hS (f i) (hf i)).mapDerivedCategory.obj E)) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E := by
  let p : ∀ i, (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).C → Prop := fun i W ↦
    ∃ P : CochainComplex (SheafOfModules.{u} (postcompSliceRingY B S hS W)) ℤ,
      IsStrictlyPerfect (postcompSliceRingY B S hS W) P ∧
        Nonempty (DerivedCategory.Q.obj P ≅
          (SheafOfModules.overFunctor.{u}
            (DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).O) W).mapDerivedCategory.obj
            ((etaleModulePullback B S hS (f i) (hf i)).mapDerivedCategory.obj E))
  have hp : ∀ i (U : (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).C),
      ∃ T : Presieve U, Sieve.generate T ∈ (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).J U ∧
        ∀ ⦃V⦄ (g : V ⟶ U), T g → p i V := fun i U ↦ by
    obtain ⟨K, hK, ⟨eK⟩⟩ := hE i
    obtain ⟨T, hT, hmod⟩ := hK U
    exact ⟨T, hT, fun V g hg ↦ let ⟨P, hP, q, hq⟩ := hmod g hg
      ⟨P, hP, ⟨isoOfQuasiIsoMapDerivedCategory _ q eK⟩⟩⟩
  have (i : ι) : (smallEtaleRingedSitePostcomp B S hS (f i) (hf i)).IsContinuous
      (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).J (smallEtaleRingedSite B S hS X.1 X.2).J :=
    smallEtaleRingedSite_isContinuous_smallEtalePostcomp B S hS (f i) (hf i)
  refine RingedSite.isPerfect_of_forall_coveringFamily_strictlyPerfect_general _ E
    (fun U ↦ ⟨(Sieve.ofObjects
      (fun x : {x : Σ i, (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).C // p x.1 x.2} ↦
        (smallEtaleRingedSitePostcomp B S hS (f x.1.1) (hf x.1.1)).obj x.1.2) U).arrows, ?_, ?_⟩)
  · rw [Sieve.generate_sieve]
    exact GrothendieckTopology.coversTop_sigma_subtype
      (fun i ↦ smallEtaleRingedSitePostcomp B S hS (f i) (hf i))
      (fun i ↦ (smallEtaleRingedSite B S hS (Y i).1 (Y i).2).J)
      (smallEtaleRingedSite B S hS X.1 X.2).J hcov p hp U
  · rintro V g ⟨⟨⟨i, W⟩, P, hP, ⟨α⟩⟩, ⟨k⟩⟩
    obtain ⟨P', hP', ⟨α'⟩⟩ := exists_strictlyPerfect_model_postcomp B S hS (f i) (hf i) W E P hP α
    exact RingedSite.exists_strictlyPerfect_model_of_hom _ E k P' hP' α'

end Descent

end AlgebraicGeometry.Space
