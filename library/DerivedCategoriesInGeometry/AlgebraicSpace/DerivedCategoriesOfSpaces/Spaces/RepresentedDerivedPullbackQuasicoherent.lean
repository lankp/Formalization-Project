/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedDerivedPullbackQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.KFlat.SiteEquivalenceKFlatTransport
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule

/-!
# Pullback of K-flat complexes between representable algebraic spaces

Let `h` be the morphism of algebraic spaces represented by a morphism `r : T' ⟶ T` of schemes in the
big fppf site.  The pullback along `h` of a K-flat complex with flat terms and quasi-coherent
cohomology has quasi-coherent cohomology.

## Main definitions

* `AlgebraicGeometry.Space.derivedPullbackObjIsoOfIsKFlat`: `Lf^*P` is represented by `f^*P` for a
  K-flat complex `P` with flat terms
* `AlgebraicGeometry.Space.representedAssociatedModulePullbackFunctorIso`: `h^* ∘ ε^* ≅ ε^* ∘ r^*`

## Main results

* `AlgebraicGeometry.Space.isKFlat_representedAssociatedModule`: `ε^*` takes K-flat complexes with
  flat terms to K-flat complexes with flat terms
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_homology_pullbackModules_representedSpaceMap`

## References

* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section KFlat

variable (T : BigFppfOver B S hS)

/-- The small étale ringed topos of the scheme `T` underlying an object of the big fppf site. -/
abbrev representedSchemeRingedTopos : RingedTopos.{u, u + 1, u} :=
  _root_.AlgebraicGeometry.SmallEtale.ringedTopos (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj T) T.left.property

/-- Sheafification of presheaves of abelian groups exists on the small étale site of `T`. -/
instance : HasSheafify (representedSchemeRingedTopos B S hS T).J AddCommGrpCat.{u} :=
  (inferInstance : HasSheafify (_root_.AlgebraicGeometry.SmallEtale.topology
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
      AddCommGrpCat.{u})

/-- Sheafification of presheaves of sets exists on the small étale site of `T`. -/
instance : HasSheafify (representedSchemeRingedTopos B S hS T).J (Type u) :=
  (inferInstance : HasSheafify (_root_.AlgebraicGeometry.SmallEtale.topology
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj T) T.left.property) (Type u))

/-- The functor of the equivalence between the small étale site of `h_U` and that of `T` is
continuous. -/
instance : (representedSmallEtaleEquivalence B S hS T).functor.IsContinuous
    (SmallEtale.topology B S hS (yoneda.obj T)) (representedSchemeRingedTopos B S hS T).J :=
  isContinuous_representedSmallEtaleEquivalence_functor B S hS T

/-- The inverse of the equivalence between the small étale site of `h_U` and that of `T` is
continuous. -/
instance : (representedSmallEtaleEquivalence B S hS T).inverse.IsContinuous
    (representedSchemeRingedTopos B S hS T).J (SmallEtale.topology B S hS (yoneda.obj T)) :=
  isContinuous_representedSmallEtaleEquivalence_inverse B S hS T

/-- The functor of the equivalence between the small étale site of `h_U` and that of `T` is
cocontinuous. -/
instance : (representedSmallEtaleEquivalence B S hS T).functor.IsCocontinuous
    (SmallEtale.topology B S hS (yoneda.obj T)) (representedSchemeRingedTopos B S hS T).J :=
  (inferInstance : (representedSmallEtaleEquivalence B S hS T).functor.IsCocontinuous
    (SmallEtale.topology B S hS (yoneda.obj T)) (representedSchemeSmallEtaleTopology B S hS T))

/-- The morphism `ε` of ringed topoi from the small étale site of a scheme `T` to its small Zariski
site. -/
abbrev representedToZariski :
    RingedToposHom
      (_root_.AlgebraicGeometry.SmallEtale.ringedTopos (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property)
      ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos :=
  _root_.AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj T) T.left.property

/-- The pullback of modules along `ε` is the associated-module functor. -/
def representedToZariskiPullbackIso :
    (representedToZariski B S hS T).toModulesHom.pullbackModules ≅
      _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property :=
  eqToIso (by
    have h := RingedToposHom.toModulesHom_eq_toRingedToposModulesHom (representedToZariski B S hS T)
    unfold _root_.AlgebraicGeometry.SmallEtale.toZariskiModulePullback
    congr 1) ≪≫
    _root_.AlgebraicGeometry.SmallEtale.assocIso (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property

/-- The functor `ε^*` takes K-flat complexes with flat terms on the small Zariski site of a scheme
`T` to K-flat complexes with flat terms on its small étale site. -/
theorem isKFlat_associatedModule_mapHomologicalComplex
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos.O)) ℤ)
    (hK : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := representedSchemeRingedTopos B S hS T)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj T) T.left.property).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) := by
  have h₁ := DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom.isKFlat_pullbackMapHomotopy
    (representedToZariski B S hS T) _ hK
  let iso₁ : ((representedToZariski B S hS T).toModulesHom.pullbackModules.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ≅
      ((_root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T) T.left.property).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (representedToZariskiPullbackIso B S hS T).app (K.X i))
      (fun i j _ ↦ ((representedToZariskiPullbackIso B S hS T).hom.naturality (K.d i j)).symm)
  exact ⟨CochainComplex.KFlatBifunctor.KFlat.of_iso _ h₁.1 iso₁, fun i ↦
    DCAG.SheafOfModules.FlatRetract.isFlat_of_iso _
      ((representedToZariskiPullbackIso B S hS T).app (K.X i)) (h₁.2 i)⟩

/-- The equivalence from modules on the small étale site of a scheme `T` to those on the algebraic
space that `T` represents takes K-flat complexes with flat terms to K-flat complexes with flat
terms. -/
theorem isKFlat_representedModulePushforward_mapHomologicalComplex
    (L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (representedSchemeRingedTopos B S hS T).O)) ℤ)
    (hL : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := representedSchemeRingedTopos B S hS T)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L)) :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((representedModulePushforward B S hS T).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L)) :=
  have : HasSheafify (SmallEtale.topology B S hS (yoneda.obj T)) AddCommGrpCat.{u} :=
    SmallEtale.instHasSheafify B S hS _ _
  have : (SmallEtale.topology B S hS (yoneda.obj T)).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    SmallEtale.instWEqualsLocallyBijective B S hS _ _
  ⟨DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.kFlat_reindexMod_mapHomologicalComplex
      (SmallEtale.topology B S hS (yoneda.obj T)) (representedSmallEtaleEquivalence B S hS T)
      (show Sheaf (representedSchemeSmallEtaleTopology B S hS T) CommRingCat.{u} from
        (representedSchemeRingedTopos B S hS T).O) L hL.1,
    fun i ↦ DCAG.SheafOfModules.SiteEquivalenceDerivedTensor.isFlat_reindexMod_functor_obj
      (SmallEtale.topology B S hS (yoneda.obj T)) (representedSmallEtaleEquivalence B S hS T)
      (show Sheaf (representedSchemeSmallEtaleTopology B S hS T) CommRingCat.{u} from
        (representedSchemeRingedTopos B S hS T).O) (L.X i) (hL.2 i)⟩

/-- The functor `ε^*` takes K-flat complexes with flat terms on the small Zariski site of a scheme
`T` to K-flat complexes with flat terms on the algebraic space that `T` represents. -/
theorem isKFlat_representedAssociatedModule
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos.O)) ℤ)
    (hK : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((representedAssociatedModule B S hS T
            (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) := by
  have h₁ := isKFlat_associatedModule_mapHomologicalComplex B S hS T K hK
  have h₂ := isKFlat_representedModulePushforward_mapHomologicalComplex B S hS T _ h₁
  exact h₂

end KFlat

/-- Equal functors `F` and `G` give the same complexes `F(K)` and `G(K)`. -/
theorem mapHomologicalComplex_obj_congr {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    [Abelian C₁] [Abelian C₂] {F G : C₁ ⥤ C₂} [F.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] (h : F = G) (K : CochainComplex C₁ ℤ)
    (P : CochainComplex C₂ ℤ → Prop) :
    P ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ↔
      P ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  subst h
  rfl

section Derived

attribute [local instance 10000] HasDerivedCategory.standard

/-- The pullback of modules along the morphism of small étale ringed topoi of a morphism of
algebraic spaces is additive. -/
instance pullbackModules_smallEtaleRingedToposHom_additive {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) : (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.Additive :=
  RingedToposHom.pullbackModules_additive (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The pullback of modules along the morphism of small étale ringed topoi of `f` is
`AlgebraicGeometry.Space.modulePullback`. -/
theorem pullbackModules_eq_modulePullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules :
      Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2) =
      modulePullback B S hS f := by
  have h := RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
    (smallEtaleRingedToposHom B S hS f)
  unfold modulePullback smallEtaleRingedToposModulesHom
  congr 1

/-- The pullback of a complex along the morphism of small étale ringed topoi of `f` has
quasi-coherent cohomology if and only if its pullback by `AlgebraicGeometry.Space.modulePullback`
has. -/
theorem isQuasicoherentOnSite_homology_pullbackModules_iff {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (C : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedTopos B S hS Y).O)) ℤ) (i : ℤ) :
    ((((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj C).homology i).IsQuasicoherentOnSite ↔
      ((((modulePullback B S hS f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C).homology
        i).IsQuasicoherentOnSite :=
  @mapHomologicalComplex_obj_congr _ _ _ _ _ _ _ _
    (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
      (pullbackModules_smallEtaleRingedToposHom_additive B S hS f))
    (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ (modulePullback B S hS f)
      (modulePullback_additive f))
    (pullbackModules_eq_modulePullback B S hS f) C
    (fun M ↦ SheafOfModules.IsQuasicoherentOnSite (M.homology i))

/-- For a morphism `f` of algebraic spaces and a K-flat complex `P` with flat terms, `Lf^*P` is
represented by `f^*P`. -/
def derivedPullbackObjIsoOfIsKFlat {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (P : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedTopos B S hS Y).O)) ℤ)
    (hP : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS Y)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj P)) :
    (smallEtaleDerivedModulePullback B S hS f).obj (DerivedCategory.Q.obj P) ≅
      DerivedCategory.Q.obj
        (((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) :=
  have hres : DCAG.Cohomology.DerivedPullbackOfToposHom.HasResolutions
      (Y := smallEtaleRingedTopos B S hS Y)
      (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
        (Y := smallEtaleRingedTopos B S hS Y)) := fun N ↦ by
    obtain ⟨K, hK, t, ht⟩ :=
      DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat
        (Y := smallEtaleRingedTopos B S hS Y) N
    exact ⟨K, hK, t, ht⟩
  have := DCAG.Cohomology.DerivedPullbackOfToposHom.isIso_derivedPullbackComparison_app
    (smallEtaleRingedToposHom B S hS f) _ hres
    (DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackInvertsQuasiIso_isKFlat
      (smallEtaleRingedToposHom B S hS f)) _ hP
  (smallEtaleDerivedModulePullback B S hS f).mapIso
      ((DerivedCategory.quotientCompQhIso _).app P).symm ≪≫
    asIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj P)) ≪≫
    DerivedCategory.Qh.mapIso
      ((((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).app P).symm) ≪≫
    (DerivedCategory.quotientCompQhIso _).app _

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)

/-- The pullback of modules along the morphism of small étale ringed topoi of a morphism of
representable algebraic spaces preserves zero morphisms. -/
instance pullbackModules_representedSpaceMap_preservesZeroMorphisms :
    (smallEtaleRingedToposHom B S hS
      (representedSpaceMap B S hS g)).toModulesHom.pullbackModules.PreservesZeroMorphisms :=
  have := pullbackModules_smallEtaleRingedToposHom_additive B S hS (representedSpaceMap B S hS g)
  Functor.preservesZeroMorphisms_of_additive _

/-- The pullback of modules along a morphism of representable algebraic spaces preserves zero
morphisms. -/
instance modulePullback_representedSpaceMap_preservesZeroMorphisms :
    (modulePullback B S hS (representedSpaceMap B S hS g)).PreservesZeroMorphisms :=
  have := modulePullback_additive (representedSpaceMap B S hS g)
  Functor.preservesZeroMorphisms_of_additive _

/-- For a morphism `r : T' ⟶ T` of schemes in the big fppf site and the morphism `h` of algebraic
spaces that it represents, `h^*(ε^*𝓕) ≅ ε^*(r^*𝓕)`, naturally in the `𝒪_T`-module `𝓕`. -/
def representedAssociatedModulePullbackFunctorIso :
    representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T) ⋙
        modulePullback B S hS (representedSpaceMap B S hS g) ≅
      Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g) ⋙
        representedAssociatedModule B S hS T' (isAlgebraicSpace_yoneda B S hS T') :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (representedModuleEquivalencePullbackSquare B S hS g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (_root_.AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso
      (associatedBigEtaleSite B) g.left).symm _ ≪≫
    Functor.associator _ _ _

/-- The isomorphism `h^*(ε^*K) ≅ ε^*(r^*K)` for a complex `K` of `𝒪_T`-modules. -/
def representedAssociatedModulePullbackComplexIso
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos.O)) ℤ) :
    ((modulePullback B S hS (representedSpaceMap B S hS g)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        (((representedAssociatedModule B S hS T
            (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≅
      ((representedAssociatedModule B S hS T'
        (isAlgebraicSpace_yoneda B S hS T')).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) :=
  let sq := representedAssociatedModulePullbackFunctorIso B S hS g
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ sq.app (K.X i))
    (fun i j _ ↦ (sq.hom.naturality (K.d i j)).symm)

omit g in
/-- A complex with quasi-coherent cohomology on the algebraic space that `T` represents is
isomorphic in the derived category to `ε^*K` for a K-flat complex `K` of flat `𝒪_T`-modules with
quasi-coherent cohomology. -/
private theorem exists_kFlat_iso_representedAssociatedModule
    (P : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedTopos B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩).O)) ℤ)
    (hPq : ∀ j : ℤ, (P.homology j).IsQuasicoherentOnSite) :
    ∃ K : CochainComplex ((BigFppfOver.toScheme B S hS).obj T).Modules ℤ,
      DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
        (Y := ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos)
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ∧
      (∀ j : ℤ, (K.homology j).IsQuasicoherent) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj
        (((representedAssociatedModule B S hS T
          (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) := by
  have hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj T)
          (isAlgebraicSpace_yoneda B S hS T)).O))) (DerivedCategory.Q.obj P) := fun n ↦
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctorFactors _ n).app P).symm (hPq n)
  obtain ⟨ω, hω, ⟨e⟩⟩ := exists_representedDerivedAssociatedModule_iso B S hS T _ hE
  obtain ⟨K, k, hK, hKf, hk, -⟩ := DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution
    ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace (DerivedCategory.Q.objPreimage ω)
  have := hk
  let eK : DerivedCategory.Q.obj K ≅ ω :=
    asIso (DerivedCategory.Q.map k) ≪≫ DerivedCategory.Q.objObjPreimageIso ω
  exact ⟨K, ⟨hK, hKf⟩, fun j ↦ (SheafOfModules.isQuasicoherent _).prop_of_iso
      (((DerivedCategory.homologyFunctor _ j).mapIso eK).symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ j).app K) (hω j),
    ⟨e.symm ≪≫ (representedDerivedAssociatedModule B S hS T).mapIso eK.symm ≪≫
      (representedAssociatedModule B S hS T
        (isAlgebraicSpace_yoneda B S hS T)).mapDerivedCategoryFactors.app K⟩⟩

/-- For a morphism `g : T' ⟶ T` of schemes in the big fppf site and a K-flat complex `K` of flat
`𝒪_T`-modules with quasi-coherent cohomology, `g^*K` has quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_pullback_of_isKFlat
    (K : CochainComplex ((BigFppfOver.toScheme B S hS).obj T).Modules ℤ)
    (hK : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
    (hKq : ∀ j : ℤ, (K.homology j).IsQuasicoherent) (j : ℤ) :
    ((((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).homology j).IsQuasicoherent := by
  let e : ((Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map g)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ≅ ((RingedSpaceModuleAdjunction.modulePullback
      ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K :=
    HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (DCAG.ProjectiveBundleQuotients.pullbackIso
        ((BigFppfOver.toScheme B S hS).map g)).app (K.X i))
      (fun i j _ ↦ ((DCAG.ProjectiveBundleQuotients.pullbackIso
        ((BigFppfOver.toScheme B S hS).map g)).hom.naturality (K.d i j)).symm)
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso
    ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) j).mapIso e).symm
    (DCAG.Duality.isQuasicoherent_homology_modulePullback_of_kFlat
      ((BigFppfOver.toScheme B S hS).map g) K hK.1 hKq j)

/-- Let `h` be the morphism of algebraic spaces represented by `g : T' ⟶ T`.  For a K-flat complex
`K` of flat `𝒪_T`-modules with quasi-coherent cohomology, `h^*(ε^*K)` has quasi-coherent cohomology.
-/
private theorem isQuasicoherentOnSite_homology_pullbackModules_representedAssociatedModule
    (K : CochainComplex ((BigFppfOver.toScheme B S hS).obj T).Modules ℤ)
    (hK : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedTopos)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
    (hKq : ∀ j : ℤ, (K.homology j).IsQuasicoherent) (i : ℤ) :
    ((((smallEtaleRingedToposHom B S hS
        (representedSpaceMap B S hS g)).toModulesHom.pullbackModules.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (((representedAssociatedModule B S hS T
        (isAlgebraicSpace_yoneda B S hS T)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)).homology i).IsQuasicoherentOnSite := by
  refine (isQuasicoherentOnSite_homology_pullbackModules_iff B S hS
    (representedSpaceMap B S hS g) _ i).2 (SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) i).mapIso
        (representedAssociatedModulePullbackComplexIso B S hS g K)).symm ?_)
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((representedAssociatedModule B S hS T'
      (isAlgebraicSpace_yoneda B S hS T')).mapHomologicalComplexHomologyIso
        (ComplexShape.up ℤ) i).app _).symm
    (isQuasicoherentOnSite_representedAssociatedModule B S hS T' _ _
      (isQuasicoherent_homology_pullback_of_isKFlat B S hS g K hK hKq i))

/-- Let `h` be a morphism of representable algebraic spaces.  If `P` is a K-flat complex with flat
terms and quasi-coherent cohomology, then `h^*P` has quasi-coherent cohomology. -/
theorem isQuasicoherentOnSite_homology_pullbackModules_representedSpaceMap
    (P : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedTopos B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩).O)) ℤ)
    (hP : DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj P))
    (hPq : ∀ j : ℤ, (P.homology j).IsQuasicoherentOnSite) (i : ℤ) :
    ((((smallEtaleRingedToposHom B S hS
        (representedSpaceMap B S hS g)).toModulesHom.pullbackModules.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homology i).IsQuasicoherentOnSite := by
  obtain ⟨K, hK, hKq, ⟨e⟩⟩ := exists_kFlat_iso_representedAssociatedModule B S hS P hPq
  have := hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS
    (representedSpaceMap B S hS g)
  let e' := (derivedPullbackObjIsoOfIsKFlat B S hS (representedSpaceMap B S hS g) P hP).symm ≪≫
    (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).mapIso e ≪≫
    derivedPullbackObjIsoOfIsKFlat B S hS (representedSpaceMap B S hS g) _
      (isKFlat_representedAssociatedModule B S hS T K hK)
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((DerivedCategory.homologyFunctorFactors _ i).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso e'.symm ≪≫
        (DerivedCategory.homologyFunctorFactors _ i).app _)
    (isQuasicoherentOnSite_homology_pullbackModules_representedAssociatedModule B S hS g K hK hKq i)

end Derived

end AlgebraicGeometry.Space
