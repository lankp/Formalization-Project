/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedPullbackGeometricStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeStalks
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricDerivedStalk
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.TorAmplitude.Stalks
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.Independence

/-!
# The geometric stalk of a derived pullback on algebraic spaces

Let $g \colon X' \to X$ be a morphism of algebraic spaces, $\bar x'$ a geometric point of $X'$ and
$\bar x = g(\bar x')$. For $K$ in $D(X)$ there is an isomorphism $K_{\bar x} \otimes^L_{\mathcal
O_{X, \bar x}} \mathcal O_{X', \bar x'} \cong (Lg^*K)_{\bar x'}$.

## Main definitions

* `AlgebraicGeometry.Space.derivedPullbackGeometricStalkMap`: the map, natural in $K$.
* `AlgebraicGeometry.Space.derivedPullbackGeometricStalkIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.Space.isIso_derivedPullbackGeometricStalkMap`: the map is an isomorphism.
* `AlgebraicGeometry.Space.exists_kFlat_resolution_kFlat_geometricStalks`: a complex of modules has
  a K-flat resolution with K-flat geometric stalks.

## References

* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)

namespace AlgebraicGeometry.Space

universe u

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.ringSheaf
  CategoryTheory.sheafCompose

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS} {X' X : AlgebraicSpaces B S hS}

/-- The map of geometric stalks of the structure sheaves of a morphism $g$ is the ring map along
which the stalk of a pullback of modules is an extension of scalars. -/
theorem stalkStructureMap_hom_eq_smallEtaleStalkPullbackRingMap (g : X' ⟶ X)
    (x' : GeometricPoint B S hS X'.1) :
    (stalkStructureMap B S hS g x').hom = smallEtaleStalkPullbackRingMap B S hS g x' := by
  have h₁ := stalkStructureMapAsEtaleLocalRingMap_eq B S hS g x'
  have h₂ := pointStalkRingEquiv_comp_smallEtaleStalkPullbackRingMap B S hS g x'
  refine RingHom.ext fun z ↦ (pointStalkRingEquiv B S hS X' x').injective ?_
  have e₁ : pointStalkRingEquiv B S hS X' x' ((stalkStructureMap B S hS g x').hom z) =
      etaleLocalRingMap X'.2 g.hom x' (pointStalkRingEquiv B S hS X _ z) := by
    have := DFunLike.congr_fun h₁ (pointStalkRingEquiv B S hS X _ z)
    exact (congrArg (fun t ↦ pointStalkRingEquiv B S hS X' x' ((stalkStructureMap B S hS g x').hom
      t)) ((pointStalkRingEquiv B S hS X _).symm_apply_apply z).symm).trans this
  have e₂ : pointStalkRingEquiv B S hS X' x' (smallEtaleStalkPullbackRingMap B S hS g x' z) =
      etaleLocalRingMap X'.2 g.hom x' (pointStalkRingEquiv B S hS X _ z) :=
    DFunLike.congr_fun h₂ z
  exact e₁.trans e₂.symm

variable (g : X' ⟶ X) (x' : GeometricPoint B S hS X'.1)

/-- The derived extension of scalars along $\mathcal O_{X, g(\bar x')} \to \mathcal O_{X', \bar
x'}$. -/
abbrev geometricStalkDerivedExtension :
    CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{u, u, u, u + 1, u + 1}
      (stalkStructureMap B S hS g x').hom :=
  CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (stalkStructureMap B S hS g x').hom

/-- The functor $K \mapsto (g^*K)_{\bar x'}$ from the homotopy category of modules on $X$ to the
derived category. -/
abbrev pullbackGeometricStalkOnHomotopy :
    HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
        (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleCat.{u} (geometricStalkRing B S hS x')) :=
  smallEtaleModulePullbackOnHomotopy B S hS g ⋙ geometricDerivedStalk B S hS x'

/-- The natural map $(Lg^*K)_{\bar x'} \to (g^*K)_{\bar x'}$ for a complex $K$ of modules on $X$. -/
abbrev derivedPullbackGeometricStalkCounit :
    DerivedCategory.Qh ⋙ (smallEtaleDerivedModulePullback B S hS g ⋙
        geometricDerivedStalk B S hS x') ⟶
      pullbackGeometricStalkOnHomotopy g x' :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (smallEtaleDerivedModulePullbackComparison B S hS g)
    (geometricDerivedStalk B S hS x')

/-- The functor $K \mapsto (Lg^*K)_{\bar x'}$ is the left derived functor of $K \mapsto (g^*K)_{\bar
x'}$. -/
instance isLeftDerivedFunctor_derivedPullbackGeometricStalk :
    (smallEtaleDerivedModulePullback B S hS g ⋙
      geometricDerivedStalk B S hS x').IsLeftDerivedFunctor
      (derivedPullbackGeometricStalkCounit g x') (smallEtaleModuleQuasiIso B S hS X) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions
    (smallEtaleModuleQuasiIso B S hS X) (smallEtaleModuleKFlat B S hS X)
    (hasResolutions_isKFlat (Y := smallEtaleRingedTopos B S hS X))
    (smallEtaleModulePullbackOnHomotopy B S hS g)
    (pullbackInvertsQuasiIso_isKFlat (smallEtaleRingedToposHom B S hS g))
    DerivedCategory.Qh (smallEtaleDerivedModulePullback B S hS g)
    (smallEtaleDerivedModulePullbackComparison B S hS g) (geometricDerivedStalk B S hS x')

/-- For a complex $K$ of modules on $X$, the derived extension of scalars of the stalk of $K$ in
$D(X)$ is that of the stalk complex of $K$. -/
def derivedExtensionGeometricStalkComplexIso :
    HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⋙
        geometricDerivedStalk B S hS (geometricPointMap g.hom x') ⋙
          (geometricStalkDerivedExtension g x').functor ≅
      (DCAG.sheafModuleFiberOfCommRing
          (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x') X.2)
          (smallEtaleRingedTopos B S hS X).O).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⋙ (geometricStalkDerivedExtension g x').functor :=
  haveI := DCAG.instAdditiveSheafModuleFiberOfCommRing
    (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x') X.2) (smallEtaleRingedTopos B S hS X).O
  Functor.isoWhiskerRight
      (DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
      (geometricDerivedStalk B S hS (geometricPointMap g.hom x') ⋙
        (geometricStalkDerivedExtension g x').functor) ≪≫
    Functor.isoWhiskerRight (DCAG.sheafModuleFiberOfCommRing
        (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x') X.2)
        (smallEtaleRingedTopos B S hS X).O).mapDerivedCategoryFactors
      (geometricStalkDerivedExtension g x').functor

/-- For a complex $K$ of modules on $X$, the extension of scalars of the stalk complex of $K$ at
$g(\bar x')$ is the stalk of $g^*K$ at $\bar x'$ ([Stacks, Tag 05V5]). -/
def extensionGeometricStalkComplexIso :
    (DCAG.sheafModuleFiberOfCommRing
          (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x') X.2)
          (smallEtaleRingedTopos B S hS X).O).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexGeneral.{u, u, u, u + 1}
          (stalkStructureMap B S hS g x').hom ≅
      HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ pullbackGeometricStalkOnHomotopy g x' :=
  haveI := DCAG.instAdditiveSheafModuleFiberOfCommRing (etaleSitePoint B S hS X'.1 x' X'.2)
    (smallEtaleRingedTopos B S hS X').O
  haveI := DCAG.instAdditiveSheafModuleFiberOfCommRing
    (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x') X.2) (smallEtaleRingedTopos B S hS X).O
  eqToIso (congrArg (fun φ ↦ (DCAG.sheafModuleFiberOfCommRing
        (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x') X.2)
        (smallEtaleRingedTopos B S hS X).O).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          (ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q)
      (stalkStructureMap_hom_eq_smallEtaleStalkPullbackRingMap g x')) ≪≫
    Functor.isoWhiskerRight (pullbackStalkComplexNatIso g x').symm DerivedCategory.Q ≪≫
    Functor.isoWhiskerLeft
      ((smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules.mapHomologicalComplex
        (ComplexShape.up ℤ))
      (DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X'.1 x' X'.2)
        (smallEtaleRingedTopos B S hS X').O).mapDerivedCategoryFactors.symm ≪≫
    Functor.isoWhiskerLeft
      ((smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules.mapHomologicalComplex
        (ComplexShape.up ℤ)) (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso _).symm
        (geometricDerivedStalk B S hS x')) ≪≫
    Functor.isoWhiskerRight
      ((smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules.mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).symm (DerivedCategory.Qh ⋙ geometricDerivedStalk B S hS x')

/-- The natural map $K_{g(\bar x')} \otimes^L \mathcal O_{X', \bar x'} \to (g^*K)_{\bar x'}$ for a
complex $K$ of modules on $X$. -/
def derivedPullbackGeometricStalkComplexMap :
    HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⋙
        geometricDerivedStalk B S hS (geometricPointMap g.hom x') ⋙
          (geometricStalkDerivedExtension g x').functor ⟶
      HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ pullbackGeometricStalkOnHomotopy g x' :=
  (derivedExtensionGeometricStalkComplexIso g x').hom ≫
    Functor.whiskerLeft ((DCAG.sheafModuleFiberOfCommRing
        (etaleSitePoint B S hS X.1 (geometricPointMap g.hom x') X.2)
        (smallEtaleRingedTopos B S hS X).O).mapHomologicalComplex (ComplexShape.up ℤ))
      (geometricStalkDerivedExtension g x').comparison ≫
    (extensionGeometricStalkComplexIso g x').hom

/-- The map $K_{g(\bar x')} \otimes^L \mathcal O_{X', \bar x'} \to (g^*K)_{\bar x'}$ is an
isomorphism if the stalk complex of $K$ at $g(\bar x')$ is K-flat. -/
theorem isIso_derivedPullbackGeometricStalkComplexMap_app
    (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hst : (stalkComplex (geometricPointMap g.hom x') P).KFlat) :
    IsIso ((derivedPullbackGeometricStalkComplexMap g x').app P) := by
  have := (geometricStalkDerivedExtension g x').comparison_isIso_of_kFlat _ hst
  rw [derivedPullbackGeometricStalkComplexMap, NatTrans.comp_app, NatTrans.comp_app]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)

/-- The natural map $K_{g(\bar x')} \otimes^L \mathcal O_{X', \bar x'} \to (g^*K)_{\bar x'}$ on the
homotopy category of modules on $X$. -/
def derivedPullbackGeometricStalkHomotopyMap :
    DerivedCategory.Qh ⋙ (geometricDerivedStalk B S hS (geometricPointMap g.hom x') ⋙
        (geometricStalkDerivedExtension g x').functor) ⟶
      pullbackGeometricStalkOnHomotopy g x' :=
  CategoryTheory.Quotient.natTransLift _ (derivedPullbackGeometricStalkComplexMap g x')

/-- The natural map $K_{g(\bar x')} \otimes^L \mathcal O_{X', \bar x'} \to (Lg^*K)_{\bar x'}$ for
$K$ in $D(X)$. -/
def derivedPullbackGeometricStalkMap :
    geometricDerivedStalk B S hS (geometricPointMap g.hom x') ⋙
        (geometricStalkDerivedExtension g x').functor ⟶
      smallEtaleDerivedModulePullback B S hS g ⋙ geometricDerivedStalk B S hS x' :=
  (smallEtaleDerivedModulePullback B S hS g ⋙ geometricDerivedStalk B S hS x').leftDerivedLift
    (derivedPullbackGeometricStalkCounit g x') (smallEtaleModuleQuasiIso B S hS X) _
    (derivedPullbackGeometricStalkHomotopyMap g x')

/-- The composite $K_{g(\bar x')} \otimes^L \mathcal O_{X', \bar x'} \to (Lg^*K)_{\bar x'} \to
(g^*K)_{\bar x'}$ is the natural map for a complex $K$. -/
theorem derivedPullbackGeometricStalkMap_fac
    (K : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
      (ComplexShape.up ℤ)) :
    (derivedPullbackGeometricStalkMap g x').app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackGeometricStalkCounit g x').app K =
      (derivedPullbackGeometricStalkHomotopyMap g x').app K :=
  Functor.leftDerived_fac_app _ _ _ _ _ K

/-- The natural map on the homotopy category, for the class of a complex. -/
theorem derivedPullbackGeometricStalkHomotopyMap_app
    (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) :
    (derivedPullbackGeometricStalkHomotopyMap g x').app ((HomotopyCategory.quotient _ _).obj P) =
      (derivedPullbackGeometricStalkComplexMap g x').app P :=
  rfl

/-- The map $K_{g(\bar x')} \otimes^L \mathcal O_{X', \bar x'} \to (Lg^*K)_{\bar x'}$ is an
isomorphism if $K$ is a K-flat complex with flat terms whose stalk complex at $g(\bar x')$ is
K-flat. -/
theorem isIso_derivedPullbackGeometricStalkMap_app_of_kFlat
    (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hP : smallEtaleModuleKFlat B S hS X ((HomotopyCategory.quotient _ _).obj P))
    (hst : (stalkComplex (geometricPointMap g.hom x') P).KFlat) :
    IsIso ((derivedPullbackGeometricStalkMap g x').app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P))) := by
  have hc : IsIso ((derivedPullbackGeometricStalkCounit g x').app
      ((HomotopyCategory.quotient _ _).obj P)) := by
    have := isIso_smallEtaleDerivedModulePullbackComparison_app B S hS g _ hP
    rw [derivedPullbackGeometricStalkCounit, NatTrans.comp_app, Functor.whiskerRight_app]
    infer_instance
  have hm := isIso_derivedPullbackGeometricStalkComplexMap_app g x' P hst
  rw [← derivedPullbackGeometricStalkHomotopyMap_app,
    ← derivedPullbackGeometricStalkMap_fac g x' ((HomotopyCategory.quotient _ _).obj P)] at hm
  exact IsIso.of_isIso_comp_right _ ((derivedPullbackGeometricStalkCounit g x').app _)

/-- The geometric stalks of a sequential colimit of bounded above complexes of flat modules are
K-flat. -/
private theorem kFlat_stalkComplex_colimit
    (D : ℕ ⥤ CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    {c : Cocone D} (hc : IsColimit c) (hLE : ∀ n, ∃ b : ℤ, (D.obj n).IsStrictlyLE b)
    (hflat : ∀ (n : ℕ) (i : ℤ), AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) ((D.obj n).X i))
    (x : GeometricPoint B S hS X.1) : (stalkComplex x c.pt).KFlat := by
  let Φ : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) ⥤ _ :=
    DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O
  have : Φ.Additive := DCAG.additive_sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O
  have : PreservesColimitsOfSize.{0, 0} Φ :=
    DCAG.preservesColimits_sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O
  have := CochainComplex.KFlat.preservesColimit_mapHomologicalComplex D Φ
  have hstage (n : ℕ) : CochainComplex.KFlat.{u, u}
      ((D ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj n) := by
    obtain ⟨b, hb⟩ := hLE n
    exact kFlat_stalkComplex x (D.obj n) b hb (hflat n)
  exact CochainComplex.KFlat.of_iso
    ((colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitOfPreserves (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) hc))
    (CochainComplex.KFlat.kFlat_colimit.{u, 0, 0, u} _ hstage)

variable (X) in
/-- Every complex of modules on an algebraic space $X$ has a quasi-isomorphism from a K-flat complex
with flat terms, whose stalk at every geometric point is K-flat. -/
theorem exists_kFlat_resolution_kFlat_geometricStalks
    (M : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) :
    ∃ (P : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
      (s : P ⟶ M), QuasiIso s ∧
      smallEtaleModuleKFlat B S hS X ((HomotopyCategory.quotient _ _).obj P) ∧
      ∀ x : GeometricPoint B S hS X.1, (stalkComplex x P).KFlat := by
  obtain ⟨D, s, hLE, hflat, hqis, -⟩ :=
    DCAG.SheafOfModules.KFlatResolution.exists_resolution_colimit
      (smallEtaleRingedTopos B S hS X).O M
  have := DCAG.SheafOfModules.KFlatResolution.hasColimitsOfShape_nat
    (smallEtaleRingedTopos B S hS X).O
  exact ⟨colimit D, s, hqis,
    ⟨DCAG.SheafOfModules.KFlatResolution.kFlat_colimit_of_isStrictlyLE_of_isFlat _ D hLE
      hflat, DCAG.SheafOfModules.KFlatResolution.isFlat_colimit_X _ D hflat⟩,
    kFlat_stalkComplex_colimit D (colimit.isColimit D) hLE hflat⟩

/-- The map $K_{g(\bar x')} \otimes^L \mathcal O_{X', \bar x'} \to (Lg^*K)_{\bar x'}$ is an
isomorphism. -/
instance isIso_derivedPullbackGeometricStalkMap :
    IsIso (derivedPullbackGeometricStalkMap g x') := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  obtain ⟨M, ⟨e⟩⟩ : ∃ M : CochainComplex _ ℤ, Nonempty (DerivedCategory.Q.obj M ≅ K) :=
    ⟨_, ⟨(DerivedCategory.Q.objObjPreimageIso K)⟩⟩
  obtain ⟨P, s, hs, hP, hst⟩ := exists_kFlat_resolution_kFlat_geometricStalks X M
  have h₁ := isIso_derivedPullbackGeometricStalkMap_app_of_kFlat g x' P hP
    (hst (geometricPointMap g.hom x'))
  have e' : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P) ≅ K :=
    (DerivedCategory.quotientCompQhIso _).app P ≪≫ asIso (DerivedCategory.Q.map s) ≪≫ e
  exact (NatTrans.isIso_app_iff_of_iso _ e').1 h₁

/-- The isomorphism $K_{g(\bar x')} \otimes^L_{\mathcal O_{X, g(\bar x')}} \mathcal O_{X', \bar x'}
\cong (Lg^*K)_{\bar x'}$, natural in $K$. -/
def derivedPullbackGeometricStalkIso :
    geometricDerivedStalk B S hS (geometricPointMap g.hom x') ⋙
        (geometricStalkDerivedExtension g x').functor ≅
      smallEtaleDerivedModulePullback B S hS g ⋙ geometricDerivedStalk B S hS x' :=
  asIso (derivedPullbackGeometricStalkMap g x')

end AlgebraicGeometry.Space
