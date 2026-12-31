/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineDerivedBaseChangeComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedDerivedPullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSpaceMapComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackCompAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapMate
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewisePathComparison
public import Preliminaries.ModulesOnSites.ExtendScalarsCentral
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Composition of affine base change isomorphisms, up to a unit

For a commutative square `g₀' ≫ f₀ = f₀' ≫ g₀` of morphisms between objects of the big fppf site
with affine underlying schemes, the two ways of composing the affine base change isomorphisms
`Lg^* Φ_R ≅ Φ_{R'}(- ⊗ᴸ_R R')` of `AlgebraicGeometry.Space.representedAffineDerivedBaseChangeIso`
around the square agree up to multiplication by a unit of the ring of global functions of the last
corner, and so do the two composites of the underived isomorphisms `g^*(M^~) ≅ (R' ⊗_R M)^~`.

The comparisons are stated with target the modules over the structure sheaf of the small étale
ringed topos (`AlgebraicGeometry.Space.representedAffineToposAssociated` and the objects after it),
the spelling in which the derived pullback of algebraic spaces is formed.

## Main results

* `AlgebraicGeometry.Space.representedAffineDerivedBaseChangeIso_hom_app_comparison`: the derived
  isomorphism is computed on complexes by the underived one; in the ringed-topos spelling,
  `AlgebraicGeometry.Space.representedAffineToposDerivedBaseChangeIso_hom_app_comparison`.
* `AlgebraicGeometry.Space.exists_isUnit_representedAffinePath`: the two underived composites
  around the square differ by a unit.
* `AlgebraicGeometry.Space.unitCentralIso`: multiplication by a unit, as a central automorphism of
  `D(A)`.
* `AlgebraicGeometry.Space.representedAffineToposDerivedBaseChange_compat_of_path`: the derived base
  change isomorphisms compose around the square up to the same unit.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

/- The filtered colimits used to form the étale sheafification, through Mathlib's instance, so that
the derived categories of `𝒪`-modules below are spelled as in the files of the derived pullback. -/
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance] additive_extendScalars_representedAffineRingHom
  additive_pullbackModules_representedSpaceMap

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 6000] preadditiveSmallEtaleModules

section Edge

variable {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- **The affine base change isomorphism is induced by the underived one**: after the comparison
of derived extension of scalars, it is the comparison of the derived pullback followed by the
degreewise isomorphism `g^*(M^~) ≅ (R' ⊗_R M)^~`. -/
theorem representedAffineDerivedBaseChangeIso_hom_app_comparison
    (K : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ) :
    (representedAffineDerivedBaseChangeIso B S hS g).hom.app (DerivedCategory.Q.obj K) ≫
        (representedAffineDerivedAssociated B S hS U').map
          ((representedAffineDerivedExtension B S hS g).comparison.app K) =
      (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).map
          ((representedAffineDerivedAssociatedFactors B S hS U).hom.app K) ≫
        (smallEtaleDerivedModulePullbackComparison B S hS (representedSpaceMap B S hS g)).app
          ((representedAffineHomotopyAssociated B S hS U).obj K) ≫
        DerivedCategory.Qh.map ((representedAffineHomotopyPullbackIso B S hS g).hom.app K) ≫
        (representedAffineDerivedAssociatedFactors B S hS U').inv.app
          (((ModuleCat.extendScalars.{u, u, u}
            (representedAffineCommRingCatHom B S hS g).hom).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K) := by
  have h := Functor.leftDerived_fac_app _ ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (representedAffineDerivedExtension B S hS g).comparison
        (representedAffineDerivedAssociated B S hS U'))
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (representedAffineBaseChangeComparison B S hS g) K
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Category.id_comp] at h
  exact h.trans (representedAffineBaseChangeComparison_app B S hS g K)

end Edge

section Composition

variable {T'' T' T : BigFppfOver B S hS}

/-- The map of rings of global functions of a composite is the composite of the maps. -/
theorem representedAffineRingHom_comp (a : T'' ⟶ T') (b : T' ⟶ T) :
    (representedAffineCommRingCatHom B S hS (a ≫ b)).hom =
      (representedAffineCommRingCatHom B S hS a).hom.comp
        (representedAffineCommRingCatHom B S hS b).hom := by
  simp only [representedAffineCommRingCatHom, Functor.map_comp, Scheme.Hom.comp_appTop,
    CommRingCat.hom_comp]

end Composition

/-! ### The ringed-topos spelling

The associated module and its derived version, stated with target the modules over the structure
sheaf of the small étale ringed topos, which is the spelling of the derived pullback. -/

section Topos

/-- Pullback of modules along the morphisms `X ⟶ Y` of algebraic spaces, as a family of functors
indexed by the morphisms. -/
def smallEtaleModulePullbackFamily (X Y : AlgebraicSpaces B S hS) (f : X ⟶ Y) :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) :=
  DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f).toModulesHom

instance additive_smallEtaleModulePullbackFamily (X Y : AlgebraicSpaces B S hS) (f : X ⟶ Y) :
    (smallEtaleModulePullbackFamily B S hS X Y f).Additive :=
  pullbackModules_smallEtale_additive f

variable (W : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj W)]

/-- The associated module `M ↦ M^~`, in the ringed-topos spelling. -/
def representedAffineToposAssociated :
    ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩) :=
  representedAffineAssociated B S hS W

instance additive_representedAffineToposAssociated :
    (representedAffineToposAssociated B S hS W).Additive :=
  additive_representedAffineAssociated B S hS W

/-- The associated module is fully faithful, in the ringed-topos spelling. -/
def representedAffineToposAssociatedFullyFaithful :
    (representedAffineToposAssociated B S hS W).FullyFaithful :=
  representedAffineAssociatedFullyFaithful B S hS W

/-- The degreewise associated module in the homotopy category, in the ringed-topos spelling. -/
abbrev representedAffineToposHomotopyAssociated :
    CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) ℤ ⥤
      HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩)) (ComplexShape.up ℤ) :=
  (representedAffineToposAssociated B S hS W).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    HomotopyCategory.quotient _ _

/-- `Φ : D(R) ⥤ D(𝒪)`, in the ringed-topos spelling. -/
def representedAffineToposDerivedAssociated :
    DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩)) :=
  representedAffineDerivedAssociated B S hS W

/-- `Φ` on a localized complex is the localization of the degreewise associated module, in the
ringed-topos spelling. -/
def representedAffineToposDerivedFactors :
    DerivedCategory.Q ⋙ representedAffineToposDerivedAssociated B S hS W ≅
      representedAffineToposHomotopyAssociated B S hS W ⋙ DerivedCategory.Qh :=
  representedAffineDerivedAssociatedFactors B S hS W

end Topos

section ToposEdge

variable {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- `g^*(M^~) ≅ (R' ⊗_R M)^~`, in the ringed-topos spelling. -/
def representedAffineToposPullbackIso :
    representedAffineToposAssociated B S hS U ⋙
        DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
          (X := smallEtaleRingedTopos B S hS _)
          (Y := smallEtaleRingedTopos B S hS _)
          (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)).toModulesHom ≅
      ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS g).hom ⋙
        representedAffineToposAssociated B S hS U' :=
  representedAffineAssociatedPullbackIso B S hS g

/-- The degreewise pullback isomorphism of the homotopy categories is induced degreewise by
`AlgebraicGeometry.Space.representedAffineToposPullbackIso`. -/
theorem representedAffineHomotopyPullbackIso_hom_eq :
    (representedAffineHomotopyPullbackIso B S hS g).hom =
      (DCAG.Homology.homotopyEdgeIso (representedAffineToposPullbackIso B S hS g)).hom :=
  rfl

/-- The affine base change isomorphism `Lg^* Φ_R ≅ Φ_{R'}(- ⊗ᴸ_R R')`, in the ringed-topos
spelling. -/
def representedAffineToposDerivedBaseChangeIso :
    representedAffineToposDerivedAssociated B S hS U ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g) ≅
      (representedAffineDerivedExtension B S hS g).functor ⋙
        representedAffineToposDerivedAssociated B S hS U' :=
  representedAffineDerivedBaseChangeIso B S hS g

/-- `AlgebraicGeometry.Space.representedAffineDerivedBaseChangeIso_hom_app_comparison` in the
ringed-topos spelling. -/
theorem representedAffineToposDerivedBaseChangeIso_hom_app_comparison
    (K : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ) :
    (representedAffineToposDerivedBaseChangeIso B S hS g).hom.app (DerivedCategory.Q.obj K) ≫
        (representedAffineToposDerivedAssociated B S hS U').map
          ((representedAffineDerivedExtension B S hS g).comparison.app K) =
      (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).map
          ((representedAffineToposDerivedFactors B S hS U).hom.app K) ≫
        (smallEtaleDerivedModulePullbackComparison B S hS (representedSpaceMap B S hS g)).app
          ((representedAffineToposHomotopyAssociated B S hS U).obj K) ≫
        DerivedCategory.Qh.map ((DCAG.Homology.homotopyEdgeIso
          (representedAffineToposPullbackIso B S hS g)).hom.app K) ≫
        (representedAffineToposDerivedFactors B S hS U').inv.app
          (((ModuleCat.extendScalars.{u, u, u}
            (representedAffineCommRingCatHom B S hS g).hom).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K) := by
  have h := representedAffineDerivedBaseChangeIso_hom_app_comparison B S hS g K
  rw [representedAffineHomotopyPullbackIso_hom_eq] at h
  exact h

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] in
/-- Derived extension of scalars followed by `Φ_{R'}` is a left derived functor, in the
ringed-topos spelling. -/
theorem isLeftDerivedFunctor_representedAffineToposDerivedExtension_comp :
    ((representedAffineDerivedExtension B S hS g).functor ⋙
        representedAffineToposDerivedAssociated B S hS U').IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (representedAffineDerivedExtension B S hS g).comparison
          (representedAffineToposDerivedAssociated B S hS U'))
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
  isLeftDerivedFunctor_representedAffineDerivedExtension_comp B S hS g

end ToposEdge

section Square

variable {U V U' V' : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V')]
  (f₀ : U ⟶ V) (g₀ : V' ⟶ V) (f₀' : U' ⟶ V') (g₀' : U' ⟶ U) (w₀ : g₀' ≫ f₀ = f₀' ≫ g₀)

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V')] in
include w₀ in
/-- A commutative square of objects of the big fppf site gives a commutative square of represented
algebraic spaces. -/
theorem representedSpaceMap_square :
    representedSpaceMap B S hS g₀' ≫ representedSpaceMap B S hS f₀ =
      representedSpaceMap B S hS f₀' ≫ representedSpaceMap B S hS g₀ := by
  rw [representedSpaceMap_comp, w₀, ← representedSpaceMap_comp]

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj V')] in
include w₀ in
/-- For a commutative square `g₀' ≫ f₀ = f₀' ≫ g₀`, the composite of the ring maps of `f₀` and `g₀'`
is the ring map of `f₀' ≫ g₀`. -/
theorem representedAffineRingHom_square :
    (representedAffineCommRingCatHom B S hS g₀').hom.comp
        (representedAffineCommRingCatHom B S hS f₀).hom =
      (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom := by
  rw [← representedAffineRingHom_comp, w₀]

/-- The module-level comparison along the path through `V'`. -/
def representedAffinePathLeft :
    representedAffineToposAssociated B S hS V ⋙
      DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS _) (Y := smallEtaleRingedTopos B S hS _)
        (smallEtaleRingedToposHom B S hS
          (representedSpaceMap B S hS f₀' ≫ representedSpaceMap B S hS g₀)).toModulesHom ⟶
      ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom ⋙
        representedAffineToposAssociated B S hS U' :=
  DCAG.Homology.pathNatTrans (smallEtaleModulePullbackCompIso B S hS
      (representedSpaceMap B S hS f₀') (representedSpaceMap B S hS g₀))
    (representedAffineToposPullbackIso B S hS g₀)
    (representedAffineToposPullbackIso B S hS f₀')
    (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{u, u, u, u}
      (representedAffineCommRingCatHom B S hS g₀).hom
      (representedAffineCommRingCatHom B S hS f₀').hom
      (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom
      (representedAffineRingHom_comp B S hS f₀' g₀).symm)

instance isIso_representedAffinePathLeft : IsIso (representedAffinePathLeft B S hS g₀ f₀') :=
  have : IsIso (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{u, u, u, u}
      (representedAffineCommRingCatHom B S hS g₀).hom
      (representedAffineCommRingCatHom B S hS f₀').hom
      (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom
      (representedAffineRingHom_comp B S hS f₀' g₀).symm) := by
    unfold RingTheory.TorIndependence.extendScalarsCompInvOfEq
    infer_instance
  DCAG.Homology.isIso_pathNatTrans _ _ _ _

/-- The module-level comparison along the path through `U`, transported along the commutativity
of the square. -/
def representedAffinePathRight :
    representedAffineToposAssociated B S hS V ⋙
      DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS _) (Y := smallEtaleRingedTopos B S hS _)
        (smallEtaleRingedToposHom B S hS
          (representedSpaceMap B S hS f₀' ≫ representedSpaceMap B S hS g₀)).toModulesHom ⟶
      ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom ⋙
        representedAffineToposAssociated B S hS U' :=
  Functor.whiskerLeft (representedAffineToposAssociated B S hS V)
      (eqToHom (congrArg (smallEtaleModulePullbackFamily B S hS _ _)
        (representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀).symm)) ≫
    DCAG.Homology.pathNatTrans (smallEtaleModulePullbackCompIso B S hS
      (representedSpaceMap B S hS g₀') (representedSpaceMap B S hS f₀))
    (representedAffineToposPullbackIso B S hS f₀)
    (representedAffineToposPullbackIso B S hS g₀')
    (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{u, u, u, u}
      (representedAffineCommRingCatHom B S hS f₀).hom
      (representedAffineCommRingCatHom B S hS g₀').hom
      (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom
      (representedAffineRingHom_square B S hS f₀ g₀ f₀' g₀' w₀))

instance isIso_representedAffinePathRight :
    IsIso (representedAffinePathRight B S hS f₀ g₀ f₀' g₀' w₀) :=
  have : IsIso (RingTheory.TorIndependence.extendScalarsCompInvOfEq.{u, u, u, u}
      (representedAffineCommRingCatHom B S hS f₀).hom
      (representedAffineCommRingCatHom B S hS g₀').hom
      (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom
      (representedAffineRingHom_square B S hS f₀ g₀ f₀' g₀' w₀)) := by
    unfold RingTheory.TorIndependence.extendScalarsCompInvOfEq
    infer_instance
  @IsIso.comp_isIso _ _ _ _ _ _ _
    (Functor.isoWhiskerLeft (representedAffineToposAssociated B S hS V)
      (eqToIso (congrArg (smallEtaleModulePullbackFamily B S hS _ _)
        (representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀).symm))).isIso_hom
    (DCAG.Homology.isIso_pathNatTrans _ _ _ _)

/-- An endomorphism of the extension of scalars along `φ : R ⟶ A` is multiplication by an element of
`A`. -/
theorem _root_.ModuleCat.ExtendScalars.exists_natTrans_app_eq_smul {R A : Type u} [CommRing R]
    [CommRing A] (φ : R →+* A)
    (δ : ModuleCat.extendScalars.{u, u, u} φ ⟶ ModuleCat.extendScalars.{u, u, u} φ) :
    ∃ c : A, ∀ M, δ.app M = c • 𝟙 ((ModuleCat.extendScalars.{u, u, u} φ).obj M) := by
  obtain ⟨c, hc⟩ := ModuleCat.ExtendScalars.natTrans_app_eq_smul (f := φ)
    (P := (⊤ : ObjectProperty (ModuleCat.{u} R))) trivial
    (Functor.whiskerLeft (⊤ : ObjectProperty _).ι δ)
  exact ⟨c, fun M ↦ hc ⟨M, trivial⟩⟩

omit [IsAffine ((BigFppfOver.toScheme B S hS).obj V')] in
/-- A natural transformation `α` between the functors `M ↦ f'^*g^*(M^~)` and `M ↦ (A' ⊗_R M)^~` is
a scalar multiple of an isomorphism `β` between them. -/
theorem exists_app_eq_comp_map_smul
    (α β : representedAffineToposAssociated B S hS V ⋙
        DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
          (X := smallEtaleRingedTopos B S hS ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩)
          (Y := smallEtaleRingedTopos B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)
          (smallEtaleRingedToposHom B S hS
            (representedSpaceMap B S hS f₀' ≫ representedSpaceMap B S hS g₀)).toModulesHom ⟶
      ModuleCat.extendScalars.{u, u, u} (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom ⋙
        representedAffineToposAssociated B S hS U') (hβ : IsIso β) :
    ∃ c : Γ((BigFppfOver.toScheme B S hS).obj U', ⊤), ∀ M, α.app M =
      β.app M ≫ (representedAffineToposAssociated B S hS U').map (c • 𝟙 _) := by
  obtain ⟨δ, hδ⟩ := DCAG.Homology.exists_app_eq_comp_map
    (F₀ := representedAffineToposAssociated B S hS V)
    (F₂ := representedAffineToposAssociated B S hS U')
    (yc := ModuleCat.extendScalars.{u, u, u}
      (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom) α β hβ
    (representedAffineToposAssociatedFullyFaithful B S hS U')
  obtain ⟨c, hc⟩ := ModuleCat.ExtendScalars.exists_natTrans_app_eq_smul _ δ
  exact ⟨c, fun M ↦ (hδ M).trans (congrArg (CategoryStruct.comp (β.app M))
    (congrArg (representedAffineToposAssociated B S hS U').map (hc M)))⟩

/-- **The two module-level paths differ by a unit.** They are two isomorphisms `g'^* f^*` and
`f'^* g^*` of `M^~` with `(A' ⊗_R M)^~`. -/
theorem exists_isUnit_representedAffinePath :
    ∃ c : Γ((BigFppfOver.toScheme B S hS).obj U', ⊤), IsUnit c ∧
      ∀ M, (representedAffinePathLeft B S hS g₀ f₀').app M =
        (representedAffinePathRight B S hS f₀ g₀ f₀' g₀' w₀).app M ≫
          (representedAffineToposAssociated B S hS U').map (c • 𝟙 _) := by
  let hF := representedAffineToposAssociatedFullyFaithful B S hS U'
  obtain ⟨c, hc⟩ := exists_app_eq_comp_map_smul B S hS g₀ f₀'
    (representedAffinePathLeft B S hS g₀ f₀') (representedAffinePathRight B S hS f₀ g₀ f₀' g₀' w₀)
    (isIso_representedAffinePathRight B S hS f₀ g₀ f₀' g₀' w₀)
  obtain ⟨d, hd⟩ := exists_app_eq_comp_map_smul B S hS g₀ f₀'
    (representedAffinePathRight B S hS f₀ g₀ f₀' g₀' w₀) (representedAffinePathLeft B S hS g₀ f₀')
    (isIso_representedAffinePathLeft B S hS g₀ f₀')
  refine ⟨c, IsUnit.of_mul_eq_one (b := d) ?_, hc⟩
  let R := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
  have hLR : IsIso ((representedAffinePathLeft B S hS g₀ f₀').app R) :=
    @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (isIso_representedAffinePathLeft B S hS g₀ f₀') R
  have h₁ := (Category.comp_id _).trans
    ((hc R).trans ((eq_whisker (hd R) _).trans (Category.assoc _ _ _)))
  have h₂ := (@cancel_epi _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ hLR) _ _).1 h₁
  have h₃ : (d • 𝟙 _) ≫ (c • 𝟙 _) = 𝟙 ((ModuleCat.extendScalars.{u, u, u}
      (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom).obj R) :=
    hF.map_injective (((representedAffineToposAssociated B S hS U').map_comp _ _).trans
      (h₂.symm.trans ((representedAffineToposAssociated B S hS U').map_id _).symm))
  rw [Linear.smul_comp, Category.id_comp, smul_smul] at h₃
  rw [mul_comm]
  exact ModuleCat.ExtendScalars.eq_one_of_smul_id_eq_id _ h₃

/-- Multiplication by a scalar on the degreewise image of a complex is the degreewise image of
multiplication by the scalar. -/
theorem toCatCenter_app_mapHomologicalComplex {A : Type u} [CommRing A] {D : Type*} [Category D]
    [Preadditive D] (F : D ⥤ ModuleCat.{u} A) [F.Additive] (c : A) (K : CochainComplex D ℤ) :
    (Linear.toCatCenter A (CochainComplex (ModuleCat.{u} A) ℤ) c).app
        ((F.mapHomologicalComplex _).obj K) =
      (NatTrans.mapHomologicalComplex (c • 𝟙 F) (ComplexShape.up ℤ)).app K := by
  ext n
  simp

/-- Multiplication by a unit, as a central automorphism of `D(A)`. -/
def unitCentralIso {A : Type u} [CommRing A] (c : A) (hc : IsUnit c) :
    𝟭 (DerivedCategory (ModuleCat.{u} A)) ≅ 𝟭 _ where
  hom := (Linear.toCatCenter A _ c).asHom
  inv := (Linear.toCatCenter A _ (hc.unit⁻¹ : Aˣ)).asHom
  hom_inv_id := by
    ext X
    simp [smul_smul]
  inv_hom_id := by
    ext X
    simp [smul_smul]

/-- Multiplication by a unit `c` on `Φ(K)` is the image of multiplication by `c` on the complex
`K`. -/
theorem representedAffineToposDerivedFactors_inv_app_comp_map_unitCentralIso
    (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (c : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) (hc : IsUnit c)
    (K : CochainComplex (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) ℤ) :
    (representedAffineToposDerivedFactors B S hS U).inv.app K ≫
        (representedAffineToposDerivedAssociated B S hS U).map
          ((unitCentralIso c hc).hom.app (DerivedCategory.Q.obj K)) =
      DerivedCategory.Qh.map (((representedAffineToposAssociated B S hS U).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ HomotopyCategory.quotient _ _).map
        ((Linear.toCatCenter Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) _ c).asHom.app K)) ≫
        (representedAffineToposDerivedFactors B S hS U).inv.app K := by
  have h₁ : DerivedCategory.Q.map (c • 𝟙 K) =
      (unitCentralIso c hc).hom.app (DerivedCategory.Q.obj K) := by
    simp [unitCentralIso, Functor.map_smul]
  have h₂ := (representedAffineToposDerivedFactors B S hS U).inv.naturality (c • 𝟙 K)
  have h₃ := congrArg (representedAffineToposDerivedAssociated B S hS U).map h₁
  exact (congrArg (CategoryStruct.comp ((representedAffineToposDerivedFactors B S hS U).inv.app
    K)) h₃.symm).trans h₂.symm

include w₀ in
/-- **The affine base change isomorphisms compose around a square, up to a unit `c`**, as soon as
the two underived composites around the square differ by `c`. -/
theorem representedAffineToposDerivedBaseChange_compat_of_path
    (c : Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)) (hc : IsUnit c)
    (hpath : representedAffinePathLeft B S hS g₀ f₀' =
      representedAffinePathRight B S hS f₀ g₀ f₀' g₀' w₀ ≫
        Functor.whiskerRight (c • 𝟙 (ModuleCat.extendScalars.{u, u, u}
          (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom))
          (representedAffineToposAssociated B S hS U'))
    (N : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤))) :
    (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS f₀')).map
          ((representedAffineToposDerivedBaseChangeIso B S hS g₀).hom.app N) ≫
        (representedAffineToposDerivedBaseChangeIso B S hS f₀').hom.app
          ((representedAffineDerivedExtension B S hS g₀).functor.obj N) ≫
        (representedAffineToposDerivedAssociated B S hS U').map
          ((RingTheory.TorIndependence.totalDerivedExtensionScalarsCompOfEq
              (representedAffineCommRingCatHom B S hS g₀).hom
              (representedAffineCommRingCatHom B S hS f₀').hom
              (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom
              (representedAffineRingHom_comp B S hS f₀' g₀).symm).hom.app N) =
      (smallEtaleDerivedModulePullbackCompIso B S hS (representedSpaceMap B S hS f₀')
          (representedSpaceMap B S hS g₀)).hom.app
          ((representedAffineToposDerivedAssociated B S hS V).obj N) ≫
        (smallEtaleDerivedModulePullbackSquareIso B S hS (representedSpaceMap B S hS f₀)
          (representedSpaceMap B S hS g₀) (representedSpaceMap B S hS f₀')
          (representedSpaceMap B S hS g₀')
          (representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀)).inv.app
          ((representedAffineToposDerivedAssociated B S hS V).obj N) ≫
        (smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g₀')).map
          ((representedAffineToposDerivedBaseChangeIso B S hS f₀).hom.app N) ≫
        (representedAffineToposDerivedBaseChangeIso B S hS g₀').hom.app
          ((representedAffineDerivedExtension B S hS f₀).functor.obj N) ≫
        (representedAffineToposDerivedAssociated B S hS U').map
          ((RingTheory.TorIndependence.totalDerivedExtensionScalarsCompOfEq
              (representedAffineCommRingCatHom B S hS f₀).hom
              (representedAffineCommRingCatHom B S hS g₀').hom
              (representedAffineCommRingCatHom B S hS (f₀' ≫ g₀)).hom
              (representedAffineRingHom_square B S hS f₀ g₀ f₀' g₀' w₀)).hom.app N) ≫
        (representedAffineToposDerivedAssociated B S hS U').map
          ((unitCentralIso c hc).hom.app
            ((representedAffineDerivedExtension B S hS (f₀' ≫ g₀)).functor.obj N)) := by
  have := additive_smallEtaleModulePullbackFamily B S hS
    ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩
    ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
  have sq := representedSpaceMap_square B S hS f₀ g₀ f₀' g₀' w₀
  exact DCAG.Homology.paths_comp_eq_quotient
    (Ψ := smallEtaleModulePullbackFamily B S hS ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩
      ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩)
    (fun f ↦ smallEtaleDerivedModulePullback B S hS f)
    (fun f ↦ smallEtaleDerivedModulePullbackComparison B S hS f)
    sq (smallEtaleModulePullbackCompIso B S hS _ _) (smallEtaleModulePullbackCompIso B S hS _ _)
    (representedAffineToposPullbackIso B S hS g₀) (representedAffineToposPullbackIso B S hS f₀')
    (representedAffineToposPullbackIso B S hS f₀) (representedAffineToposPullbackIso B S hS g₀')
    _ _ (c • 𝟙 _) rfl rfl (smallEtaleUnderivedPullbackCompIso_eq B S hS _ _)
    (smallEtaleUnderivedPullbackCompIso_eq B S hS _ _)
    (g' := smallEtaleDerivedModulePullbackSquareIso B S hS _ _ _ _ sq)
    (γ' := smallEtaleUnderivedPullbackSquareIso B S hS _ _ _ _ sq)
    (t := (unitCentralIso c hc).hom)
    (τ := (Linear.toCatCenter Γ((BigFppfOver.toScheme B S hS).obj U', ⊤) _ c).asHom) _
    (isLeftDerivedFunctor_representedAffineToposDerivedExtension_comp B S hS (f₀' ≫ g₀))
    (representedAffineToposDerivedFactors_inv_app_comp_map_unitCentralIso B S hS U' c hc)
    (smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS _ _)
    (smallEtaleDerivedModulePullbackCompIso_hom_app_comparison B S hS _ _)
    (toCatCenter_app_mapHomologicalComplex _ c) (DCAG.Homology.app_eq_of_pathNatTrans_eq
      (Ψ := smallEtaleModulePullbackFamily B S hS _ _) sq _ _ _ _ _ _ _ _ _ hpath)
    (RingTheory.TorIndependence.totalDerivedExtensionScalarsCompOfEq_hom_app_comparison _ _ _ _)
    (representedAffineToposDerivedBaseChangeIso_hom_app_comparison B S hS g₀)
    (representedAffineToposDerivedBaseChangeIso_hom_app_comparison B S hS f₀')
    (RingTheory.TorIndependence.totalDerivedExtensionScalarsCompOfEq_hom_app_comparison _ _ _ _)
    (representedAffineToposDerivedBaseChangeIso_hom_app_comparison B S hS f₀)
    (representedAffineToposDerivedBaseChangeIso_hom_app_comparison B S hS g₀') N

end Square

end AlgebraicGeometry.Space

end
