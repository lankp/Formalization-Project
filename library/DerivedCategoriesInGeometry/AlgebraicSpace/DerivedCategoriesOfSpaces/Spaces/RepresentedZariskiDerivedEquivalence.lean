/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiDerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDirectImage
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint

/-!
# The equivalence of `D_QCoh` of a scheme and of the algebraic space it represents

Let `X` be the algebraic space represented by a scheme `X₀` and `ε` the morphism from the small
étale ringed topos of `X` to the Zariski ringed topos of `X₀`. The functor `ε^*` is exact. For a
K-injective complex `I` with quasi-coherent cohomology, `H^q(ε_* I) = ε_* H^q(I)`. So `Lε^*` and
`Rε_*` are inverse equivalences of the categories `D_QCoh`.

## Main results

* `AlgebraicGeometry.Space.isIso_representedZariskiDerivedPullbackComparison`: `Lε^*` is given by
  `ε^*`.
* `AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_counit_app`,
  `AlgebraicGeometry.Space.isIso_representedZariskiDerivedAdjunction_unit_app`: the unit and the
  counit of `Lε^* ⊣ Rε_*` are isomorphisms on `D_QCoh`.
* `AlgebraicGeometry.Space.representedZariskiQuasicoherentDerivedEquivalence`: the equivalence.

## References

* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0FPI](https://stacks.math.columbia.edu/tag/0FPI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPushforward (pullbackAdjPushforwardMapHomotopy pushforwardMapHomotopy)
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy sourceQuasiIso)

universe u

open AlgebraicGeometry AlgebraicGeometry.RingedToposHom DCAG.Cohomology.HypercohomologyEdge

namespace DCAG.Cohomology.DerivedPullbackOfToposHom

attribute [local instance 10000] HasDerivedCategory.standard

universe v₁ u₁ w₁ v₂ u₂ w₂

variable {X : RingedTopos.{v₁, u₁, w₁}} {Y : RingedTopos.{v₂, u₂, w₂}}
  [X.J.HasSheafCompose (forget RingCat.{w₁})] [Y.J.HasSheafCompose (forget RingCat.{w₂})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w₂})]
  [HasSheafify X.J AddCommGrpCat.{w₁}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
  [HasSheafify Y.J AddCommGrpCat.{w₂}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₂}]
  [HasSheafify X.J (Type w₁)] [HasSheafify Y.J (Type w₂)]

attribute [local instance] pushforwardModules_preservesFiniteLimits
  pullbackModules_preservesFiniteColimits

omit [HasSheafify X.J (Type w₁)] [HasSheafify Y.J (Type w₂)] in
/-- Let `f` be a morphism of ringed topoi with `f^*` exact and `I` a complex. If the maps `H^n(f_*
I) ⟶ f_* H^n(I)` and `f^* f_* H^n(I) ⟶ H^n(I)` are isomorphisms for all `n`, then `f^* f_* I ⟶ I` is
a quasi-isomorphism. -/
theorem isIso_Qh_map_pullbackAdjPushforwardMapHomotopy_counit_app (f : RingedToposHom X Y)
    (hf : PreservesFiniteLimits f.toModulesHom.pullbackModules)
    (I : CochainComplex
      (SheafOfModules.{w₁} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))) ℤ)
    (h₁ : ∀ n, IsIso (HomologyComparison.homologyComparison (pushforwardModules f) I n))
    (h₂ : ∀ n, IsIso ((pullbackAdjPushforwardModules f).counit.app (I.homology n))) :
    IsIso (DerivedCategory.Qh.map ((pullbackAdjPushforwardMapHomotopy f).counit.app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) :=
  have := hf
  Adjunction.isIso_Qh_map_mapHomotopyCategory_counit_app_adjunctionCounitHomology
    (pullbackAdjPushforwardModules f) I
    (Adjunction.quasiIso_mapHomologicalComplex_counit_app_adjunctionCounitHomology
      (pullbackAdjPushforwardModules f) I h₁ h₂)

end DCAG.Cohomology.DerivedPullbackOfToposHom

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The functor `ε^*` preserves finite limits. -/
instance preservesFiniteLimits_representedZariskiModulePullback :
    PreservesFiniteLimits
      (representedZariskiModulePullback B S hS U) :=
  ((exactFunctor_iff _).1
    (representedZariskiModulePullback_exact B S hS U)).1

/-- The functor `ε^*` preserves finite colimits. -/
instance preservesFiniteColimits_representedZariskiModulePullback :
    PreservesFiniteColimits
      (representedZariskiModulePullback B S hS U) :=
  ((exactFunctor_iff _).1
    (representedZariskiModulePullback_exact B S hS U)).2

/-- The functor `ε^*` is additive. -/
instance additive_representedZariskiModulePullback :
    (representedZariskiModulePullback B S hS U).Additive :=
  RingedToposHom.pullbackModules_additive
    (representedZariskiRingedToposHom B S hS U)

section

attribute [local instance 5000] SheafOfModules.instAbelian

/-- The functor `ε^*` on complexes preserves quasi-isomorphisms. -/
theorem quasiIso_isInvertedBy_representedZariskiPullbackOnHomotopy :
    MorphismProperty.IsInvertedBy
      (quasiIsoTarget
        (Y := (representedScheme B S hS U).zariskiRingedTopos))
      (pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS (representedSpace U))
        (Y := (representedScheme B S hS U).zariskiRingedTopos)
        (representedZariskiRingedToposHom B S hS U)) := by
  intro K L f hf
  obtain ⟨K₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨L₀, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
  obtain ⟨f₀, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective f
  have hf' : QuasiIso f₀ := (HomotopyCategory.quotient_map_mem_quasiIso_iff f₀).1 hf
  have : QuasiIso ((Functor.mapHomologicalComplex
      (representedZariskiModulePullback B S hS U)
      (ComplexShape.up ℤ)).map f₀) := inferInstance
  have h₁ := (Functor.mapHomotopyCategoryFactors
    (representedZariskiModulePullback B S hS U)
    (ComplexShape.up ℤ)).hom.naturality f₀
  dsimp only [Functor.comp_map] at h₁
  change IsIso (DerivedCategory.Qh.map
    (((representedZariskiModulePullback B S hS U).mapHomotopyCategory
      (ComplexShape.up ℤ)).map ((HomotopyCategory.quotient _ _).map f₀)))
  have h₂ : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
      ((Functor.mapHomologicalComplex
        (representedZariskiModulePullback B S hS U)
        (ComplexShape.up ℤ)).map f₀))) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 this)
  rw [← IsIso.eq_comp_inv] at h₁
  rw [h₁, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The derived pullback along `ε` exists. -/
instance hasLeftDerivedFunctor_representedZariskiPullbackOnHomotopy :
    Functor.HasLeftDerivedFunctor
      (pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS (representedSpace U))
        (Y := (representedScheme B S hS U).zariskiRingedTopos)
        (representedZariskiRingedToposHom B S hS U))
      (quasiIsoTarget
        (Y := (representedScheme B S hS U).zariskiRingedTopos)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := (representedScheme B S hS U).zariskiRingedTopos)
    (representedZariskiRingedToposHom B S hS U)

/-- The map `Lε^* K ⟶ ε^* K` is an isomorphism for every complex `K`. -/
instance isIso_representedZariskiDerivedPullbackComparison :
    IsIso (derivedPullbackComparison (X := smallEtaleRingedTopos B S hS (representedSpace U))
      (Y := (representedScheme B S hS U).zariskiRingedTopos)
      (representedZariskiRingedToposHom B S hS U)) :=
  Functor.isIso_of_isLeftDerivedFunctor_of_inverts _ _
    (quasiIso_isInvertedBy_representedZariskiPullbackOnHomotopy B S hS U)

/-- The derived pullback `Lε^*`. -/
abbrev representedZariskiDerivedPullback :=
  derivedPullback (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := (representedScheme B S hS U).zariskiRingedTopos)
    (representedZariskiRingedToposHom B S hS U)

/-- The functor `Lε^*` is the functor on derived categories given by the exact functor `ε^*`. -/
def representedZariskiDerivedPullbackIso :
    representedZariskiDerivedPullback B S hS U ≅
      Functor.mapDerivedCategory
        (representedZariskiModulePullback B S hS U) :=
  (Localization.whiskeringLeftFunctor' DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) _).preimageIso
    (@asIso _ _ _ _ (derivedPullbackComparison
      (X := smallEtaleRingedTopos B S hS (representedSpace U))
      (Y := (representedScheme B S hS U).zariskiRingedTopos)
      (representedZariskiRingedToposHom B S hS U))
      (isIso_representedZariskiDerivedPullbackComparison B S hS U) ≪≫
      ((representedZariskiModulePullback B S hS U)
        |>.mapDerivedCategoryFactorsh).symm)

/-- The cohomology of `Lε^* K` is `ε^*` of that of `K`. -/
def representedZariskiDerivedPullbackHomologyIso (q : ℤ) :
    representedZariskiDerivedPullback B S hS U ⋙ DerivedCategory.homologyFunctor _ q ≅
      DerivedCategory.homologyFunctor _ q ⋙
        representedZariskiModulePullback B S hS U :=
  Functor.isoWhiskerRight (representedZariskiDerivedPullbackIso B S hS U) _ ≪≫
    (representedZariskiModulePullback B S hS U
      |>.mapDerivedCategoryHomologyIso q)

end

/-- The modules on the small étale ringed topos of the algebraic space of a scheme form a
Grothendieck abelian category. -/
instance isGrothendieckAbelian_representedSpaceModules :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u + 1, u, u}
        (smallEtaleRingedTopos B S hS (representedSpace U)).O)) :=
  isGrothendieckAbelian_ringedToposStructureRingSheaf B S hS (representedSpace U)

/-- The derived direct image `Rε_*`. -/
abbrev representedZariskiDerivedPushforward :=
  derivedPushforward.{u, u, u, u + 1, u, u}
    (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := (representedScheme B S hS U).zariskiRingedTopos)
    (representedZariskiRingedToposHom B S hS U)

/-- The adjunction `Lε^* ⊣ Rε_*`. -/
abbrev representedZariskiDerivedAdjunction :
    representedZariskiDerivedPullback B S hS U ⊣ representedZariskiDerivedPushforward B S hS U :=
  derivedAdjunction.{u, u + 1, u, u, u, u}
    (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := (representedScheme B S hS U).zariskiRingedTopos)
    (representedZariskiRingedToposHom B S hS U)

section

attribute [local instance 5000] SheafOfModules.instAbelian

/-- For a K-injective complex `I` with quasi-coherent cohomology, `ε^* ε_* I ⟶ I` is a
quasi-isomorphism. -/
theorem isIso_Qh_map_representedZariskiMapHomotopyCounit_app
    (I : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (representedSpace U))) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ q : ℤ, (I.homology q).IsQuasicoherentOnSite) :
    IsIso (DerivedCategory.Qh.map ((pullbackAdjPushforwardMapHomotopy
      (representedZariskiRingedToposHom B S hS U)).counit.app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) := by
  refine isIso_Qh_map_pullbackAdjPushforwardMapHomotopy_counit_app
    (representedZariskiRingedToposHom B S hS U)
    (preservesFiniteLimits_representedZariskiModulePullback B S hS U) I ?_ ?_
  · intro q
    exact isIso_homologyComparison_representedZariskiModulePushforward_representedZariskiDirectImage
      B S hS U I hI hqc q
  · intro q
    exact isIso_representedZariskiModuleAdjunction_counit_app
      B S hS U (I.homology q) (hqc q)

/-- For a K-injective complex `I`, the map `ε_* I ⟶ Rε_* I` is an isomorphism. -/
theorem isIso_representedZariskiDerivedPushforwardUnit_app_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (representedSpace U))) ℤ)
    (hI : I.IsKInjective) :
    IsIso ((Functor.totalRightDerivedUnit
      (pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS (representedSpace U))
        (Y := (representedScheme B S hS U).zariskiRingedTopos)
        (representedZariskiRingedToposHom B S hS U))
      DerivedCategory.Qh (sourceQuasiIso (smallEtaleRingedTopos B S hS (representedSpace U)))).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
  DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective
    (pushforwardOnHomotopy (X := smallEtaleRingedTopos B S hS (representedSpace U))
      (Y := (representedScheme B S hS U).zariskiRingedTopos)
      (representedZariskiRingedToposHom B S hS U))
    DerivedCategory.Qh (representedZariskiDerivedPushforward B S hS U)
    (Functor.totalRightDerivedUnit _ _ _) I hI

/-- For a K-injective complex `I` with quasi-coherent cohomology, `Lε^* Rε_* I ⟶ I` is an
isomorphism. -/
theorem isIso_representedZariskiDerivedAdjunction_counit_app_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (representedSpace U))) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ q : ℤ, (I.homology q).IsQuasicoherentOnSite) :
    IsIso ((representedZariskiDerivedAdjunction B S hS U).counit.app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))) := by
  have hfac := derivedAdjunction_counit_fac
    (X := smallEtaleRingedTopos B S hS (representedSpace U))
    (Y := (representedScheme B S hS U).zariskiRingedTopos)
    (representedZariskiRingedToposHom B S hS U)
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)
  refine @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ ?_ ?_ hfac
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _
      (isIso_representedZariskiDerivedPushforwardUnit_app_of_isKInjective B S hS U I hI)
  · refine IsIso.comp_isIso' ?_ ?_
    · exact NatIso.isIso_app_of_isIso _ _
    · exact isIso_Qh_map_representedZariskiMapHomotopyCounit_app B S hS U I hI hqc

/-- If an object of the derived category has quasi-coherent cohomology, then so does every complex
that represents it. -/
theorem isQuasicoherentOnSite_homology_of_iso
    (I : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (representedSpace U))) ℤ)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (representedSpace U))))
    (e : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I) ≅ E)
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor _ q).obj E).IsQuasicoherentOnSite) (q : ℤ) :
    (I.homology q).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (((HomotopyCategory.homologyFunctorFactors _ (ComplexShape.up ℤ) q).app I).symm ≪≫
      ((DerivedCategory.homologyFunctorFactorsh _ q).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ q).mapIso e).symm (hE q)

/-- The map `Lε^* Rε_* E ⟶ E` is an isomorphism for every `E` in `D_QCoh(𝒪_X)`. -/
theorem isIso_representedZariskiDerivedAdjunction_counit_app
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (representedSpace U))))
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor _ q).obj E).IsQuasicoherentOnSite) :
    IsIso ((representedZariskiDerivedAdjunction B S hS U).counit.app E) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := DCAG.Cohomology.UnboundedComplexes.exists_isKInjective_iso
    DerivedCategory.Qh E
  exact (NatTrans.isIso_app_iff_of_iso _ e).1
    (isIso_representedZariskiDerivedAdjunction_counit_app_of_isKInjective B S hS U I hI
      (isQuasicoherentOnSite_homology_of_iso B S hS U I E e hE))

/-- The functor `ε^*` reflects isomorphisms of quasi-coherent modules. -/
theorem isIso_of_isIso_representedZariskiModulePullback_map
    {F F' : (representedScheme B S hS U).Modules}
    (hF : F.IsQuasicoherent) (hF' : F'.IsQuasicoherent) (g : F ⟶ F')
    (hg : IsIso
      ((representedZariskiModulePullback B S hS U).map g)) :
    IsIso g := by
  obtain ⟨g', hg'⟩ :=
    (bijective_representedZariskiModulePullback_map
      B S hS U hF' hF).2
      (inv ((representedZariskiModulePullback B S hS U).map g))
  have hg'' : (representedZariskiModulePullback B S hS U).map g' =
      inv ((representedZariskiModulePullback B S hS U).map g) := hg'
  refine ⟨g',
    (bijective_representedZariskiModulePullback_map
      B S hS U hF hF).1 ?_,
    (bijective_representedZariskiModulePullback_map
      B S hS U hF' hF').1 ?_⟩
  · have h₁ :=
      (representedZariskiModulePullback B S hS U).map_comp g g'
    rw [hg'', IsIso.hom_inv_id] at h₁
    exact h₁.trans
      ((representedZariskiModulePullback B S hS U).map_id F).symm
  · have h₁ :=
      (representedZariskiModulePullback B S hS U).map_comp g' g
    rw [hg'', IsIso.inv_hom_id] at h₁
    exact h₁.trans
      ((representedZariskiModulePullback B S hS U).map_id F').symm

/-- For a K-injective complex `I` with quasi-coherent cohomology, `Rε_* I` has quasi-coherent
cohomology. -/
theorem isQuasicoherent_homology_representedZariskiDerivedPushforward_obj_of_isKInjective
    (I : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (representedSpace U))) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ q : ℤ, (I.homology q).IsQuasicoherentOnSite) (q : ℤ) :
    ((DerivedCategory.homologyFunctor _ q).obj ((representedZariskiDerivedPushforward B S hS U).obj
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        I)))).IsQuasicoherent := by
  have hu := isIso_representedZariskiDerivedPushforwardUnit_app_of_isKInjective B S hS U I hI
  have hθ :=
    isIso_homologyComparison_representedZariskiModulePushforward_representedZariskiDirectImage
      B S hS U I hI hqc q
  exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _)
    ((asIso (HomologyComparison.homologyComparison
        (representedZariskiModulePushforward B S hS U) I q)).symm ≪≫
      ((HomotopyCategory.homologyFunctorFactors _ (ComplexShape.up ℤ) q).app _).symm ≪≫
      ((DerivedCategory.homologyFunctorFactorsh _ q).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ q).mapIso (@asIso _ _ _ _ _ hu))
    (isQuasicoherent_representedZariskiModulePushforward_obj
      B S hS U _ (hqc q))

/-- The functor `Rε_*` maps `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_{X₀})`. -/
theorem isQuasicoherent_homology_representedZariskiDerivedPushforward_obj
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (representedSpace U))))
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor _ q).obj E).IsQuasicoherentOnSite) (q : ℤ) :
    ((DerivedCategory.homologyFunctor _ q).obj
      ((representedZariskiDerivedPushforward B S hS U).obj E)).IsQuasicoherent := by
  obtain ⟨I, hI, ⟨e⟩⟩ := DCAG.Cohomology.UnboundedComplexes.exists_isKInjective_iso
    DerivedCategory.Qh E
  exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _)
    ((DerivedCategory.homologyFunctor _ q).mapIso
      ((representedZariskiDerivedPushforward B S hS U).mapIso e))
    (isQuasicoherent_homology_representedZariskiDerivedPushforward_obj_of_isKInjective B S hS U I hI
      (isQuasicoherentOnSite_homology_of_iso B S hS U I E e hE) q)

/-- The functor `Lε^*` maps `D_QCoh(𝒪_{X₀})` to `D_QCoh(𝒪_X)`. -/
theorem isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj
    (F : DerivedCategory (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
      (J := (representedScheme B S hS U).zariskiRingedTopos.J)
      (representedScheme B S hS U).zariskiRingedTopos.O))))
    (hF : ∀ q : ℤ, ((DerivedCategory.homologyFunctor _ q).obj F).IsQuasicoherent) (q : ℤ) :
    ((DerivedCategory.homologyFunctor _ q).obj
      ((representedZariskiDerivedPullback B S hS U).obj F)).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((representedZariskiDerivedPullbackHomologyIso B S hS U q).app F).symm
    (isQuasicoherentOnSite_representedZariskiModulePullback_obj
      B S hS U _ (hF q))

/-- The map `F ⟶ Rε_* Lε^* F` is an isomorphism for every `F` in `D_QCoh(𝒪_{X₀})`. -/
theorem isIso_representedZariskiDerivedAdjunction_unit_app
    (F : DerivedCategory (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
      (J := (representedScheme B S hS U).zariskiRingedTopos.J)
      (representedScheme B S hS U).zariskiRingedTopos.O))))
    (hF : ∀ q : ℤ, ((DerivedCategory.homologyFunctor _ q).obj F).IsQuasicoherent) :
    IsIso ((representedZariskiDerivedAdjunction B S hS U).unit.app F) := by
  have hLF := isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj B S hS U F hF
  have hc := isIso_representedZariskiDerivedAdjunction_counit_app B S hS U _ hLF
  have ht := (representedZariskiDerivedAdjunction B S hS U).left_triangle_components F
  have hm : IsIso ((representedZariskiDerivedPullback B S hS U).map
      ((representedZariskiDerivedAdjunction B S hS U).unit.app F)) := by
    have : IsIso ((representedZariskiDerivedPullback B S hS U).map
        ((representedZariskiDerivedAdjunction B S hS U).unit.app F) ≫
        (representedZariskiDerivedAdjunction B S hS U).counit.app
          ((representedZariskiDerivedPullback B S hS U).obj F)) := by
      rw [ht]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _
      ((representedZariskiDerivedAdjunction B S hS U).counit.app
        ((representedZariskiDerivedPullback B S hS U).obj F))
  refine (DerivedCategory.isIso_iff _ _).2 fun q => ?_
  have hq : IsIso ((representedZariskiModulePullback B S hS U).map
      ((DerivedCategory.homologyFunctor _ q).map
        ((representedZariskiDerivedAdjunction B S hS U).unit.app F))) :=
    (NatIso.isIso_map_iff (representedZariskiDerivedPullbackHomologyIso B S hS U q) _).1
      (Functor.map_isIso (DerivedCategory.homologyFunctor _ q) _)
  exact isIso_of_isIso_representedZariskiModulePullback_map B S hS U (hF q)
    (isQuasicoherent_homology_representedZariskiDerivedPushforward_obj B S hS U _ hLF q) _ hq

/-- The functor `Lε^* : D_QCoh(𝒪_{X₀}) ⥤ D_QCoh(𝒪_X)`. -/
def representedZariskiQuasicoherentDerivedPullback :
    DCAG.Duality.quasiCoherentDerivedCategory
        (representedScheme B S hS U) ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS (representedSpace U).1
        (representedSpace U).2 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ representedZariskiDerivedPullback B S hS U)
    (fun F => isQuasicoherentOnSite_homology_representedZariskiDerivedPullback_obj B S hS U F.obj
      F.property)

/-- The functor `Rε_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_{X₀})`. -/
def representedZariskiQuasicoherentDerivedPushforward :
    QuasicoherentDerivedCategory.{u, u} B S hS (representedSpace U).1
        (representedSpace U).2 ⥤
      DCAG.Duality.quasiCoherentDerivedCategory
        (representedScheme B S hS U) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ representedZariskiDerivedPushforward B S hS U)
    (fun E => isQuasicoherent_homology_representedZariskiDerivedPushforward_obj B S hS U E.obj
      E.property)

/-- The functors `Lε^*` and `Rε_*` are inverse equivalences of `D_QCoh(𝒪_{X₀})` and `D_QCoh(𝒪_X)`.
-/
def representedZariskiQuasicoherentDerivedEquivalence :
    DCAG.Duality.quasiCoherentDerivedCategory
        (representedScheme B S hS U) ≌
      QuasicoherentDerivedCategory.{u, u} B S hS (representedSpace U).1
        (representedSpace U).2 :=
  CategoryTheory.Equivalence.mk (representedZariskiQuasicoherentDerivedPullback B S hS U)
    (representedZariskiQuasicoherentDerivedPushforward B S hS U)
    (NatIso.ofComponents
      (fun F => ObjectProperty.isoMk _ (@asIso _ _ _ _
        ((representedZariskiDerivedAdjunction B S hS U).unit.app F.obj)
        (isIso_representedZariskiDerivedAdjunction_unit_app B S hS U F.obj F.property)))
      (fun φ => ObjectProperty.hom_ext _
        ((representedZariskiDerivedAdjunction B S hS U).unit.naturality φ.hom)))
    (NatIso.ofComponents
      (fun E => ObjectProperty.isoMk _ (@asIso _ _ _ _
        ((representedZariskiDerivedAdjunction B S hS U).counit.app E.obj)
        (isIso_representedZariskiDerivedAdjunction_counit_app B S hS U E.obj E.property)))
      (fun φ => ObjectProperty.hom_ext _
        ((representedZariskiDerivedAdjunction B S hS U).counit.naturality φ.hom)))

end

end AlgebraicGeometry.Space
