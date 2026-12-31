/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineMorphismCohomologyOverRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Quot.TwistedEulerCharacteristic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismHigherDirectImageVanishing
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkAdditive
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SitesAndSheaves.MorphismOfSites.GlobalSections
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# Cohomology along an affine morphism as a module over a ring

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces, with compatible homomorphisms `A ⟶ Γ(Y,
𝒪_Y)` and `A ⟶ Γ(X, 𝒪_X)`. For a quasi-coherent `𝓕` the `A`-modules `Hⁱ(X, 𝓕)` and `Hⁱ(Y, f_* 𝓕)`
are isomorphic.

## References

* [Stacks Project, Tag 0D2U](https://stacks.math.columbia.edu/tag/0D2U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SiteModules

attribute [local instance] AlgebraicGeometry.Space.additive_smallBaseChangeModulePushforward
  AlgebraicGeometry.Space.additive_smallBaseChangeModulePushforward_modules

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The homomorphisms `A ⟶ Γ(Y, 𝒪_Y)` and `A ⟶ Γ(X, 𝒪_X)` are compatible with `f : X ⟶ Y`: over each
chart `V` of `Y`, the second one at `V ×_Y X` is the pullback of the first one at `V`. -/
def GlobalSectionRingHomsCompatible (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    {A : Type*} [CommRing A]
    (ψY : A →+* GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
    (ψX : A →+* GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) :
    Prop :=
  ∀ (a : A) (V : SmallEtale B S hS Y.1),
    (ψX a).1 (op ((smallBaseChange B S hS f hf).obj V)) =
      (smallBaseChangeSharp B S hS f hf).hom.app (op V) ((ψY a).1 (op V))

/-- The morphism `W ×_Y X ⟶ V` given by `X ⟶ Y ⟶ V` is the projection to `W`, followed by `W ⟶ V`.
-/
theorem chartToScheme_smallBaseChange_obj (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    {V : BigFppfOver B S hS} (φ : Y.1 ⟶ yoneda.obj V) (W : SmallEtale B S hS Y.1) :
    chartToScheme B S hS X.1 (f.hom ≫ φ) ((smallBaseChange B S hS f hf).obj W) =
      hf.snd W.1.hom ≫ chartToScheme B S hS Y.1 φ W := by
  apply Yoneda.fullyFaithful.map_injective
  rw [chartToScheme, Functor.FullyFaithful.map_preimage]
  refine Eq.trans ?_ (yoneda.map_comp (hf.snd W.1.hom) (chartToScheme B S hS Y.1 φ W)).symm
  rw [chartToScheme, Functor.FullyFaithful.map_preimage, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ φ) (hf.w W.1.hom)

/-- For `φ : Y ⟶ V`, the homomorphisms `Γ(V) ⟶ Γ(Y, 𝒪_Y)` and `Γ(V) ⟶ Γ(X, 𝒪_X)` are compatible with
`f : X ⟶ Y`. -/
theorem globalSectionRingHomsCompatible_globalSectionsRingHom (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) {V : BigFppfOver B S hS}
    (φ : Y.1 ⟶ yoneda.obj V) {A : Type*} [CommRing A]
    (α : A →+* Scheme.Γ.obj (op ((BigFppfOver.toScheme B S hS).obj V))) :
    GlobalSectionRingHomsCompatible B S hS f hf
      ((globalSectionsRingHom B S hS Y.1 Y.2 φ).comp α)
      ((globalSectionsRingHom B S hS X.1 X.2 (f.hom ≫ φ)).comp α) := by
  intro a W
  change (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (chartToScheme B S hS X.1 (f.hom ≫ φ)
      ((smallBaseChange B S hS f hf).obj W))).op).hom (α a) =
    (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hf.snd W.1.hom)).op).hom
      ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        (chartToScheme B S hS Y.1 φ W)).op).hom (α a))
  rw [chartToScheme_smallBaseChange_obj]
  exact congrArg (fun k ↦ k.hom (α a))
    ((congrArg Scheme.Γ.map (congrArg Quiver.Hom.op ((BigFppfOver.toScheme B S hS).map_comp
      (hf.snd W.1.hom) (chartToScheme B S hS Y.1 φ W)))).trans (Scheme.Γ.map_comp _ _))

variable (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) {A : Type u} [CommRing A]
    (ψY : A →+* GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
    (ψX : A →+* GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))

/-- The `A`-linear map `Γ(X, 𝓕) ⟶ Γ(Y, f_* 𝓕)` that restricts a section to the charts `V ×_Y X`. -/
def globalSectionsSmallBaseChangeLinearMap (h : GlobalSectionRingHomsCompatible B S hS f hf ψY ψX)
    (G : Modules.{u, u} B S hS X.1 X.2) :
    ((globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) ⋙
      ModuleCat.restrictScalars ψX).obj G) →ₗ[A]
    ((smallBaseChangeModulePushforward.{u, u} B S hS f hf ⋙
      globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) ⋙
      ModuleCat.restrictScalars ψY).obj G) where
  toFun s := (⟨fun V ↦ (s : G.sections).1 ((smallBaseChange B S hS f hf).op.obj V),
    fun g ↦ (s : G.sections).2 ((smallBaseChange B S hS f hf).op.map g)⟩ :
      ((smallBaseChangeModulePushforward.{u, u} B S hS f hf).obj G).sections)
  map_add' _ _ := rfl
  map_smul' a s := Subtype.ext (funext fun V ↦
    congrArg (fun r ↦ r • (show G.val.obj ((smallBaseChange B S hS f hf).op.obj V) from
      (s : G.sections).1 ((smallBaseChange B S hS f hf).op.obj V))) (h a V.unop))

/-- The map `Γ(X, 𝓕) ⟶ Γ(Y, f_* 𝓕)` is bijective. -/
theorem bijective_globalSectionsSmallBaseChangeLinearMap
    (h : GlobalSectionRingHomsCompatible B S hS f hf ψY ψX) (G : Modules.{u, u} B S hS X.1 X.2) :
    Function.Bijective (globalSectionsSmallBaseChangeLinearMap B S hS f hf ψY ψX h G) := by
  have := smallBaseChange_isMorphismOfSites B S hS f hf
  have hb := Functor.bijective_sectionsPrecomp_of_isMorphismOfSites_ulift.{u + 1, u}
    (J := SmallEtale.topology B S hS Y.1) (smallBaseChange B S hS f hf)
    ((sheafCompose (SmallEtale.topology B S hS X.1) (forget AddCommGrpCat.{u})).obj
      ((SheafOfModules.toSheaf _).obj G))
  refine ⟨fun s t hst ↦ Subtype.ext (congrArg Subtype.val
    (hb.1 (Subtype.ext (congrArg Subtype.val hst) :
      Functor.sectionsPrecomp _ ⟨(s : G.sections).1, (s : G.sections).2⟩ =
        Functor.sectionsPrecomp _ ⟨(t : G.sections).1, (t : G.sections).2⟩))), fun t ↦ ?_⟩
  obtain ⟨s, hs⟩ := hb.2 ⟨(t : ((smallBaseChangeModulePushforward.{u, u} B S hS f hf).obj
    G).sections).1, (t : ((smallBaseChangeModulePushforward.{u, u} B S hS f hf).obj G).sections).2⟩
  exact ⟨(⟨s.1, s.2⟩ : G.sections), Subtype.ext (congrArg Subtype.val hs)⟩

/-- The isomorphism `Γ(X, 𝓕) ≅ Γ(Y, f_* 𝓕)` of `A`-modules, natural in `𝓕`, for the direct image by
base change of charts. -/
def globalSectionsSmallBaseChangeIso (h : GlobalSectionRingHomsCompatible B S hS f hf ψY ψX) :
    globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) ⋙
        ModuleCat.restrictScalars ψX ≅
      (smallBaseChangeModulePushforward.{u, u} B S hS f hf :
          Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2) ⋙
        globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) ⋙
        ModuleCat.restrictScalars ψY :=
  NatIso.ofComponents
    (fun G ↦ LinearEquiv.toModuleIso (LinearEquiv.ofBijective _
      (bijective_globalSectionsSmallBaseChangeLinearMap B S hS f hf ψY ψX h G)))
    (fun _ ↦ rfl)

/-- Restriction of scalars preserves finite limits and finite colimits. -/
theorem preservesFiniteLimits_and_colimits_restrictScalars {R R' : Type*} [Ring R] [Ring R']
    (φ : R →+* R') :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u + 1} φ) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars.{u + 1} φ) :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars.{u + 1} φ)).out 2 4).mp
    fun T hT ↦ (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (T.map (ModuleCat.restrictScalars.{u + 1} φ))).2
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).1 hT)

/-- The isomorphism `Γ(X, 𝓕) ≅ Γ(Y, f_* 𝓕)` of `A`-modules, natural in `𝓕`. -/
def globalSectionsModulePushforwardLinearIso
    (h : GlobalSectionRingHomsCompatible B S hS f hf ψY ψX) :
    globalSectionsFunctor.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) ⋙
        ModuleCat.restrictScalars ψX ≅
      modulePushforward B S hS f ⋙
        globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) ⋙
        ModuleCat.restrictScalars ψY :=
  globalSectionsSmallBaseChangeIso B S hS f hf ψY ψX h ≪≫
    Functor.isoWhiskerRight (modulePushforwardChartIso B S hS f hf).symm _

/-- The direct image of an injective module is acyclic for the global sections as a functor to
`A`-modules. -/
theorem acyclic_restrictScalars_globalSections_modulePushforward_of_injective
    (Z : Modules.{u, u} B S hS X.1 X.2) (hZ : Injective Z) :
    have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
    DCAG.RightDerivedComp.acyclic (globalSectionsFunctor.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) ⋙
        ModuleCat.restrictScalars ψY) ((modulePushforward B S hS f).obj Z) := by
  intro _ n hn
  have hY := preservesFiniteLimits_and_colimits_restrictScalars.{u} ψY
  have := hY.1
  have := hY.2
  have : (ModuleCat.restrictScalars.{u + 1} ψY).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  exact ((ModuleCat.restrictScalars ψY).map_isZero
    (acyclic_globalSectionsFunctor_modulePushforward_of_injective B S hS f Z n hn)).of_iso
      ((Functor.rightDerivedCompIso _ (ModuleCat.restrictScalars ψY) n).app _)

/-- For an affine `f` and a quasi-coherent `𝓕`, the isomorphism `Hⁱ(X, 𝓕) ≅ Hⁱ(Y, f_* 𝓕)` of
`A`-modules. -/
def cohomologyOverRingIsoOfIsAffineHom (haff : IsAffineHom B S hS f.hom)
    (h : GlobalSectionRingHomsCompatible B S hS f hf ψY ψX)
    (G : Modules.{u, u} B S hS X.1 X.2) (hG : G.IsQuasicoherentOnSite) (q : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
    (ModuleCat.restrictScalars ψX).obj
        (((globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS X.1 X.2).O))).rightDerived q).obj G) ≅
      (ModuleCat.restrictScalars ψY).obj
        (((globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived q).obj
          ((modulePushforward B S hS f).obj G)) := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  let ΓX := globalSectionsFunctor.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
  let ΓY := globalSectionsFunctor.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
  let P := modulePushforward B S hS f
  have := modulePushforward_additive B S hS f
  have hX := preservesFiniteLimits_and_colimits_restrictScalars.{u} ψX
  have hY := preservesFiniteLimits_and_colimits_restrictScalars.{u} ψY
  have := hX.1
  have := hX.2
  have := hY.1
  have := hY.2
  have : (ModuleCat.restrictScalars.{u + 1} ψX).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have : (ModuleCat.restrictScalars.{u + 1} ψY).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS Y.1 Y.2
  have hA : ∀ n, 0 < n → IsZero ((P.rightDerived n).obj G) := fun n hn ↦
    isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite B S hS f haff G hG
      n hn
  exact ((Functor.rightDerivedCompIso ΓX (ModuleCat.restrictScalars ψX) q).app G).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso
      (globalSectionsModulePushforwardLinearIso B S hS f hf ψY ψX h) q).app G ≪≫
    DCAG.RightDerivedComp.objIsoOfAcyclicImage P (ΓY ⋙ ModuleCat.restrictScalars ψY) hA
      (acyclic_restrictScalars_globalSections_modulePushforward_of_injective B S hS f ψY) q ≪≫
    (Functor.rightDerivedCompIso ΓY (ModuleCat.restrictScalars ψY) q).app (P.obj G)

/-- Restriction of scalars commutes with the lift of a module to a larger universe. -/
def restrictScalarsUliftIso.{w', v} {R R' : Type*} [Ring R] [Ring R'] (φ : R →+* R')
    (M : ModuleCat.{v} R') :
    (ModuleCat.restrictScalars.{max v w'} φ).obj ((ModuleCat.uliftFunctor.{w'} R').obj M) ≅
      (ModuleCat.uliftFunctor.{w'} R).obj ((ModuleCat.restrictScalars.{v} φ).obj M) :=
  Iso.refl _

/-- The cohomology of the lift of a module to a larger universe is the lift of its cohomology, as
`A`-modules. -/
def cohomologyUliftOverRingIso.{w} (Z : AlgebraicSpaces B S hS)
    (ψ : A →+* GlobalSectionRing
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)))
    (G : Modules.{u, u} B S hS Z.1 Z.2) (q : ℕ) :
    have := hasInjectiveResolutions_modules B S hS Z.1 Z.2
    (ModuleCat.restrictScalars ψ).obj
        ((globalModuleCohomology.{u + 1, u, u, w}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)) q).obj
          (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} G)) ≅
      (ModuleCat.uliftFunctor.{max (u + 1) w} A).obj
        ((ModuleCat.restrictScalars ψ).obj
          (((globalSectionsFunctor.{u + 1, u, u, u}
            ((DCAG.SheafOfModules.Tensor.ringSheaf
              (smallEtaleRingedSite B S hS Z.1 Z.2).O))).rightDerived q).obj G)) := by
  have := hasInjectiveResolutions_modules B S hS Z.1 Z.2
  have := hasSeparator_modules_ringUniverse B S hS Z.1 Z.2
  exact (ModuleCat.restrictScalars ψ).mapIso
      ((rightDerivedGlobalSectionsUliftIso.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)
          q).app G).symm ≪≫
    restrictScalarsUliftIso.{max (u + 1) w} ψ _

/-- The isomorphism `Hⁱ(X, 𝓕) ≅ Hⁱ(Y, f_* 𝓕)` of `A`-modules in the universe in which the Euler
characteristic is defined. -/
def cohomologyUliftOverRingIsoOfIsAffineHom.{w} (haff : IsAffineHom B S hS f.hom)
    (h : GlobalSectionRingHomsCompatible B S hS f hf ψY ψX)
    (G : Modules.{u, u} B S hS X.1 X.2) (hG : G.IsQuasicoherentOnSite) (q : ℕ) :
    (ModuleCat.restrictScalars ψX).obj
        ((globalModuleCohomology.{u + 1, u, u, w}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) q).obj
          (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} G)) ≅
      (ModuleCat.restrictScalars ψY).obj
        ((globalModuleCohomology.{u + 1, u, u, w}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)) q).obj
          (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w}
            ((modulePushforward B S hS f).obj G))) :=
  cohomologyUliftOverRingIso.{u, w} B S hS X ψX G q ≪≫
    (ModuleCat.uliftFunctor.{max (u + 1) w} A).mapIso
      (cohomologyOverRingIsoOfIsAffineHom B S hS f hf ψY ψX haff h G hG q) ≪≫
    (cohomologyUliftOverRingIso.{u, w} B S hS Y ψY ((modulePushforward B S hS f).obj G) q).symm

end AlgebraicGeometry.Space
