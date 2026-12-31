/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/SupportedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDevissage
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.OpenImmersionPullback
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Closed support is preserved by derived direct image from an open subspace

Let `X` be a ringed space, `U ⊆ X` an open subspace, `j : U ⟶ X` the inclusion and `T ⊆ X` a closed
subset.  If every cohomology sheaf of an object `E` of `D(𝒪_U)` is supported on the preimage of `T`
in `U`, then every cohomology sheaf of `Rj_*E` is supported on `T`.  This is [Stacks, Tag 08DF]
without the assumption `T ⊆ U`.  The restriction of `Rj_*E` to `X \ T` is the derived direct image
of the restriction of `E` to `U \ T`, by base change for a cartesian square of open immersions
([Stacks, Tag 08FE]).

## Main results

* `DCAG.DerivedQCoh.exists_isPullback_of_preimage`: for opens `U` and `V` of `X`, the preimage of
  `V` in `U` is the fibre product of `U` and `V` over `X`.
* `DCAG.DerivedQCoh.cohomologySupportedOn_derivedPushforward_of_isClosed`: the statement above, for
  every right derived functor of `j_*`.

## References

* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

-- The locally small model of `D(R)` for sheaves of modules on a small site, which is not a global
-- instance.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry
open DCAG.Topology (openSubspace)
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology

universe u

namespace DCAG.DerivedQCoh

/-! ### Cartesian squares of open subspaces -/

/-- The factorization through an open immersion of ringed spaces of a morphism whose image lies in
that of the open immersion. -/
private def openLift {A B C : RingedSpace.{u, u}} (f : A ⟶ C)
    [H : SheafedSpace.IsOpenImmersion f] (g : B ⟶ C)
    (hr : Set.range g.hom.base ⊆ Set.range f.hom.base) : B ⟶ A :=
  SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimage
    (PresheafedSpace.IsOpenImmersion.lift (hf := H) f.hom g.hom hr)

/-- `openLift` followed by the open immersion is the given morphism. -/
private theorem openLift_fac {A B C : RingedSpace.{u, u}} (f : A ⟶ C)
    [H : SheafedSpace.IsOpenImmersion f] (g : B ⟶ C)
    (hr : Set.range g.hom.base ⊆ Set.range f.hom.base) : openLift f g hr ≫ f = g := by
  apply SheafedSpace.forgetToPresheafedSpace.map_injective
  rw [Functor.map_comp]
  exact PresheafedSpace.IsOpenImmersion.lift_fac (hf := H) f.hom g.hom hr

/-- Let `i` and `j` be open immersions of ringed spaces such that the image of `i` is the preimage
under `f` of the image of `j`.  Then the square of `i`, `f`, `j` and the factorization of `i ≫ f`
through `j` is cartesian. -/
private theorem isPullback_openLift {XX XU XV XW : RingedSpace.{u, u}}
    (f : XU ⟶ XX) (i : XW ⟶ XU) (j : XV ⟶ XX)
    [SheafedSpace.IsOpenImmersion i] [SheafedSpace.IsOpenImmersion j]
    (hsub : Set.range (i ≫ f).hom.base ⊆ Set.range j.hom.base)
    (hfull : ∀ z : XU, f.hom.base z ∈ Set.range j.hom.base → z ∈ Set.range i.hom.base) :
    IsPullback i (openLift j (i ≫ f) hsub) f j := by
  have hcomm : i ≫ f = openLift j (i ≫ f) hsub ≫ j := (openLift_fac j (i ≫ f) hsub).symm
  have key : ∀ s : PullbackCone f j, Set.range s.fst.hom.base ⊆ Set.range i.hom.base := by
    rintro s _ ⟨z, rfl⟩
    refine hfull _ ⟨s.snd.hom.base z, ?_⟩
    simpa using (congrArg (fun q : s.pt ⟶ XX ↦ q.hom.base z) s.condition).symm
  exact IsPullback.of_isLimit' ⟨hcomm⟩
    (PullbackCone.IsLimit.mk hcomm (fun s ↦ openLift i s.fst (key s))
      (fun s ↦ openLift_fac i s.fst (key s))
      (fun s ↦ (cancel_mono j).1 (by
        rw [Category.assoc, ← hcomm, ← Category.assoc, openLift_fac i s.fst (key s), s.condition]))
      (fun s m hm1 _ ↦ (cancel_mono i).1 (by rw [hm1, openLift_fac i s.fst (key s)])))

/-- **The preimage of an open subspace in another one is the fibre product.**  If `W ⊆ U` is the
preimage in `U` of an open `V ⊆ X`, then the square of the inclusions of `W` into `U`, of `U` into
`X` and of `V` into `X` is cartesian in ringed spaces. -/
theorem exists_isPullback_of_preimage (X : RingedSpace.{u, u}) (U V : Opens X)
    (W : Opens (X.restrict U.isOpenEmbedding))
    (hW : ∀ z : (X.restrict U.isOpenEmbedding).carrier,
      z ∈ W ↔ (X.ofRestrict U.isOpenEmbedding).hom.base z ∈ V) :
    ∃ g : (X.restrict U.isOpenEmbedding).restrict W.isOpenEmbedding ⟶
        X.restrict V.isOpenEmbedding,
      IsPullback ((X.restrict U.isOpenEmbedding).ofRestrict W.isOpenEmbedding) g
        (X.ofRestrict U.isOpenEmbedding) (X.ofRestrict V.isOpenEmbedding) := by
  have hrj : Set.range (X.ofRestrict V.isOpenEmbedding).hom.base = (V : Set X) :=
    Opens.set_range_inclusion' V
  have hri : Set.range
      ((X.restrict U.isOpenEmbedding).ofRestrict W.isOpenEmbedding).hom.base =
      (W : Set (X.restrict U.isOpenEmbedding).carrier) := Opens.set_range_inclusion' W
  have hsub : Set.range
      (((X.restrict U.isOpenEmbedding).ofRestrict W.isOpenEmbedding) ≫
        X.ofRestrict U.isOpenEmbedding).hom.base ⊆
      Set.range (X.ofRestrict V.isOpenEmbedding).hom.base := by
    rw [hrj]
    rintro x ⟨w, rfl⟩
    have hwW : ((X.restrict U.isOpenEmbedding).ofRestrict W.isOpenEmbedding).hom.base w ∈ W := by
      rw [← SetLike.mem_coe, ← hri]
      exact ⟨w, rfl⟩
    have h2 := (hW _).1 hwW
    simp only [SheafedSpace.comp_hom_base, CategoryTheory.comp_apply]
    exact h2
  refine ⟨_, isPullback_openLift _ _ _ hsub (fun z hz ↦ ?_)⟩
  rw [hri]
  rw [hrj] at hz
  exact (hW z).2 hz

/-! ### Restriction to an open subspace -/

/-- Pullback of modules along the inclusion of an open subspace is restriction. -/
private def modulePullbackRestrictIso (X : RingedSpace.{u, u}) (U : Opens X) :
    modulePullback (X.ofRestrict U.isOpenEmbedding) ≅ jStar U (structureSheafRing X) :=
  (DCAG.Cohomology.RelativeMayerVietoris.modulePullbackOpenInclusionIso X U).symm

/-! ### Direct images of K-injective complexes -/

/-- The direct image of an acyclic K-injective complex vanishes in the derived category. -/
private theorem isZero_Q_modulePushforward_of_isZero_Q {XW XV : RingedSpace.{u, u}}
    (g : XW ⟶ XV) (I : CochainComplex (SheafOfModules.{u} (structureSheafRing XW)) ℤ)
    [I.IsKInjective] (h : IsZero (DerivedCategory.Q.obj I)) :
    IsZero (DerivedCategory.Q.obj (((modulePushforward g).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I)) := by
  have hac : I.Acyclic := by
    intro n
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (Functor.map_isZero (DerivedCategory.homologyFunctor _ n) h).of_iso
      ((DerivedCategory.homologyFunctorFactors _ n).app I).symm
  have hq := CochainComplex.isZero_quotient_obj_of_isKInjective I hac
  have h1 : IsZero (((modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ)).obj
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) := Functor.map_isZero _ hq
  have h2 : IsZero ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
      (((modulePushforward g).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
    h1.of_iso (((modulePushforward g).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I).symm
  exact (Functor.map_isZero DerivedCategory.Qh h2).of_iso
    ((DerivedCategory.quotientCompQhIso _).app _).symm

/-- The value of a right derived functor of `f_*` at a K-injective complex `I` is the class of
`f_*I`. -/
private def derivedPushforwardIsoQ {XU XX : RingedSpace.{u, u}} (f : XU ⟶ XX)
    (Rj : DerivedCategory (SheafOfModules.{u} (structureSheafRing XU)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing XX)))
    (αj : (modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    (hRj : Rj.IsRightDerivedFunctor αj
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing XU)) (ComplexShape.up ℤ)))
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing XU)) ℤ) (hI : I.IsKInjective) :
    Rj.obj (DerivedCategory.Q.obj I) ≅
      DerivedCategory.Q.obj (((modulePushforward f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) := by
  have := hRj
  have hα : IsIso (αj.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      ((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective XU)).2
      DerivedCategory.Qh Rj αj I hI
  exact (Rj.mapIso ((DerivedCategory.quotientCompQhIso
      (SheafOfModules.{u} (structureSheafRing XU))).app I)).symm ≪≫
    (asIso (αj.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
    DerivedCategory.Qh.mapIso
      (((modulePushforward f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app I) ≪≫
    (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing XX))).app _

/-! ### Base change for a cartesian square of open immersions -/

/-- For an exact functor `R` isomorphic to an additive functor `L`, the image of `I` under the
derived functor of `R` vanishes exactly when the class of `L(I)` does. -/
private theorem isZero_mapDerivedCategory_obj_Q_iff {XX XV : RingedSpace.{u, u}}
    {L R : SheafOfModules.{u} (structureSheafRing XX) ⥤
      SheafOfModules.{u} (structureSheafRing XV)} [L.Additive] [R.Additive]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (e : L ≅ R)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing XX)) ℤ) :
    IsZero (R.mapDerivedCategory.obj (DerivedCategory.Q.obj I)) ↔
      IsZero (DerivedCategory.Q.obj ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :=
  (R.mapDerivedCategoryFactors.app I ≪≫ DerivedCategory.Q.mapIso
    ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app I).symm).isZero_iff

/-- In a cartesian square of ringed spaces whose vertical arrows `i` and `j` are open immersions,
let `I` be a K-injective complex.  If the class of `i^*I` vanishes, then so does that of `j^*f_*I`.
-/
private theorem isZero_Q_modulePullback_modulePushforward {XX XU XV XW : RingedSpace.{u, u}}
    (f : XU ⟶ XX) (i : XW ⟶ XU) (j : XV ⟶ XX) (g : XW ⟶ XV)
    [SheafedSpace.IsOpenImmersion i] [SheafedSpace.IsOpenImmersion j] (hsq : IsPullback i g f j)
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing XU)) ℤ) [I.IsKInjective]
    (h : IsZero (DerivedCategory.Q.obj
      (((modulePullback i).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) :
    IsZero (DerivedCategory.Q.obj
      (((modulePullback j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((modulePushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) := by
  have : CochainComplex.IsKInjective
      (((modulePullback i).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    openImmersionModulePullback_preservesKInjective i I
  have : IsIso (pushforwardRestrictMap f i j g hsq.w) :=
    pushforwardRestrictMap_isIso f i j g hsq
  have e : modulePushforward f ⋙ modulePullback j ≅ modulePullback i ⋙ modulePushforward g :=
    asIso (pushforwardRestrictMap f i j g hsq.w)
  exact (isZero_Q_modulePushforward_of_isZero_Q g _ h).of_iso <| DerivedCategory.Q.mapIso <|
    (Functor.mapHomologicalComplexCompIso
      (Iso.refl (modulePushforward f ⋙ modulePullback j)) (ComplexShape.up ℤ)).app I ≪≫
    (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).app I ≪≫
    ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (modulePullback i ⋙ modulePushforward g)) (ComplexShape.up ℤ)).app I).symm

/-- In a cartesian square of ringed spaces whose vertical arrows `i` and `j` are open immersions,
let `RW` and `RV` be functors isomorphic to `i^*` and `j^*`, and `Rj` a right derived functor of
`f_*`. If `RW(E)` vanishes, then so does `RV(Rj(E))`; see [Stacks, Tag 08FE]. -/
private theorem isZero_derivedRestrict_derivedPushforward {XX XU XV XW : RingedSpace.{u, u}}
    (f : XU ⟶ XX) (i : XW ⟶ XU) (j : XV ⟶ XX) (g : XW ⟶ XV)
    [SheafedSpace.IsOpenImmersion i] [SheafedSpace.IsOpenImmersion j]
    (hsq : IsPullback i g f j)
    (RV : SheafOfModules.{u} (structureSheafRing XX) ⥤ SheafOfModules.{u} (structureSheafRing XV))
    (eV : modulePullback j ≅ RV)
    (hVa : RV.Additive) (hVl : PreservesFiniteLimits RV) (hVc : PreservesFiniteColimits RV)
    (RW : SheafOfModules.{u} (structureSheafRing XU) ⥤ SheafOfModules.{u} (structureSheafRing XW))
    (eW : modulePullback i ≅ RW)
    (hWa : RW.Additive) (hWl : PreservesFiniteLimits RW) (hWc : PreservesFiniteColimits RW)
    (Rj : DerivedCategory (SheafOfModules.{u} (structureSheafRing XU)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing XX)))
    (αj : (modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    (hRj : Rj.IsRightDerivedFunctor αj
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing XU)) (ComplexShape.up ℤ)))
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing XU)))
    (hE : IsZero (RW.mapDerivedCategory.obj E)) :
    IsZero (RV.mapDerivedCategory.obj (Rj.obj E)) := by
  obtain ⟨I, φ, hKI, hφ⟩ := DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective XU
    (DerivedCategory.Q.objPreimage E)
  have : IsIso (DerivedCategory.Q.map φ) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso
      (C := SheafOfModules.{u} (structureSheafRing XU)) φ).2 hφ
  have e : E ≅ DerivedCategory.Q.obj I :=
    (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫ asIso (DerivedCategory.Q.map φ)
  have h := isZero_Q_modulePullback_modulePushforward f i j g hsq I
    ((isZero_mapDerivedCategory_obj_Q_iff eW I).1
      (hE.of_iso (RW.mapDerivedCategory.mapIso e).symm))
  exact ((isZero_mapDerivedCategory_obj_Q_iff eV _).2 h).of_iso (RV.mapDerivedCategory.mapIso
    (Rj.mapIso e ≪≫ derivedPushforwardIsoQ f Rj αj hRj I hKI))

/-! ### Closed support and derived direct image from an open -/

/-- **Closed support is preserved by derived direct image from an open subspace.**  Let `U` be an
open subspace of a ringed space `X`, let `T ⊆ X` be closed, and let `Rj` be a right derived functor
of `j_* : Mod(𝒪_U) ⥤ Mod(𝒪_X)`.  If every cohomology sheaf of `E` has vanishing stalks outside the
preimage of `T` in `U`, then every cohomology sheaf of `Rj E` has vanishing stalks outside `T`.  See
also [Stacks, Tag 08DF], where `T ⊆ U`. -/
theorem cohomologySupportedOn_derivedPushforward_of_isClosed (X : RingedSpace.{u, u})
    (U : Opens X) (T : Set X) (hT : IsClosed T)
    (hjPush : (jPush U (structureSheafRing X)).Additive)
    (Rj : DerivedCategory (SheafOfModules.{u} (resRing U (structureSheafRing X))) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (αj : (jPush U (structureSheafRing X)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    (hRj : Rj.IsRightDerivedFunctor αj
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (resRing U (structureSheafRing X)))
        (ComplexShape.up ℤ)))
    (E : DerivedCategory (SheafOfModules.{u} (resRing U (structureSheafRing X))))
    (hE : CohomologySupportedOn (resRing U (structureSheafRing X))
      ((fun x : openSubspace U ↦ x.1) ⁻¹' T) E) :
    CohomologySupportedOn (structureSheafRing X) T (Rj.obj E) := by
  have := hjPush
  have hS : IsClosed ((fun x : openSubspace U ↦ x.1) ⁻¹' T) :=
    hT.preimage continuous_subtype_val
  obtain ⟨hVa, hVl, hVc⟩ :=
    DCAG.ExtensionByZero.jStar_additive_and_exact (structureSheafRing X) ⟨Tᶜ, hT.isOpen_compl⟩
  obtain ⟨hWa, hWl, hWc⟩ := DCAG.ExtensionByZero.jStar_additive_and_exact
    (resRing U (structureSheafRing X))
    ⟨((fun x : openSubspace U ↦ x.1) ⁻¹' T)ᶜ, hS.isOpen_compl⟩
  obtain ⟨g, hsq⟩ := exists_isPullback_of_preimage X U ⟨Tᶜ, hT.isOpen_compl⟩
    ⟨((fun x : openSubspace U ↦ x.1) ⁻¹' T)ᶜ, hS.isOpen_compl⟩ (fun z ↦ Iff.rfl)
  have hzero : IsZero ((jStar ⟨Tᶜ, hT.isOpen_compl⟩ (structureSheafRing X)).mapDerivedCategory.obj
      (Rj.obj E)) :=
    isZero_derivedRestrict_derivedPushforward (X.ofRestrict U.isOpenEmbedding) _ _ g hsq
      (jStar ⟨Tᶜ, hT.isOpen_compl⟩ (structureSheafRing X))
      (modulePullbackRestrictIso X ⟨Tᶜ, hT.isOpen_compl⟩) hVa hVl hVc
      (jStar ⟨((fun x : openSubspace U ↦ x.1) ⁻¹' T)ᶜ, hS.isOpen_compl⟩
        (resRing U (structureSheafRing X)))
      (modulePullbackRestrictIso (X.restrict U.isOpenEmbedding)
        ⟨((fun x : openSubspace U ↦ x.1) ⁻¹' T)ᶜ, hS.isOpen_compl⟩) hWa hWl hWc
      Rj αj hRj E
      (AlgebraicGeometry.CohomologySupportedOn.isZero_mapDerivedCategory_jStar_obj hS hE)
  refine cohomologySupportedOn_mono (structureSheafRing X) (fun x hx ↦ ?_)
    (cohomologySupportedOn_compl_of_isZero_restrict (structureSheafRing X) ⟨Tᶜ, hT.isOpen_compl⟩
      (Rj.obj E) hzero)
  simpa using hx

end DCAG.DerivedQCoh

end
