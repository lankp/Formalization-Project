/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiModuleAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.CandidateEtaleDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedFunctorAmplitudeUnbounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiPullbackExact
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.KInjectiveSectionsComparison
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Quasi-coherent modules on a representable algebraic space and on the scheme

Let $X = h_U$ for a scheme $X_0$ of the big fppf site, and let $\varepsilon$ be the morphism from
the small étale topos of $X$ to the Zariski topos of $X_0$. The adjoint functors $\varepsilon^*$ and
$\varepsilon_*$ are inverse equivalences on quasi-coherent modules ([Stacks, Tag 03DX]).

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiModuleAdjunction`: the adjunction of $\varepsilon^*$
  and $\varepsilon_*$.
* `AlgebraicGeometry.Space.representedZariskiModulePullbackAssociatedModuleIso`: $\varepsilon^*$ is
  the functor of associated modules.

## Main results

* `AlgebraicGeometry.Space.isIso_representedZariskiModuleAdjunction_unit_app` and
  `AlgebraicGeometry.Space.isIso_representedZariskiModuleAdjunction_counit_app`: the unit and the
  counit are isomorphisms on quasi-coherent modules.
* `AlgebraicGeometry.Space.exists_iso_representedZariskiModulePullback_obj`: every quasi-coherent
  module on $X$ is $\varepsilon^*F$ for a quasi-coherent module $F$ on $X_0$.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- Let $L \dashv R$ and let $L$ be bijective on the morphisms between objects with the property
$P$. If $X$ and $RLX$ have $P$, then $X \to RLX$ is an isomorphism. -/
theorem isIso_unit_app_of_bijective (P : ObjectProperty C)
    (hP : ∀ ⦃Y X : C⦄, P Y → P X → Function.Bijective (fun g : Y ⟶ X ↦ L.map g))
    {X : C} (hX : P X) (hRLX : P (R.obj (L.obj X))) : IsIso (adj.unit.app X) := by
  obtain ⟨g, hg⟩ := (hP hRLX hX).2 (adj.counit.app (L.obj X))
  have hg' : L.map g = adj.counit.app (L.obj X) := hg
  have ht := adj.left_triangle_components X
  refine ⟨g, (hP hX hX).1 ?_, ?_⟩
  · change L.map (adj.unit.app X ≫ g) = L.map (𝟙 X)
    rw [Functor.map_comp, hg', ht, Functor.map_id]
  · apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
      ht, hg']
    simp

/-- Let $L \dashv R$ and let $X \to RLX$ be an isomorphism. For $Y \cong LX$, the counit $LRY \to Y$
is an isomorphism. -/
theorem isIso_counit_app_of_isIso_unit_app {X : C}
    [IsIso (adj.unit.app X)] {Y : D} (e : L.obj X ≅ Y) : IsIso (adj.counit.app Y) := by
  have h₁ : IsIso (adj.counit.app (L.obj X)) := by
    have : IsIso (L.map (adj.unit.app X) ≫ adj.counit.app (L.obj X)) := by
      rw [adj.left_triangle_components X]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_left (L.map (adj.unit.app X)) _
  have hn := adj.counit.naturality e.hom
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [← IsIso.eq_inv_comp] at hn
  rw [hn]
  infer_instance

end CategoryTheory.Adjunction

namespace CategoryTheory.NatIso

variable {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}

/-- For isomorphic functors $F \cong G$, $F$ is bijective on the morphisms $X \to Y$ if $G$ is. -/
private theorem bijective_map_of_natIso (e : F ≅ G) {X Y : C}
    (h : Function.Bijective (fun g : X ⟶ Y ↦ G.map g)) :
    Function.Bijective (fun g : X ⟶ Y ↦ F.map g) := by
  have key : ∀ g : X ⟶ Y, F.map g = e.hom.app X ≫ G.map g ≫ e.inv.app Y := fun g ↦ by
    rw [← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  refine ⟨fun g₁ g₂ hg ↦ h.1 ?_, fun k ↦ ?_⟩
  · have hg' : F.map g₁ = F.map g₂ := hg
    rw [key, key, cancel_epi] at hg'
    exact (cancel_mono (e.inv.app Y)).1 hg'
  · obtain ⟨g, hg⟩ := h.2 (e.inv.app X ≫ k ≫ e.hom.app Y)
    have hg' : G.map g = e.inv.app X ≫ k ≫ e.hom.app Y := hg
    exact ⟨g, (key g).trans (by rw [hg']; simp)⟩

end CategoryTheory.NatIso

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The equivalence of the small étale sites of $X$ and $X_0$ as a morphism of ringed sites. -/
def representedSmallEtaleRingedSiteHom :
    RingedSite.HomGeneral (smallEtaleRingedSite B S hS (yoneda.obj U)
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
      (_root_.AlgebraicGeometry.smallEtaleRingedSite (associatedBigEtaleSite B)
        (representedScheme B S hS U) U.left.property) where
  u := (representedSmallEtaleEquivalence B S hS U).inverse
  isMorphismOfSites := isMorphismOfSites_representedSmallEtaleEquivalence_inverse B S hS U
  fsharp := representedCommRingStructureMap B S hS U

/-- The direct image of modules from the small étale site of $X$ to that of $X_0$ is the restriction
along the equivalence of the sites. -/
def representedSmallEtalePushforwardModulesIso :
    (representedSmallEtaleRingedToposHom
        B S hS U).pushforwardModules ≅
      representedModuleRestriction B S hS U :=
  (representedSmallEtaleRingedSiteHom
    B S hS U).pushforwardToposIsoGeneral

/-- The functor $\varepsilon_*$ is the restriction to the small étale site of $X_0$, followed by the
restriction to the Zariski site. -/
def representedZariskiModulePushforwardIso :
    representedZariskiModulePushforward B S hS U ≅
      representedModuleRestriction B S hS U ⋙
        _root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (representedScheme B S hS U) U.left.property :=
  RingedToposHom.pushforwardModulesCompIso
      (representedSmallEtaleRingedToposHom B S hS U)
      (_root_.AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom
        (associatedBigEtaleSite B) (representedScheme B S hS U)
        U.left.property) ≪≫
    Functor.isoWhiskerRight
      (representedSmallEtalePushforwardModulesIso B S hS U) _ ≪≫
    Functor.isoWhiskerLeft _ (_root_.AlgebraicGeometry.SmallEtale.toZariskiRingedSiteHom
      (associatedBigEtaleSite B) (representedScheme B S hS U)
      U.left.property).pushforwardToposIsoGeneral

/-- The functor $\varepsilon^*$ is the functor of associated modules. -/
def representedZariskiModulePullbackAssociatedModuleIso :
    representedZariskiModulePullback B S hS U ≅
      representedAssociatedModule B S hS U (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) :=
  RingedToposHom.pullbackModulesCompIso
      (representedSmallEtaleRingedToposHom B S hS U)
      (_root_.AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom
        (associatedBigEtaleSite B) (representedScheme B S hS U)
        U.left.property) ≪≫
    Functor.isoWhiskerRight
      (eqToIso (RingedToposHom.pullbackModules_eq_pullbackModules_toRingedToposModulesHom
        (_root_.AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom
          (associatedBigEtaleSite B) (representedScheme B S hS U)
          U.left.property)) ≪≫
      _root_.AlgebraicGeometry.SmallEtale.assocIso (associatedBigEtaleSite B)
        (representedScheme B S hS U) U.left.property) _ ≪≫
    Functor.isoWhiskerLeft _ (((RingedToposHom.pullbackAdjPushforwardModules
      (representedSmallEtaleRingedToposHom B S hS U)).ofNatIsoRight
        (representedSmallEtalePushforwardModulesIso
          B S hS U)).leftAdjointUniq
      (representedModuleEquivalence.{u, u} B S hS U).toAdjunction)

/-- The restriction of a quasi-coherent module on $X$ to the small étale site of $X_0$ is
quasi-coherent. -/
theorem isQuasicoherentOnSite_representedModuleRestriction_obj
    (H : SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj U)))
    (hH : H.IsQuasicoherentOnSite) :
    ((representedModuleRestriction B S hS U).obj H).IsQuasicoherentOnSite := by
  rw [← isQuasicoherentOnSite_representedSmallEtaleModule_iff]
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((representedModuleEquivalence.{u, u} B S hS U).counitIso.app H).symm hH

/-- For a quasi-coherent module $H$ on $X$, $\varepsilon_*H$ is quasi-coherent. -/
theorem isQuasicoherent_representedZariskiModulePushforward_obj
    (H : SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj U)))
    (hH : H.IsQuasicoherentOnSite) :
    SheafOfModules.IsQuasicoherent
      (R := (representedScheme B S hS U).ringCatSheaf)
      ((representedZariskiModulePushforward B S hS U).obj H) :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _)
    ((representedZariskiModulePushforwardIso B S hS U).app H).symm
    (_root_.AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule (associatedBigEtaleSite B)
      (representedScheme B S hS U) U.left.property _
      (isQuasicoherentOnSite_representedModuleRestriction_obj
        B S hS U H hH))

/-- For a quasi-coherent module $F$ on $X_0$, $\varepsilon^*F$ is quasi-coherent. -/
theorem
    isQuasicoherentOnSite_representedZariskiModulePullback_obj
    (F : (representedScheme B S hS U).Modules)
    (hF : F.IsQuasicoherent) :
    ((representedZariskiModulePullback B S hS U).obj
      F).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((representedZariskiModulePullbackAssociatedModuleIso
      B S hS U).app F).symm
    (isQuasicoherentOnSite_representedAssociatedModule B S hS U _ F hF)

/-- The functor $\varepsilon^*$ is bijective on the morphisms between quasi-coherent modules. -/
theorem bijective_representedZariskiModulePullback_map
    {F F' : (representedScheme B S hS U).Modules}
    (hF : F.IsQuasicoherent) (hF' : F'.IsQuasicoherent) :
    Function.Bijective (fun g : F ⟶ F' ↦
      (representedZariskiModulePullback B S hS U).map g) := by
  let ff := fullyFaithfulRepresentedAssociatedModuleQcoh B S hS U
  refine NatIso.bijective_map_of_natIso
    (representedZariskiModulePullbackAssociatedModuleIso
      B S hS U) ?_
  refine ⟨fun g₁ g₂ h ↦ ?_, fun k ↦ ?_⟩
  · have := ff.map_injective (X := ⟨F, hF⟩) (Y := ⟨F', hF'⟩)
      (f := ObjectProperty.homMk g₁) (g := ObjectProperty.homMk g₂) h
    exact congrArg (fun k : (⟨F, hF⟩ : (SheafOfModules.isQuasicoherent _).FullSubcategory) ⟶
      ⟨F', hF'⟩ ↦ k.hom) this
  · exact ⟨(ff.preimage (X := ⟨F, hF⟩) (Y := ⟨F', hF'⟩) k).hom,
      ff.map_preimage (X := ⟨F, hF⟩) (Y := ⟨F', hF'⟩) k⟩

/-- The adjunction $\varepsilon^* \dashv \varepsilon_*$ on modules. -/
abbrev representedZariskiModuleAdjunction :
    representedZariskiModulePullback B S hS U ⊣
      representedZariskiModulePushforward B S hS U :=
  RingedToposHom.pullbackAdjPushforwardModules
    (representedZariskiRingedToposHom B S hS U)

/-- For a quasi-coherent module $F$ on $X_0$, $F \cong \varepsilon_*\varepsilon^*F$. -/
theorem isIso_representedZariskiModuleAdjunction_unit_app
    (F : (representedScheme B S hS U).Modules)
    (hF : F.IsQuasicoherent) :
    IsIso ((representedZariskiModuleAdjunction
      B S hS U).unit.app F) :=
  Adjunction.isIso_unit_app_of_bijective
    (representedZariskiModuleAdjunction B S hS U)
    (SheafOfModules.isQuasicoherent
      (representedScheme B S hS U).ringCatSheaf)
    (fun _ _ hY hX ↦
      bijective_representedZariskiModulePullback_map
        B S hS U hY hX) hF
    (isQuasicoherent_representedZariskiModulePushforward_obj
      B S hS U _
      (isQuasicoherentOnSite_representedZariskiModulePullback_obj
        B S hS U F hF))

/-- Every quasi-coherent module on $X$ is isomorphic to $\varepsilon^*F$ for a quasi-coherent module
$F$ on $X_0$ ([Stacks, Tag 03DX] (2)). -/
theorem exists_iso_representedZariskiModulePullback_obj
    (H : SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj U)))
    (hH : H.IsQuasicoherentOnSite) :
    ∃ (F : (representedScheme B S hS U).Modules)
      (_ : F.IsQuasicoherent),
      Nonempty ((representedZariskiModulePullback B S hS U).obj F ≅
        H) := by
  obtain ⟨⟨F, hF⟩, ⟨e⟩⟩ :=
    _root_.AlgebraicGeometry.SmallEtale.quasicoherentIsEssImageAssociatedModule
      (associatedBigEtaleSite B) (representedScheme B S hS U)
      U.left.property _
      (isQuasicoherentOnSite_representedModuleRestriction_obj
        B S hS U H hH)
  exact ⟨F, hF,
    ⟨(representedZariskiModulePullbackAssociatedModuleIso
        B S hS U).app F ≪≫
      (representedModulePushforward B S hS U).mapIso e ≪≫
      (representedModuleEquivalence.{u, u} B S hS U).counitIso.app H⟩⟩

/-- For a quasi-coherent module $H$ on $X$, $\varepsilon^*\varepsilon_*H \cong H$. -/
theorem isIso_representedZariskiModuleAdjunction_counit_app
    (H : SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj U)))
    (hH : H.IsQuasicoherentOnSite) :
    IsIso ((representedZariskiModuleAdjunction
      B S hS U).counit.app H) := by
  obtain ⟨F, hF, ⟨e⟩⟩ :=
    exists_iso_representedZariskiModulePullback_obj
      B S hS U H hH
  have :=
    isIso_representedZariskiModuleAdjunction_unit_app
      B S hS U F hF
  exact Adjunction.isIso_counit_app_of_isIso_unit_app
    (representedZariskiModuleAdjunction B S hS U) e

end AlgebraicGeometry.Space
