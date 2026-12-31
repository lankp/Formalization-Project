/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardModulesTransportMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComposition
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesId
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.FullOnFree
public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.AssociatedModule.UnitFree
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Fppf.SieveToFamily
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Tensor products and isomorphisms of morphisms of ringed topoi

Let $F$ and $H$ be morphisms of ringed topoi with an isomorphism $e \colon F_* \cong H_*$ of direct
images of sheaves of sets, compatible with the structure maps. It induces isomorphisms of the direct
images and of the pullbacks of modules, which are compatible with tensor products, and so are the
isomorphisms of the derived pullbacks.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.toModulesPushforwardModulesIsoOfNatIso`: the isomorphism $F_*
  \cong H_*$ for modules.
* `AlgebraicGeometry.RingedToposHom.pullbackModulesIsoOfNatIso`: the isomorphism $F^* \cong H^*$ for
  modules.

## Main results

* `AlgebraicGeometry.RingedToposHom.isMonoidal_toModulesPushforwardModulesIsoOfNatIso_hom`: $F_*
  \cong H_*$ is monoidal.
* `AlgebraicGeometry.RingedToposHom.pullbackModulesIsoOfNatIso_hom_app_pullbackTensorIso`: $F^*
  \cong H^*$ is compatible with tensor products.
* `DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorIso_pullbackModulesIsoOfNatIso`:
  $LF^* \cong LH^*$ is compatible with derived tensor products.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CategoryTheory.Sheaf
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules (tensorPairing hom_ext_tensorPairing
  tensorPairing_comp_tensorHom prodComparison_comp_tensorPairing_comp_μ moduleSheafFunctor_map_ε
  comp_comp_comp_of_eq comp_comp_comp_eq_of_eq hom_ext_moduleSheafFunctor)

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf

namespace AlgebraicGeometry.RingedToposHom

universe v₁ u₁ w₁ v₂ u₂

variable {X : RingedTopos.{v₁, u₁, w₁}} {Y : RingedTopos.{v₂, u₂, w₁}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [X.J.HasSheafCompose (forget RingCat.{w₁})] [Y.J.HasSheafCompose (forget RingCat.{w₁})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [HasSheafify X.J AddCommGrpCat.{w₁}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
  [HasSheafify Y.J AddCommGrpCat.{w₁}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
  (F H : RingedToposHom X Y)
  (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
  (he : F.structureRingMap ≫
    pullbackRingSheafMapOfNatTrans Y.J ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))
      e.hom = H.structureRingMap)

/-- The isomorphism $F_* \cong H_*$ of direct images of modules defined by $e$. -/
def toModulesPushforwardModulesIsoOfNatIso :
    DCAG.Sheaves.RingedToposModules.pushforwardModules F.toModulesHom ≅
      DCAG.Sheaves.RingedToposModules.pushforwardModules H.toModulesHom :=
  F.toModulesPushforwardIso ≪≫ pushforwardModulesIsoOfNatIso F H e he ≪≫
    H.toModulesPushforwardIso.symm

omit [HasSheafify X.J AddCommGrpCat.{w₁}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
  [HasSheafify Y.J AddCommGrpCat.{w₁}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}] in
/-- The isomorphism $F_* \cong H_*$ for modules is $e$ on the underlying sheaves of sets. -/
theorem moduleSheafFunctor_map_toModulesPushforwardModulesIsoOfNatIso_hom_app
    (M : _root_.SheafOfModules.{w₁} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))) :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O))).map
        ((toModulesPushforwardModulesIsoOfNatIso F H e he).hom.app M) =
      e.hom.app
        (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) M) := by
  dsimp only [toModulesPushforwardModulesIsoOfNatIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    moduleSheafFunctor_map_toModulesPushforwardIso_hom_app_eq_id,
    moduleSheafFunctor_map_toModulesPushforwardIso_inv_app_eq_id]
  exact Sheaf.hom_ext_sections fun _ _ ↦ rfl

/-- The isomorphism $F_* \cong H_*$ is compatible with the maps $F_*M \otimes F_*N \to F_*(M \otimes
N)$. -/
theorem toModulesPushforwardModulesIsoOfNatIso_μ
    (M N : _root_.SheafOfModules.{w₁} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    Functor.LaxMonoidal.μ
          (DCAG.Sheaves.RingedToposModules.pushforwardModules F.toModulesHom) M N ≫
        (toModulesPushforwardModulesIsoOfNatIso F H e he).hom.app (M ⊗ N) =
      ((toModulesPushforwardModulesIsoOfNatIso F H e he).hom.app M ⊗ₘ
          (toModulesPushforwardModulesIsoOfNatIso F H e he).hom.app N) ≫
        Functor.LaxMonoidal.μ
          (DCAG.Sheaves.RingedToposModules.pushforwardModules H.toModulesHom) M N := by
  have := F.toToposHom.adj.rightAdjoint_preservesLimits
  refine hom_ext_tensorPairing ((cancel_epi (prodComparison F.toToposHom.pushforward
    (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) M)
    (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) N))).1 ?_)
  refine Eq.trans (b := e.hom.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      M ⨯ Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)) N) ≫
    H.toToposHom.pushforward.map (tensorPairing M N)) ?_ (Eq.symm ?_)
  · rw [CategoryTheory.Functor.map_comp,
      moduleSheafFunctor_map_toModulesPushforwardModulesIsoOfNatIso_hom_app]
    exact (comp_comp_comp_of_eq
      (prodComparison_comp_tensorPairing_comp_μ F.toModulesHom M N) _).trans
      (e.hom.naturality (tensorPairing M N))
  · have hn := tensorPairing_comp_tensorHom
      ((toModulesPushforwardModulesIsoOfNatIso F H e he).hom.app M)
      ((toModulesPushforwardModulesIsoOfNatIso F H e he).hom.app N)
    rw [moduleSheafFunctor_map_toModulesPushforwardModulesIsoOfNatIso_hom_app,
      moduleSheafFunctor_map_toModulesPushforwardModulesIsoOfNatIso_hom_app] at hn
    rw [CategoryTheory.Functor.map_comp]
    exact comp_comp_comp_eq_of_eq _ _ _ _ _ _ _ hn
      (prodComparison_natural_of_natTrans e.hom).symm
      (prodComparison_comp_tensorPairing_comp_μ H.toModulesHom M N)

/-- The isomorphism $F_* \cong H_*$ is compatible with the maps $\mathcal O_Y \to F_*\mathcal O_X$.
-/
theorem toModulesPushforwardModulesIsoOfNatIso_ε :
    Functor.LaxMonoidal.ε (DCAG.Sheaves.RingedToposModules.pushforwardModules F.toModulesHom) ≫
        (toModulesPushforwardModulesIsoOfNatIso F H e he).hom.app
          (𝟙_ (_root_.SheafOfModules.{w₁} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)))) =
      Functor.LaxMonoidal.ε
        (DCAG.Sheaves.RingedToposModules.pushforwardModules H.toModulesHom) := by
  refine hom_ext_moduleSheafFunctor ?_
  rw [CategoryTheory.Functor.map_comp, moduleSheafFunctor_map_ε,
    moduleSheafFunctor_map_toModulesPushforwardModulesIsoOfNatIso_hom_app, moduleSheafFunctor_map_ε]
  exact sheafCompose_map_fSharpRing_comp_hom F H e he

/-- The isomorphism $F_* \cong H_*$ is a monoidal natural transformation. -/
instance isMonoidal_toModulesPushforwardModulesIsoOfNatIso_hom :
    NatTrans.IsMonoidal (toModulesPushforwardModulesIsoOfNatIso F H e he).hom where
  unit := toModulesPushforwardModulesIsoOfNatIso_ε F H e he
  tensor M N := toModulesPushforwardModulesIsoOfNatIso_μ F H e he M N

/-! ### Pullbacks -/

/-- The isomorphism $F^* \cong H^*$ of pullbacks of modules defined by $e$. -/
def pullbackModulesIsoOfNatIso :
    F.toModulesHom.pullbackModules ≅ H.toModulesHom.pullbackModules :=
  (pullbackAdjPushforwardModules F).leftAdjointUniq
    ((pullbackAdjPushforwardModules H).ofNatIsoRight (pushforwardModulesIsoOfNatIso F H e he).symm)

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [X.J.HasSheafCompose (forget RingCat.{w₁})] [Y.J.HasSheafCompose (forget RingCat.{w₁})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [HasSheafify X.J AddCommGrpCat.{w₁}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}]
  [HasSheafify Y.J AddCommGrpCat.{w₁}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}] in
/-- The conjugate of the isomorphism of two left adjoints defined by an isomorphism $P$ of their
right adjoints, after a change of the latter by isomorphisms. -/
private theorem conjugateEquiv_leftAdjointUniq_ofNatIsoRight_ofNatIsoRight
    {C₀ C₁ : Type*} [Category C₀] [Category C₁] {L₁ L₂ : C₀ ⥤ C₁} {R₁ R₂ R₁' R₂' : C₁ ⥤ C₀}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (t₁ : R₁ ≅ R₁') (t₂ : R₂ ≅ R₂') (P : R₁' ≅ R₂') :
    conjugateEquiv a₂ a₁ (Adjunction.leftAdjointUniq (a₁.ofNatIsoRight t₁)
        ((a₂.ofNatIsoRight t₂).ofNatIsoRight P.symm)).hom = t₂.hom ≫ P.inv ≫ t₁.inv := by
  have h := DCAG.Mates.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom
    (a₁.ofNatIsoRight t₁) (a₂.ofNatIsoRight t₂) P.symm
  rw [DCAG.CategoryTheory.conjugateEquiv_ofNatIsoRight_left,
    DCAG.CategoryTheory.conjugateEquiv_ofNatIsoRight_right] at h
  rw [← cancel_epi t₂.inv, ← cancel_mono t₁.hom]
  simpa using h

omit [HasSheafify Y.J AddCommGrpCat.{w₁}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w₁}] in
/-- The isomorphism $F^* \cong H^*$ is conjugate to $H_* \cong F_*$. -/
theorem conjugateEquiv_pullbackModulesIsoOfNatIso_hom :
    conjugateEquiv (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules H.toModulesHom)
        (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules F.toModulesHom)
        (pullbackModulesIsoOfNatIso F H e he).hom =
      (toModulesPushforwardModulesIsoOfNatIso F H e he).inv :=
  conjugateEquiv_leftAdjointUniq_ofNatIsoRight_ofNatIsoRight
    (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules F.toModulesHom)
    (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules H.toModulesHom)
    F.toModulesPushforwardIso H.toModulesPushforwardIso (pushforwardModulesIsoOfNatIso F H e he)

attribute [local instance] DCAG.SheafOfModules.RingedToposPullback.pullbackMonoidal

/-- The isomorphism $F^* \cong H^*$ is compatible with the maps $F^*(A \otimes B) \to F^*A \otimes
F^*B$ of the monoidal categories of modules. -/
theorem pullbackModulesIsoOfNatIso_hom_app_tensor_comp_δ
    (A B : _root_.SheafOfModules.{w₁} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) :
    (pullbackModulesIsoOfNatIso F H e he).hom.app (A ⊗ B) ≫
        Functor.OplaxMonoidal.δ
          (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules H.toModulesHom)
          A B =
      Functor.OplaxMonoidal.δ
          (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules F.toModulesHom)
          A B ≫
        ((pullbackModulesIsoOfNatIso F H e he).hom.app A ⊗ₘ
          (pullbackModulesIsoOfNatIso F H e he).hom.app B) := by
  have : NatTrans.IsMonoidal (conjugateEquiv
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules H.toModulesHom)
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules F.toModulesHom)
      (pullbackModulesIsoOfNatIso F H e he).hom) := by
    rw [conjugateEquiv_pullbackModulesIsoOfNatIso_hom]
    infer_instance
  exact Adjunction.app_tensor_comp_δ_of_isMonoidal_conjugateEquiv
    (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules H.toModulesHom)
    (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules F.toModulesHom)
    (pullbackModulesIsoOfNatIso F H e he).hom A B

/-- The isomorphism $F^* \cong H^*$ is compatible with the isomorphisms $F^*(A \otimes B) \cong F^*A
\otimes F^*B$ ([Stacks, Tag 03EL]). -/
theorem pullbackModulesIsoOfNatIso_hom_app_pullbackTensorIso
    (A B : _root_.SheafOfModules.{w₁} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :
    (pullbackModulesIsoOfNatIso F H e he).hom.app
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u₂, v₂, w₁, w₁, w₁} Y.O).obj A).obj B) ≫
        (DCAG.SheafOfModules.pullbackTensorIso H.toModulesHom).hom.app (A, B) =
      (DCAG.SheafOfModules.pullbackTensorIso F.toModulesHom).hom.app (A, B) ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w₁, w₁, w₁} X.O).map
            ((pullbackModulesIsoOfNatIso F H e he).hom.app A)).app
          ((F.toModulesHom.pullbackModules).obj B) ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u₁, v₁, w₁, w₁, w₁} X.O).obj
          ((H.toModulesHom.pullbackModules).obj A)).map
            ((pullbackModulesIsoOfNatIso F H e he).hom.app B) :=
  (pullbackModulesIsoOfNatIso_hom_app_tensor_comp_δ F H e he A B).trans
    (congrArg (fun t ↦ (DCAG.SheafOfModules.pullbackTensorIso F.toModulesHom).hom.app (A, B) ≫ t)
      (DCAG.SheafOfModules.Strict.tensorHom_eq_tensorSheafBifunctor_map X.O _ _))

end AlgebraicGeometry.RingedToposHom


namespace DCAG.Cohomology.DerivedPullbackOfToposHom

open _root_.DCAG.AlgebraicGeometry DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

universe u c c'

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X : AlgebraicGeometry.RingedTopos.{u, c, u}}
  {Y : AlgebraicGeometry.RingedTopos.{u, c', u}}
  [X.J.HasSheafCompose (forget RingCat.{u})] [Y.J.HasSheafCompose (forget RingCat.{u})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{u})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{u})]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify X.J (Type u)] [HasSheafify Y.J (Type u)]
  (F H : AlgebraicGeometry.RingedToposHom X Y)
  (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
  (he : F.structureRingMap ≫
    pullbackRingSheafMapOfNatTrans Y.J ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))
      e.hom = H.structureRingMap)
  (TX : DCAG.SheafOfModules.DerivedTensorProduct.{c, u, u} X.toRingedSite)
  (TY : DCAG.SheafOfModules.DerivedTensorProduct.{c', u, u} Y.toRingedSite)

/-- The isomorphism $LF^* \cong LH^*$ is compatible with $LF^*(A \otimes^L B) \cong LF^*A \otimes^L
LF^*B$ ([Stacks, Tag 07A4]). -/
theorem derivedPullbackTensorIso_pullbackModulesIsoOfNatIso :
    Functor.whiskerLeft (Functor.uncurry.obj TY.tensor)
          (derivedPullbackIsoOfPullbackModulesIso
            (AlgebraicGeometry.RingedToposHom.pullbackModulesIsoOfNatIso F H e he)).hom ≫
        (derivedPullbackTensorIso H TX TY).hom =
      (derivedPullbackTensorIso F TX TY).hom ≫
        Functor.whiskerRight (NatTrans.prod
          (derivedPullbackIsoOfPullbackModulesIso
            (AlgebraicGeometry.RingedToposHom.pullbackModulesIsoOfNatIso F H e he)).hom
          (derivedPullbackIsoOfPullbackModulesIso
            (AlgebraicGeometry.RingedToposHom.pullbackModulesIsoOfNatIso F H e he)).hom)
          (Functor.uncurry.obj TX.tensor) :=
  derivedPullbackTensorIso_transport _ TX TY
    (AlgebraicGeometry.RingedToposHom.pullbackModulesIsoOfNatIso_hom_app_pullbackTensorIso F H e he)

end DCAG.Cohomology.DerivedPullbackOfToposHom
