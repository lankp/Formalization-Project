/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MoreOnFlatness.Devissage.Complete
public import SchemeTheory.MoreOnFlatness.FiniteOverSmoothFactorization
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.Pullback
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic

/-!
# Dévissages and isomorphisms

One-step and complete dévissages are transported along isomorphisms of the source over the base and
along isomorphisms of the module.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackFreeIso`: the inverse image of a free module is free
* `AlgebraicGeometry.fiberMapOfIsPullback`: the morphism between the fibres of a cartesian square
* `AlgebraicGeometry.fiberIsoOfSourceIso`, `AlgebraicGeometry.fiberSupportHomeoOfSourceIso`: the
  fibres, and the supports on them, along an isomorphism of the source
* `AlgebraicGeometry.OneStepDevissageAt.ofSourceIso`,
  `AlgebraicGeometry.CompleteDevissageAt.ofSourceIso`: a dévissage at a point along an isomorphism
  of the source
* `AlgebraicGeometry.OneStepDevissageAt.ofModuleIso`,
  `AlgebraicGeometry.CompleteDevissageAt.ofModuleIso`: a dévissage at a point along an isomorphism
  of the module

## Main results

* `SheafOfModules.mem_supp_iff_of_iso`: isomorphic modules have the same support
* `AlgebraicGeometry.surjective_fiberMapOfIsPullback`,
  `AlgebraicGeometry.fiberMapOfIsPullback_genericPoint`: the morphism between the fibres of a
  cartesian square is surjective and maps the generic point to the generic point
* `AlgebraicGeometry.isIso_pullback_map_fromSpecResidueField`: a map of modules that is an
  isomorphism over the residue field of a point is one over the residue field of every point above
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The inverse image of the free module on `I` is the free module on `I`. -/
def pullbackFreeIso {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Type u) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free (R := Y.ringCatSheaf) I) ≅
      SheafOfModules.free (R := X.ringCatSheaf) I :=
  haveI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs ((Scheme.Modules.pushforward f).IsRightAdjoint)
  haveI : (Opens.map f.base).Final := final_of_representablyFlat _
  SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I

end AlgebraicGeometry.Scheme.Modules

/-- A functor maps a composite to an isomorphism if it maps both factors to isomorphisms. -/
lemma CategoryTheory.Functor.isIso_map_comp {C D : Type*} [Category C] [Category D]
    (G : C ⥤ D) {A B E : C} (p : A ⟶ B) (q : B ⟶ E) (hp : IsIso (G.map p))
    (hq : IsIso (G.map q)) : IsIso (G.map (p ≫ q)) := by
  have := hp
  have := hq
  rw [G.map_comp]
  infer_instance

namespace SheafOfModules

/-- The map of free modules given by an equality `m = n` is the identification of the two modules.
-/
lemma freeMap_finCast_eq_eqToHom {Y : AlgebraicGeometry.Scheme.{u}} {m n : ℕ} (hmn : m = n) :
    freeMap (R := Y.ringCatSheaf)
        (fun i : ULift.{u} (Fin m) => ULift.up (Fin.cast hmn i.down)) =
      eqToHom (congrArg (fun k => free (R := Y.ringCatSheaf) (ULift.{u} (Fin k))) hmn) := by
  subst hmn
  change freeMap (R := Y.ringCatSheaf) id = 𝟙 _
  exact (freeFunctor_map (𝟙 (ULift.{u} (Fin m)))).symm.trans (freeFunctor.map_id _)

/-- The map of free modules given by `m = m` is the identity. -/
lemma freeMap_finCast_rfl {Y : AlgebraicGeometry.Scheme.{u}} {m : ℕ} :
    freeMap (R := Y.ringCatSheaf)
      (fun i : ULift.{u} (Fin m) => ULift.up (Fin.cast rfl i.down)) = 𝟙 _ :=
  (freeMap_finCast_eq_eqToHom rfl).trans (eqToHom_refl _ _)

end SheafOfModules

/-- Equal subsets have the same local dimension at a point. -/
lemma topologicalKrullDimAt_congr {T : Type u} [TopologicalSpace T] {A B : Set T} (hAB : A = B)
    {x : T} (ha : x ∈ A) (hb : x ∈ B) :
    topologicalKrullDimAt A ⟨x, ha⟩ = topologicalKrullDimAt B ⟨x, hb⟩ := by
  subst hAB
  rfl

namespace SheafOfModules

/-- Isomorphic modules on a scheme have the same support. -/
lemma mem_supp_iff_of_iso {X : AlgebraicGeometry.Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (x : X) : x ∈ supp M ↔ x ∈ supp N := by
  rw [mem_supp_iff_nontrivial_stalk (F := M) x, mem_supp_iff_nontrivial_stalk (F := N) x]
  have hmap : IsIso e.hom.mapPresheaf :=
    inferInstanceAs (IsIso ((AlgebraicGeometry.Scheme.Modules.toPresheaf X).map e.hom))
  have hstalk : IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map e.hom.mapPresheaf) :=
    inferInstance
  have es : M.presheaf.stalk x ≃ N.presheaf.stalk x :=
    Equiv.ofBijective
      (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map e.hom.mapPresheaf))
      (ConcreteCategory.bijective_of_isIso _)
  exact es.nontrivial_congr

/-- A module isomorphic to one of finite type is of finite type. -/
lemma isFiniteType_of_iso {X : AlgebraicGeometry.Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (hM : M.IsFiniteType) : N.IsFiniteType :=
  DCAG.SheafOfModules.Site.isFiniteType_of_iso.{u, u, u} (R := X.ringCatSheaf) e hM

/-- A module isomorphic to a quasi-coherent one is quasi-coherent. -/
lemma isQuasicoherent_of_iso {X : AlgebraicGeometry.Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (hM : M.IsQuasicoherent) : N.IsQuasicoherent :=
  (isQuasicoherent X.ringCatSheaf).prop_of_iso e hM

end SheafOfModules

/-- A continuous surjection maps a generic point to a generic point. -/
private lemma isGenericPoint_univ_map_of_surjective {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {x : α} {f : α → β} (hf : Continuous f) (hfs : Function.Surjective f)
    (hx : IsGenericPoint x Set.univ) : IsGenericPoint (f x) Set.univ := by
  simpa only [Set.image_univ_of_surjective hfs, closure_univ] using hx.image hf

/-- A continuous surjection maps the generic point to the generic point. -/
lemma IsGenericPoint.map_eq_of_surjective {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T0Space β] {x : α} {y : β} {f : α → β} (hf : Continuous f)
    (hfs : Function.Surjective f) (hx : IsGenericPoint x Set.univ)
    (hy : IsGenericPoint y Set.univ) : f x = y :=
  (isGenericPoint_univ_map_of_surjective hf hfs hx).eq hy

/-- An open embedding into an irreducible space maps the generic point to the generic point. -/
lemma IsGenericPoint.map_eq_of_isOpenEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T0Space β] [PreirreducibleSpace β] {a : α} {b : β} {j : α → β}
    (hj : Topology.IsOpenEmbedding j) (ha : IsGenericPoint a Set.univ)
    (hb : IsGenericPoint b Set.univ) : j a = b := by
  have hdense : Dense (Set.range j) :=
    (by simpa only [Set.image_univ] using hj.isOpenMap Set.univ isOpen_univ :
      IsOpen (Set.range j)).dense ⟨j a, a, rfl⟩
  refine IsGenericPoint.eq ?_ hb
  simpa only [Set.image_univ, hdense.closure_eq] using ha.image hj.continuous

/-! ### Fibres of a cartesian square -/

namespace AlgebraicGeometry

variable {Y Y' S S' : Scheme.{u}} {pY : Y' ⟶ Y} {g' : Y' ⟶ S'} {g : Y ⟶ S} {h : S' ⟶ S}

/-- The morphism from the fibre of `g'` over `s'` to the fibre of `g` over `h s'`, for a cartesian
square with `g' ≫ h = pY ≫ g`. -/
def fiberMapOfIsPullback (hsq : IsPullback pY g' g h) (s' : S') :
    g'.fiber s' ⟶ g.fiber (h s') :=
  pullback.map _ _ _ _ pY (Spec.map (h.residueFieldMap s')) h hsq.w.symm (by simp)

/-- The morphism between the fibres of a cartesian square is compatible with `pY`. -/
@[reassoc]
lemma fiberMapOfIsPullback_comp_fiberι (hsq : IsPullback pY g' g h) (s' : S') :
    fiberMapOfIsPullback hsq s' ≫ g.fiberι (h s') = g'.fiberι s' ≫ pY := by
  dsimp [fiberMapOfIsPullback, Scheme.Hom.fiber, Scheme.Hom.fiberι]
  rw [pullback.lift_fst]

/-- The morphism between the fibres of a cartesian square is surjective. -/
lemma surjective_fiberMapOfIsPullback (hsq : IsPullback pY g' g h) (s' : S') :
    Function.Surjective (fiberMapOfIsPullback hsq s').base := by
  have hres : Surjective (Spec.map (h.residueFieldMap s')) :=
    ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective (fiberMapOfIsPullback hsq s') :=
    MorphismProperty.of_isPullback
      (isPullback_fiberToSpecResidueField_of_isPullback hsq s').flip hres
  exact (fiberMapOfIsPullback hsq s').surjective

/-- If the fibres are geometrically irreducible, then the morphism between the fibres of a cartesian
square maps the generic point to the generic point. -/
lemma fiberMapOfIsPullback_genericPoint (hsq : IsPullback pY g' g h) {s : S} {s' : S'}
    (hs : h s' = s) [GeometricallyIrreducible g] [GeometricallyIrreducible g']
    {η : g'.fiber s'} (hη : IsGenericPoint η Set.univ) {ξ : g.fiber s}
    (hξ : IsGenericPoint ξ Set.univ) :
    fiberMapOfIsPullback hsq s' η = (fiberIsoOfEq g hs).inv ξ :=
  IsGenericPoint.map_eq_of_surjective (fiberMapOfIsPullback hsq s').continuous
    (surjective_fiberMapOfIsPullback hsq s') hη
    (isGenericPoint_univ_map_of_surjective (fiberIsoOfEq g hs).inv.continuous
      (fiberIsoOfEq g hs).inv.surjective hξ)

/-- If a map of modules is an isomorphism over the residue field of `j y'`, then its inverse image
is one over the residue field of `y'`. -/
lemma isIso_pullback_map_fromSpecResidueField {Y Y' : Scheme.{u}} (j : Y' ⟶ Y)
    {M N : Y.Modules} (α : M ⟶ N) (y' : Y')
    (hα : IsIso ((Scheme.Modules.pullback (Y.fromSpecResidueField (j y'))).map α)) :
    IsIso ((Scheme.Modules.pullback (Y'.fromSpecResidueField y')).map
      ((Scheme.Modules.pullback j).map α)) := by
  have := hα
  have hcomp : IsIso ((Scheme.Modules.pullback
      (Spec.map (j.residueFieldMap y') ≫ Y.fromSpecResidueField (j y'))).map α) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp
      (Spec.map (j.residueFieldMap y')) (Y.fromSpecResidueField (j y'))) α).mp
        (inferInstanceAs (IsIso ((Scheme.Modules.pullback
          (Spec.map (j.residueFieldMap y'))).map
            ((Scheme.Modules.pullback (Y.fromSpecResidueField (j y'))).map α))))
  refine (NatIso.isIso_map_iff
    (Scheme.Modules.pullbackComp (Y'.fromSpecResidueField y') j) α).mpr ?_
  rwa [← j.SpecMap_residueFieldMap_fromSpecResidueField y']

/-! ### Isomorphisms of the source -/

section SourceIso

variable {X X' S : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S} {F : X.Modules} {F' : X'.Modules}

/-- An isomorphism over `S` induces an isomorphism of the fibres over a point of `S`. -/
def fiberIsoOfSourceIso (e : X' ≅ X) (he : e.hom ≫ f = f') (t : S) :
    f'.fiber t ≅ f.fiber t := by
  let m : f'.fiber t ⟶ f.fiber t :=
    pullback.map f' (S.fromSpecResidueField t) f (S.fromSpecResidueField t)
      e.hom (𝟙 _) (𝟙 S) (by simp only [Category.comp_id]; exact he.symm) (by simp)
  haveI : IsIso m := by
    change IsIso (pullback.map f' (S.fromSpecResidueField t) f (S.fromSpecResidueField t)
      e.hom (𝟙 _) (𝟙 S) _ _)
    infer_instance
  exact asIso m

/-- The isomorphism of the fibres is compatible with the isomorphism of the schemes. -/
@[reassoc]
lemma fiberIsoOfSourceIso_hom_comp_fiberι (e : X' ≅ X) (he : e.hom ≫ f = f') (t : S) :
    (fiberIsoOfSourceIso e he t).hom ≫ f.fiberι t = f'.fiberι t ≫ e.hom := by
  dsimp only [fiberIsoOfSourceIso, Scheme.Hom.fiberι, pullback.map]
  exact pullback.lift_fst _ _ _

/-- An isomorphism over `S`, with an isomorphism of the modules, induces a homeomorphism of the
supports of the modules on the fibres. -/
def fiberSupportHomeoOfSourceIso [F.IsFiniteType] (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') (t : S) :
    SheafOfModules.supp ((Scheme.Modules.pullback (f'.fiberι t)).obj F') ≃ₜ
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι t)).obj F) := by
  have hFT : ((Scheme.Modules.pullback (f.fiberι t)).obj F).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType (f.fiberι t).toLRSHom.toShHom F
  have hmod : (Scheme.Modules.pullback (fiberIsoOfSourceIso e he t).hom).obj
      ((Scheme.Modules.pullback (f.fiberι t)).obj F) ≅
      (Scheme.Modules.pullback (f'.fiberι t)).obj F' :=
    (Scheme.Modules.pullbackComp (fiberIsoOfSourceIso e he t).hom (f.fiberι t)).app F ≪≫
      (Scheme.Modules.pullbackCongr (fiberIsoOfSourceIso_hom_comp_fiberι e he t)).app F ≪≫
      ((Scheme.Modules.pullbackComp (f'.fiberι t) e.hom).app F).symm ≪≫
      (Scheme.Modules.pullback (f'.fiberι t)).mapIso eF
  refine (fiberIsoOfSourceIso e he t).hom.homeomorph.subtype fun a => ?_
  rw [← SheafOfModules.mem_supp_iff_of_iso hmod a,
    DCAG.Modules.supp_pullback (fiberIsoOfSourceIso e he t).hom]
  rfl

/-- The homeomorphism of the supports is the restriction of the isomorphism of the fibres. -/
@[simp]
lemma fiberSupportHomeoOfSourceIso_coe [F.IsFiniteType] (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') (t : S)
    (a : SheafOfModules.supp ((Scheme.Modules.pullback (f'.fiberι t)).obj F')) :
    (fiberSupportHomeoOfSourceIso e he eF t a).val = (fiberIsoOfSourceIso e he t).hom a.val :=
  rfl

/-- The dimension of the support on a fibre is invariant under isomorphisms over `S`. -/
lemma topologicalKrullDim_fiberSupport_of_sourceIso [F.IsFiniteType] (e : X' ≅ X)
    (he : e.hom ≫ f = f') (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') (t : S) :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback (f'.fiberι t)).obj F'))
      = topologicalKrullDim
        (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι t)).obj F)) :=
  IsHomeomorph.topologicalKrullDim_eq _
    (fiberSupportHomeoOfSourceIso e he eF t).isHomeomorph

/-- Whether a point lies in the support on its fibre is invariant under isomorphisms over `S`. -/
lemma mem_fiberSupport_iff_of_sourceIso [F.IsFiniteType] [F'.IsFiniteType] (e : X' ≅ X)
    (he : e.hom ≫ f = f') (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') (x' : X') :
    f'.asFiber x' ∈
        SheafOfModules.supp ((Scheme.Modules.pullback (f'.fiberι (f' x'))).obj F') ↔
      f.asFiber (e.hom x') ∈
        SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (e.hom x')))).obj F) := by
  subst he
  rw [DCAG.Modules.supp_pullback, DCAG.Modules.supp_pullback,
    ← SheafOfModules.supp_eq_of_iso eF, DCAG.Modules.supp_pullback]
  simp only [Set.mem_preimage, Scheme.Hom.fiberι_asFiber]

/-- The local dimension of the support on the fibre is invariant under isomorphisms over `S`. -/
lemma topologicalKrullDimAt_fiberSupport_of_sourceIso [F.IsFiniteType] (e : X' ≅ X)
    (he : e.hom ≫ f = f') (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') (x' : X')
    (hm : f'.asFiber x' ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f'.fiberι (f' x'))).obj F'))
    (hm' : f.asFiber (e.hom x') ∈
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (e.hom x')))).obj F)) :
    topologicalKrullDimAt
        (SheafOfModules.supp ((Scheme.Modules.pullback (f'.fiberι (f' x'))).obj F'))
        ⟨f'.asFiber x', hm⟩ =
      topologicalKrullDimAt
        (SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f (e.hom x')))).obj F))
        ⟨f.asFiber (e.hom x'), hm'⟩ := by
  subst he
  have hval : (fiberSupportHomeoOfSourceIso (f := f) e rfl eF ((e.hom ≫ f) x')
      ⟨(e.hom ≫ f).asFiber x', hm⟩).val = f.asFiber (e.hom x') := by
    apply (f.fiberι ((e.hom ≫ f) x')).isEmbedding.injective
    rw [fiberSupportHomeoOfSourceIso_coe, ← Scheme.Hom.comp_apply,
      fiberIsoOfSourceIso_hom_comp_fiberι, Scheme.Hom.comp_apply,
      Scheme.Hom.fiberι_asFiber]
    exact (f.fiberι_asFiber (e.hom x')).symm
  refine Eq.trans (topologicalKrullDimAt_eq_of_homeomorph
    (fiberSupportHomeoOfSourceIso (f := f) e rfl eF ((e.hom ≫ f) x')) ⟨_, hm⟩) ?_
  exact congrArg _ (Subtype.ext hval)

variable [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
  [LocallyOfFiniteType f'] [F'.IsQuasicoherent] [F'.IsFiniteType]

/-- The isomorphism of `F'` with the direct image of the module on `Z` under `Z ⟶ X ≅ X'`. -/
def OneStepDevissage.sourceIsoModuleIso (e : X' ≅ X)
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : OneStepDevissage f F s) :
    F' ≅ (Scheme.Modules.pushforward (D.i ≫ e.inv)).obj D.G :=
  haveI : IsClosedImmersion D.i := D.closed_immersion
  haveI : D.G.IsQuasicoherent := D.quasi_coherent_G
  have hsq : IsPullback (𝟙 D.Z) (D.i ≫ e.inv) D.i e.hom := .of_horiz_isIso ⟨by simp⟩
  haveI : IsIso ((AffinePushforward.baseChangeNatTrans hsq.w).app D.G) :=
    AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom hsq D.G
  eF.symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso D.module_iso ≪≫
    asIso ((AffinePushforward.baseChangeNatTrans hsq.w).app D.G) ≪≫
    (Scheme.Modules.pushforward (D.i ≫ e.inv)).mapIso ((Scheme.Modules.pullbackId D.Z).app D.G)

/-- The transport of a one-step dévissage along an isomorphism of the source over `S`
and one of the modules. Only the closed immersion changes, by composition with the inverse. -/
def OneStepDevissage.ofSourceIso (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : OneStepDevissage f F s) :
    OneStepDevissage f' F' s := by
  haveI : IsClosedImmersion D.i := D.closed_immersion
  haveI : LocallyOfFinitePresentation D.i := D.finite_presentation.1
  haveI : QuasiCompact D.i := D.finite_presentation.2.1
  haveI : QuasiSeparated D.i := D.finite_presentation.2.2
  haveI : IsAffine X := D.affine_X
  exact
    { Z := D.Z
      Y := D.Y
      i := D.i ≫ e.inv
      π := D.π
      g := D.g
      G := D.G
      quasi_coherent_G := D.quasi_coherent_G
      finite_type_G := D.finite_type_G
      over_base := by rw [← he, ← D.over_base]; simp
      affine_X := IsAffine.of_isIso e.hom
      affine_S := D.affine_S
      affine_Z := D.affine_Z
      affine_Y := D.affine_Y
      closed_immersion := inferInstance
      finite_presentation := ⟨inferInstance, inferInstance, inferInstance⟩
      module_iso := D.sourceIsoModuleIso e eF
      finite := D.finite
      smooth := D.smooth
      geometrically_irreducible := D.geometrically_irreducible
      fiber_dimension := fun t => (D.fiber_dimension t).trans
        (topologicalKrullDim_fiberSupport_of_sourceIso e he eF s).symm }

/-- The transport along an isomorphism of the source keeps the closed subscheme `Z`. -/
@[simp] lemma OneStepDevissage.ofSourceIso_Z (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : OneStepDevissage f F s) :
    (OneStepDevissage.ofSourceIso e he eF D).Z = D.Z := rfl

/-- The transport along an isomorphism of the source keeps the smooth scheme `Y`. -/
@[simp] lemma OneStepDevissage.ofSourceIso_Y (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : OneStepDevissage f F s) :
    (OneStepDevissage.ofSourceIso e he eF D).Y = D.Y := rfl

/-- The transport along an isomorphism `e` of the source composes the closed immersion with
`e⁻¹`. -/
@[simp] lemma OneStepDevissage.ofSourceIso_i (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : OneStepDevissage f F s) :
    (OneStepDevissage.ofSourceIso e he eF D).i = D.i ≫ e.inv := rfl

/-- The transport along an isomorphism of the source keeps the finite morphism `π`. -/
@[simp] lemma OneStepDevissage.ofSourceIso_π (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : OneStepDevissage f F s) :
    (OneStepDevissage.ofSourceIso e he eF D).π = D.π := rfl

/-- The transport along an isomorphism of the source keeps the smooth morphism `g`. -/
@[simp] lemma OneStepDevissage.ofSourceIso_g (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : OneStepDevissage f F s) :
    (OneStepDevissage.ofSourceIso e he eF D).g = D.g := rfl

/-- The transport along an isomorphism of the source keeps the module on `Z`. -/
@[simp] lemma OneStepDevissage.ofSourceIso_G (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : OneStepDevissage f F s) :
    (OneStepDevissage.ofSourceIso e he eF D).G = D.G := rfl

/-- The transport of a one-step dévissage at a point along an isomorphism of the source over `S`
and one of the modules. -/
def OneStepDevissageAt.ofSourceIso (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {x : X} {x' : X'} (hx : e.hom x' = x)
    (P : OneStepDevissageAt f F x) : OneStepDevissageAt f' F' x' := by
  subst he
  subst hx
  have hm : (e.hom ≫ f).asFiber x' ∈ SheafOfModules.supp
      ((Scheme.Modules.pullback ((e.hom ≫ f).fiberι ((e.hom ≫ f) x'))).obj F') :=
    (mem_fiberSupport_iff_of_sourceIso (f := f) e rfl eF x').mpr P.mem_fiber_support
  exact
    { toOneStepDevissage := OneStepDevissage.ofSourceIso e rfl eF P.toOneStepDevissage
      mem_fiber_support := hm
      dimension :=
        (topologicalKrullDimAt_fiberSupport_of_sourceIso (f := f) e rfl eF x' hm
            P.mem_fiber_support).trans
          (P.dimension.trans
            (topologicalKrullDim_fiberSupport_of_sourceIso (f := f) e rfl eF _).symm)
      z := P.z
      y := P.y
      i_z := by
        change e.inv (P.toOneStepDevissage.i P.z) = x'
        rw [P.i_z]
        exact congrArg (fun k : X' ⟶ X' => k x') e.hom_inv_id
      π_z := P.π_z
      g_y := P.g_y
      fiber_eq_singleton := P.fiber_eq_singleton
      residueField_purelyTranscendental := P.residueField_purelyTranscendental }

/-- The transport of a stage of a complete dévissage along an isomorphism of the source over `S`
and one of the modules. -/
def DevissageStage.ofSourceIso (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} (D : DevissageStage f F s) :
    DevissageStage f' F' s where
  oneStep := OneStepDevissage.ofSourceIso e he eF D.oneStep
  rank := D.rank
  alpha := D.alpha
  genericPoint := D.genericPoint
  genericPoint_spec := D.genericPoint_spec
  genericFiber_isIso := D.genericFiber_isIso

end SourceIso

section ChainSourceIso

variable {X X' S : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S} {F : X.Modules} {F' : X'.Modules}
  [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent] [ht : F.IsFiniteType]
  [hl' : LocallyOfFiniteType f'] [hq' : F'.IsQuasicoherent] [ht' : F'.IsFiniteType]

/-- The transport of a chain of stages along an isomorphism of the source over `S` and one of the
modules. Only the first stage changes. -/
def DevissageChain.ofSourceIso {s : S} (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F')
    (C : DevissageChain s X f F hl hq ht) : DevissageChain s X' f' F' hl' hq' ht' :=
  match C with
  | .last stage hzero => .last (stage.ofSourceIso e he eF) hzero
  | .more stage hqC htC hlY tail => .more (stage.ofSourceIso e he eF) hqC htC hlY tail

/-- The transport of a complete dévissage along an isomorphism of the source over `S`
and one of the modules. -/
def NonemptyCompleteDevissage.ofSourceIso {s : S} (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F')
    (D : NonemptyCompleteDevissage f F s) : NonemptyCompleteDevissage f' F' s :=
  ⟨D.chain.ofSourceIso e he eF⟩

/-- The distinguished point of the smooth scheme of a stage lies over the base point. -/
lemma PointedDevissageStage.g_y {s : S} {x : X} {stage : DevissageStage f F s}
    (P : PointedDevissageStage f F s x stage) (hx : f x = s) : stage.oneStep.g P.y = s := by
  cases hx
  cases stage with
  | mk step rank alpha genericPoint genericPoint_spec genericFiber_isIso =>
    cases P with
    | mk atPoint sameOneStep y sameY =>
      cases sameOneStep
      cases sameY
      exact atPoint.g_y

/-- The transport of the distinguished points of a stage along an isomorphism of the source over `S`
and one of the modules. -/
def PointedDevissageStage.ofSourceIso (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} {x : X} {x' : X'}
    (hx : e.hom x' = x) (hfx : f x = s) {stage : DevissageStage f F s}
    (P : PointedDevissageStage f F s x stage) :
    PointedDevissageStage f' F' s x' (stage.ofSourceIso e he eF) where
  atPoint := P.atPoint.ofSourceIso e he eF hx
  sameOneStep := by
    subst he
    subst hx
    subst hfx
    exact heq_of_eq (congrArg (OneStepDevissage.ofSourceIso e rfl eF)
      (eq_of_heq P.sameOneStep))
  y := P.y
  sameY := by
    subst he
    subst hx
    exact P.sameY

/-- The transport of the distinguished points of a chain along an isomorphism of the source over `S`
and one of the modules. -/
def PointedDevissageChain.ofSourceIso (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {s : S} {x : X} {x' : X'}
    (hx : e.hom x' = x) (hfx : f x = s) {C : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x C) :
    PointedDevissageChain s X' f' F' hl' hq' ht' x' (C.ofSourceIso e he eF) :=
  match C, P with
  | .last _ _, .last _ stage hzero pointed =>
    .last x' (stage.ofSourceIso e he eF) hzero (pointed.ofSourceIso e he eF hx hfx)
  | .more _ _ _ _ _, .more _ stage hqC htC hlY tail pointed pt =>
    .more x' (stage.ofSourceIso e he eF) hqC htC hlY tail
      (pointed.ofSourceIso e he eF hx hfx) pt

/-- The transport of a complete dévissage at a point along an isomorphism of the source over `S`
and one of the modules. -/
def NonemptyCompleteDevissageAt.ofSourceIso (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {x : X} {x' : X'} (hx : e.hom x' = x)
    (D : NonemptyCompleteDevissageAt f F x) : NonemptyCompleteDevissageAt f' F' x' := by
  subst he
  subst hx
  exact
    { toNonemptyCompleteDevissage := D.toNonemptyCompleteDevissage.ofSourceIso e rfl eF
      pointed := D.pointed.ofSourceIso e rfl eF rfl rfl }

/-- The transport of a complete or empty dévissage at a point along an isomorphism of the source
over `S` and one of the modules. -/
def CompleteDevissageAt.ofSourceIso (e : X' ≅ X) (he : e.hom ≫ f = f')
    (eF : (Scheme.Modules.pullback e.hom).obj F ≅ F') {x : X} {x' : X'} (hx : e.hom x' = x)
    (D : CompleteDevissageAt f F x) : CompleteDevissageAt f' F' x' :=
  match D with
  | .empty hzero =>
    .empty (((Scheme.Modules.pullback e.hom).map_isZero hzero).of_iso eF.symm)
  | .nonempty data => .nonempty (data.ofSourceIso e he eF hx)

end ChainSourceIso

/-! ### Isomorphisms of the modules -/

section ModuleIso

variable {X S : Scheme.{u}} {f : X ⟶ S} {F F' : X.Modules} [LocallyOfFiniteType f]
  [F.IsQuasicoherent] [F.IsFiniteType] [F'.IsQuasicoherent] [F'.IsFiniteType]

/-- The transport of a one-step dévissage at a point to an isomorphic module. -/
def OneStepDevissageAt.ofModuleIso {x : X} (D : OneStepDevissageAt f F x) (e : F' ≅ F) :
    OneStepDevissageAt f F' x :=
  have hsupp : SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F') =
      SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) :=
    SheafOfModules.supp_eq_of_iso ((Scheme.Modules.pullback (f.fiberι (f x))).mapIso e)
  { D with
    toOneStepDevissage :=
      { D.toOneStepDevissage with
        module_iso := e ≪≫ D.toOneStepDevissage.module_iso
        fiber_dimension := fun t => (D.toOneStepDevissage.fiber_dimension t).trans
          (congrArg (fun T : Set (f.fiber (f x)) => topologicalKrullDim T) hsupp).symm }
    mem_fiber_support := hsupp.ge D.mem_fiber_support
    dimension := (topologicalKrullDimAt_congr hsupp _ D.mem_fiber_support).trans
      (D.dimension.trans
        (congrArg (fun T : Set (f.fiber (f x)) => topologicalKrullDim T) hsupp).symm) }

/-- A one-step dévissage at a point with the module on the closed subscheme replaced by an
isomorphic one. -/
def OneStepDevissageAt.ofClosedModuleIso {x : X} (D : OneStepDevissageAt f F x)
    (G : D.toOneStepDevissage.Z.Modules) (hq : G.IsQuasicoherent) (ht : G.IsFiniteType)
    (e : G ≅ D.toOneStepDevissage.G) : OneStepDevissageAt f F x :=
  { D with
    toOneStepDevissage :=
      { D.toOneStepDevissage with
        G := G
        quasi_coherent_G := hq
        finite_type_G := ht
        module_iso := D.toOneStepDevissage.module_iso ≪≫
          (Scheme.Modules.pushforward D.toOneStepDevissage.i).mapIso e.symm } }

/-- The module on `Z` of `D.ofClosedModuleIso 𝒢` is `𝒢`. -/
@[simp]
lemma OneStepDevissageAt.ofClosedModuleIso_G {x : X} (D : OneStepDevissageAt f F x)
    (G : D.toOneStepDevissage.Z.Modules) (hq : G.IsQuasicoherent) (ht : G.IsFiniteType)
    (e : G ≅ D.toOneStepDevissage.G) :
    (D.ofClosedModuleIso G hq ht e).toOneStepDevissage.G = G := rfl

/-- The transport of a one-step dévissage to an isomorphic module. -/
def OneStepDevissage.ofModuleIso {s : S} (D : OneStepDevissage f F s) (e : F' ≅ F) :
    OneStepDevissage f F' s :=
  { D with
    module_iso := e ≪≫ D.module_iso
    fiber_dimension := fun t => (D.fiber_dimension t).trans
      (congrArg (fun T : Set (f.fiber s) => topologicalKrullDim T)
        (SheafOfModules.supp_eq_of_iso
          ((Scheme.Modules.pullback (f.fiberι s)).mapIso e))).symm }

/-- The transport along an isomorphism of modules keeps the closed subscheme `Z`. -/
@[simp] lemma OneStepDevissage.ofModuleIso_Z {s : S} (D : OneStepDevissage f F s) (e : F' ≅ F) :
    (D.ofModuleIso e).Z = D.Z := rfl

/-- The transport along an isomorphism of modules keeps the smooth scheme `Y`. -/
@[simp] lemma OneStepDevissage.ofModuleIso_Y {s : S} (D : OneStepDevissage f F s) (e : F' ≅ F) :
    (D.ofModuleIso e).Y = D.Y := rfl

/-- The transport along an isomorphism of modules keeps the closed immersion. -/
@[simp] lemma OneStepDevissage.ofModuleIso_i {s : S} (D : OneStepDevissage f F s) (e : F' ≅ F) :
    (D.ofModuleIso e).i = D.i := rfl

/-- The transport along an isomorphism of modules keeps the finite morphism `π`. -/
@[simp] lemma OneStepDevissage.ofModuleIso_π {s : S} (D : OneStepDevissage f F s) (e : F' ≅ F) :
    (D.ofModuleIso e).π = D.π := rfl

/-- The transport along an isomorphism of modules keeps the smooth morphism `g`. -/
@[simp] lemma OneStepDevissage.ofModuleIso_g {s : S} (D : OneStepDevissage f F s) (e : F' ≅ F) :
    (D.ofModuleIso e).g = D.g := rfl

/-- The transport along an isomorphism of modules keeps the module on `Z`. -/
@[simp] lemma OneStepDevissage.ofModuleIso_G {s : S} (D : OneStepDevissage f F s) (e : F' ≅ F) :
    (D.ofModuleIso e).G = D.G := rfl

/-- The transport of a stage of a complete dévissage to an isomorphic module. -/
def DevissageStage.ofModuleIso {s : S} (D : DevissageStage f F s) (e : F' ≅ F) :
    DevissageStage f F' s :=
  { D with oneStep := D.oneStep.ofModuleIso e }

/-- The one-step dévissage of a transported stage is the transport of its one-step dévissage. -/
@[simp] lemma DevissageStage.ofModuleIso_oneStep {s : S} (D : DevissageStage f F s)
    (e : F' ≅ F) : (D.ofModuleIso e).oneStep = D.oneStep.ofModuleIso e := rfl

/-- The transport along an isomorphism of modules keeps the rank of a stage. -/
@[simp] lemma DevissageStage.ofModuleIso_rank {s : S} (D : DevissageStage f F s) (e : F' ≅ F) :
    (D.ofModuleIso e).rank = D.rank := rfl

end ModuleIso

section ChainModuleIso

variable {X S : Scheme.{u}} {s : S} {f : X ⟶ S} {F F' : X.Modules}
  [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent] [ht : F.IsFiniteType]
  [hq' : F'.IsQuasicoherent] [ht' : F'.IsFiniteType]

/-- The transport of a chain of stages to an isomorphic module. Only the first stage changes. -/
def DevissageChain.ofModuleIso (C : DevissageChain s X f F hl hq ht) (e : F' ≅ F) :
    DevissageChain s X f F' hl hq' ht' :=
  match C with
  | .last stage hzero => .last (stage.ofModuleIso e) hzero
  | .more stage hqC htC hlY tail => .more (stage.ofModuleIso e) hqC htC hlY tail

/-- The transport of a complete dévissage to an isomorphic module. -/
def NonemptyCompleteDevissage.ofModuleIso (D : NonemptyCompleteDevissage f F s) (e : F' ≅ F) :
    NonemptyCompleteDevissage f F' s :=
  ⟨D.chain.ofModuleIso e⟩

/-- The transport of the distinguished points of a stage to an isomorphic module. -/
def PointedDevissageStage.ofModuleIso {x : X} {stage : DevissageStage f F (f x)}
    (P : PointedDevissageStage f F (f x) x stage) (e : F' ≅ F) :
    PointedDevissageStage f F' (f x) x (stage.ofModuleIso e) where
  atPoint := P.atPoint.ofModuleIso e
  sameOneStep :=
    heq_of_eq (congrArg (fun A : OneStepDevissage f F (f x) => A.ofModuleIso e)
      (eq_of_heq P.sameOneStep))
  y := P.y
  sameY := P.sameY

/-- The transport of the distinguished points of a chain to an isomorphic module. -/
def PointedDevissageChain.ofModuleIso {x : X} {C : DevissageChain (f x) X f F hl hq ht}
    (P : PointedDevissageChain (f x) X f F hl hq ht x C) (e : F' ≅ F) :
    PointedDevissageChain (f x) X f F' hl hq' ht' x (C.ofModuleIso e) :=
  match C, P with
  | .last _ _, .last x stage hzero pointed =>
    .last x (stage.ofModuleIso e) hzero (pointed.ofModuleIso e)
  | .more _ _ _ _ _, .more x stage hqC htC hlY tail pointed pt =>
    .more x (stage.ofModuleIso e) hqC htC hlY tail (pointed.ofModuleIso e) pt

/-- The transport of a complete dévissage at a point to an isomorphic module. -/
def NonemptyCompleteDevissageAt.ofModuleIso {x : X} (D : NonemptyCompleteDevissageAt f F x)
    (e : F' ≅ F) : NonemptyCompleteDevissageAt f F' x where
  toNonemptyCompleteDevissage := D.toNonemptyCompleteDevissage.ofModuleIso e
  pointed := D.pointed.ofModuleIso e

/-- The transport of a complete or empty dévissage at a point to an isomorphic module. -/
def CompleteDevissageAt.ofModuleIso {x : X} (D : CompleteDevissageAt f F x) (e : F' ≅ F) :
    CompleteDevissageAt f F' x :=
  match D with
  | .empty hzero => .empty (hzero.of_iso e)
  | .nonempty data => .nonempty (data.ofModuleIso e)

end ChainModuleIso

end AlgebraicGeometry

end
