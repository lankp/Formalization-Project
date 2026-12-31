/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleIsoEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationAffineRepresented
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective

/-!
# Approximation along an isomorphism of algebraic spaces

An isomorphism `e : X ≅ Y` of algebraic spaces over `S` gives an equivalence of the categories of
modules on their small étale sites.  It respects quasi-coherence, perfectness,
`m`-pseudo-coherence, supports and open subspaces.  Hence approximation by perfect complexes holds
on `X` if it holds on `Y`, and it holds on every affine algebraic space.

## Main results

* `AlgebraicGeometry.Space.approximationHolds_of_iso`,
  `AlgebraicGeometry.Space.approximationByPerfectComplexes_of_iso`
* `AlgebraicGeometry.Space.approximationByPerfectComplexes_of_isAffineSpace`

## References

* [Stacks Project, Tag 08HI](https://stacks.math.columbia.edu/tag/08HI)
* [Stacks Project, Tag 08HJ](https://stacks.math.columbia.edu/tag/08HJ)
* [Stacks Project, Tag 08HM](https://stacks.math.columbia.edu/tag/08HM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y)

/-- The equivalence of the small étale sites of isomorphic algebraic spaces is cocontinuous. -/
instance isCocontinuous_smallEtaleIsoEquivalence_functor :
    (smallEtaleIsoEquivalence B S hS e).functor.IsCocontinuous
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1) :=
  (Adjunction.isCocontinuous_iff_coverPreserving _ _
      (smallEtaleIsoEquivalence B S hS e).toAdjunction).2
    (SmallEtale.coverPreserving_smallEtalePostcomp B S hS e.inv
      (isEtale_hom_hom_of_iso B S hS e.symm))

/-- The inverse of the equivalence of the small étale sites of isomorphic algebraic spaces is
cocontinuous. -/
instance isCocontinuous_smallEtaleIsoEquivalence_inverse :
    (smallEtaleIsoEquivalence B S hS e).inverse.IsCocontinuous
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
  (Adjunction.isCocontinuous_iff_coverPreserving _ _
      (smallEtaleIsoEquivalence B S hS e).symm.toAdjunction).2
    (SmallEtale.coverPreserving_smallEtalePostcomp B S hS e.hom (isEtale_hom_hom_of_iso B S hS e))

/-- The equivalence of the small étale sites of isomorphic algebraic spaces is a dense subsite. -/
instance isDenseSubsite_smallEtaleIsoEquivalence_functor :
    (smallEtaleIsoEquivalence B S hS e).functor.IsDenseSubsite
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1) :=
  Equivalence.isDenseSubsite_functor_of_isCocontinuous _ _ _

/-! ### The equivalence of module categories -/

/-- The equivalence of the categories of modules on isomorphic algebraic spaces. -/
def smallEtaleIsoModuleEquivalence :
    Modules.{u, u} B S hS Y.1 Y.2 ≌ Modules.{u, u} B S hS X.1 X.2 :=
  haveI := isContinuous_smallEtaleIsoEquivalence_functor_ringedSite B S hS e
  haveI := isContinuous_smallEtaleIsoEquivalence_inverse_ringedSite B S hS e
  SheafOfModules.pushforwardPushforwardEquivalence (smallEtaleIsoEquivalence B S hS e)
    (smallEtaleIsoStructureMap B S hS e) (smallEtaleIsoStructureMapInverse B S hS e)
    (smallEtaleIsoStructureMap_counit B S hS e) (smallEtaleIsoStructureMap_unit B S hS e)

/-- Transport of modules from `Y` to `X`. -/
abbrev isoModulePushforward : Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2 :=
  (smallEtaleIsoModuleEquivalence B S hS e).functor

/-- Transport of modules from `X` to `Y`. -/
abbrev isoModuleRestriction : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2 :=
  (smallEtaleIsoModuleEquivalence B S hS e).inverse

/-- Transport of modules from `Y` to `X` is an additive functor. -/
instance additive_isoModulePushforward : (isoModulePushforward B S hS e).Additive where
  map_add := by intros; ext; rfl

/-- Transport of modules from `X` to `Y` is an additive functor. -/
instance additive_isoModuleRestriction : (isoModuleRestriction B S hS e).Additive where
  map_add := by intros; ext; rfl

/-- Transport of modules from `Y` to `X` preserves finite limits. -/
instance preservesFiniteLimits_isoModulePushforward :
    PreservesFiniteLimits (isoModulePushforward B S hS e) :=
  inferInstanceAs (PreservesFiniteLimits (smallEtaleIsoModuleEquivalence B S hS e).functor)

/-- Transport of modules from `Y` to `X` preserves finite colimits. -/
instance preservesFiniteColimits_isoModulePushforward :
    PreservesFiniteColimits (isoModulePushforward B S hS e) :=
  inferInstanceAs (PreservesFiniteColimits (smallEtaleIsoModuleEquivalence B S hS e).functor)

/-- Transport of modules from `X` to `Y` preserves finite limits. -/
instance preservesFiniteLimits_isoModuleRestriction :
    PreservesFiniteLimits (isoModuleRestriction B S hS e) :=
  inferInstanceAs (PreservesFiniteLimits (smallEtaleIsoModuleEquivalence B S hS e).inverse)

/-- Transport of modules from `X` to `Y` preserves finite colimits. -/
instance preservesFiniteColimits_isoModuleRestriction :
    PreservesFiniteColimits (isoModuleRestriction B S hS e) :=
  inferInstanceAs (PreservesFiniteColimits (smallEtaleIsoModuleEquivalence B S hS e).inverse)

/-! ### Support -/

/-- The support of the transport of a module from `Y` to `X` is the preimage of its support. -/
theorem supportOfSheaf_isoModulePushforward (M : Modules.{u, u} B S hS Y.1 Y.2) :
    supportOfSheaf B S hS X.1
        ((SheafOfModules.toSheaf _).obj ((isoModulePushforward B S hS e).obj M)) =
      pointsMap B S hS X.1 e.hom.hom ⁻¹'
        supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf _).obj M) :=
  supportOfSheaf_sheafPushforwardContinuous_smallEtalePostcomp B S hS e.hom
    (isEtale_hom_hom_of_iso B S hS e) ((SheafOfModules.toSheaf _).obj M)

/-- The support of the transport of a module from `X` to `Y` is the preimage of its support. -/
theorem supportOfSheaf_isoModuleRestriction (M : Modules.{u, u} B S hS X.1 X.2) :
    supportOfSheaf B S hS Y.1
        ((SheafOfModules.toSheaf _).obj ((isoModuleRestriction B S hS e).obj M)) =
      pointsMap B S hS Y.1 e.inv.hom ⁻¹'
        supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) :=
  supportOfSheaf_sheafPushforwardContinuous_smallEtalePostcomp B S hS e.inv
    (isEtale_hom_hom_of_iso B S hS e.symm) ((SheafOfModules.toSheaf _).obj M)

/-! ### Quasi-coherence -/

/-- The transport of a quasi-coherent module from `X` to `Y` is quasi-coherent. -/
theorem isQuasicoherentOnSite_isoModuleRestriction (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) :
    ((isoModuleRestriction B S hS e).obj M).IsQuasicoherentOnSite :=
  have : (smallEtaleIsoEquivalence B S hS e).symm.inverse.IsDenseSubsite
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1) :=
    isDenseSubsite_smallEtaleIsoEquivalence_functor B S hS e
  have : (smallEtaleIsoEquivalence B S hS e).symm.functor.IsContinuous
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) :=
    isContinuous_smallEtaleIsoEquivalence_inverse B S hS e
  have : (smallEtaleIsoEquivalence B S hS e).symm.inverse.IsContinuous
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1) :=
    isContinuous_smallEtaleIsoEquivalence_functor B S hS e
  DCAG.SheafOfModules.isQuasicoherentOnSite_reindex (J := SmallEtale.topology B S hS X.1)
    (J' := SmallEtale.topology B S hS Y.1) (smallEtaleIsoEquivalence B S hS e).symm
    (ringStructureSheaf B S hS X.1) M (hM := hM)

/-! ### Points -/

attribute [local instance] pointTopology

/-- The maps on points of an isomorphism of algebraic spaces and of its inverse are inverse to each
other. -/
theorem pointsMap_inv_pointsMap_hom (p : points B S hS X.1) :
    pointsMap B S hS Y.1 e.inv.hom (pointsMap B S hS X.1 e.hom.hom p) = p :=
  (pointsHomeomorphOfIso B S hS ((ObjectProperty.ι _).mapIso e)).symm_apply_apply p

/-! ### The derived category -/

section Derived

attribute [local instance 10000] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective smallEtaleRingedSite_hasSheafify_over
  smallEtaleRingedSite_wEqualsLocallyBijective_over

/-- The transport of an object of `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)`. -/
def isoQcohTransport (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 :=
  ⟨(isoModuleRestriction B S hS e).mapDerivedCategory.obj E.obj, fun n ↦
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      (((isoModuleRestriction B S hS e).mapDerivedCategoryHomologyIso n).app E.obj).symm
      (isQuasicoherentOnSite_isoModuleRestriction B S hS e _ (E.property n))⟩

/-- The support of a cohomology sheaf of the transport of `E` is the preimage of the support of that
of `E`. -/
theorem supportOfSheaf_homology_isoQcohTransport
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (i : ℤ) :
    supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf _).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Y.1 Y.2) i).obj
          (isoQcohTransport B S hS e E).obj)) =
      pointsMap B S hS Y.1 e.inv.hom ⁻¹' supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj E.obj)) :=
  (supportOfSheaf_eq_of_sheafIso B S hS Y.1 Y.2 ((SheafOfModules.toSheaf _).mapIso
      (((isoModuleRestriction B S hS e).mapDerivedCategoryHomologyIso i).app E.obj))).trans
    (supportOfSheaf_isoModuleRestriction B S hS e _)

/-- The transport of an `m`-pseudo-coherent object is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_isoQcohTransport
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (m : ℤ)
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherentFrom E.obj m) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherentFrom
      (isoQcohTransport B S hS e E).obj m := by
  have := RingedSite.isPseudoCoherentFrom_pushforward_of_siteEquivalence
    (Y := smallEtaleRingedSite B S hS X.1 X.2) (X := smallEtaleRingedSite B S hS Y.1 Y.2)
    (smallEtaleIsoEquivalence B S hS e)
    (hFc := isContinuous_smallEtaleIsoEquivalence_functor_ringedSite B S hS e)
    (hIc := isContinuous_smallEtaleIsoEquivalence_inverse_ringedSite B S hS e)
    (smallEtaleIsoStructureMap B S hS e) (smallEtaleIsoStructureMapInverse B S hS e)
    (smallEtaleIsoStructureMap_counit B S hS e) (smallEtaleIsoStructureMap_unit B S hS e)
    (hψ := isIso_smallEtaleIsoStructureMapInverse B S hS e) E.obj m h
  exact this

/-- The transport of a perfect object from `Y` to `X` is perfect. -/
theorem isPerfect_isoModulePushforward (P : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (h : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect P) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect
      ((isoModulePushforward B S hS e).mapDerivedCategory.obj P) :=
  RingedSite.isPerfect_pushforward_of_siteEquivalence
    (Y := smallEtaleRingedSite B S hS Y.1 Y.2) (X := smallEtaleRingedSite B S hS X.1 X.2)
    (smallEtaleIsoEquivalence B S hS e.symm)
    (hFc := isContinuous_smallEtaleIsoEquivalence_functor_ringedSite B S hS e.symm)
    (hIc := isContinuous_smallEtaleIsoEquivalence_inverse_ringedSite B S hS e.symm)
    (smallEtaleIsoStructureMap B S hS e.symm) (smallEtaleIsoStructureMapInverse B S hS e.symm)
    (smallEtaleIsoStructureMap_counit B S hS e.symm)
    (smallEtaleIsoStructureMap_unit B S hS e.symm)
    (hψ := isIso_smallEtaleIsoStructureMapInverse B S hS e.symm) P h

/-- If approximation holds on `Y` for the transport of the triple `(Z, E, m)`, then it holds on `X`
for `(Z, E, m)`. -/
theorem approximationHolds_of_iso (Z : Set (points B S hS X.1))
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (m : ℤ)
    (h : ApproximationHolds B S hS Y.1 Y.2 (pointsMap B S hS Y.1 e.inv.hom ⁻¹' Z)
      (isoQcohTransport B S hS e E) m) :
    ApproximationHolds B S hS X.1 X.2 Z E m := by
  obtain ⟨P, hP, hsupp, α, hiso, hepi⟩ := h
  let D := CategoryTheory.Equivalence.mapDerivedCategory
    (smallEtaleIsoModuleEquivalence B S hS e)
  let c : (isoModulePushforward B S hS e).mapDerivedCategory.obj
      (isoQcohTransport B S hS e E).obj ⟶ E.obj := (D.counitIso.app E.obj).hom
  have hc : IsIso c := Iso.isIso_hom _
  refine ⟨(isoModulePushforward B S hS e).mapDerivedCategory.obj P,
    isPerfect_isoModulePushforward B S hS e P hP, fun i ↦ ?_,
    (isoModulePushforward B S hS e).mapDerivedCategory.map α ≫ c, fun i hi ↦ ?_, ?_⟩
  · intro p hp
    have := hsupp i ((supportOfSheaf_isoModulePushforward B S hS e _).subset
      ((supportOfSheaf_eq_of_sheafIso B S hS X.1 X.2 ((SheafOfModules.toSheaf _).mapIso
        (((isoModulePushforward B S hS e).mapDerivedCategoryHomologyIso i).app P))).subset hp))
    rwa [Set.mem_preimage, pointsMap_inv_pointsMap_hom] at this
  · have h₁ := (isoModulePushforward B S hS e).isIso_homologyFunctor_map_mapDerivedCategory_map
      α i (hiso i hi)
    have h₂ := (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).map_isIso c
    rw [Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ h₂
  · have h₁ := (isoModulePushforward B S hS e).epi_homologyFunctor_map_mapDerivedCategory_map
      α m hepi
    have h₂ := (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) m).map_isIso c
    rw [Functor.map_comp]
    exact @epi_comp _ _ _ _ _ _ h₁ _ (@IsIso.epi_of_iso _ _ _ _ _ h₂)

/-! ### Open subspaces -/

/-- Let the inclusion of an open subspace of `X` be quasi-compact.  Then the inclusion of its
preimage in `Y` is quasi-compact. -/
theorem isQuasiCompact_preimage_ι {G : Subfunctor X.1} (hG : IsQuasiCompact B S hS G.ι) :
    IsQuasiCompact B S hS (G.preimage e.inv.hom).ι := by
  intro W hW hWqc g
  have hsq := (IsPullback.paste_horiz (IsPullback.of_hasPullback g (G.preimage e.inv.hom).ι).flip
    (Subfunctor.isPullback_preimage e.inv.hom G)).flip
  exact IsQuasiCompactSpace.of_iso B S hS (hG W hW hWqc (g ≫ e.inv.hom)) hsq.isoPullback.symm

/-- The open subspace of `Y` on the preimage of an open subset of `|X|` is the preimage of the open
subspace of `X` on that subset. -/
theorem openSubspacesOrderIso_symm_preimage (W : Set (points B S hS X.1))
    (hW : @IsOpen _ (pointTopology B S hS X.1) W)
    (hW' : @IsOpen _ (pointTopology B S hS Y.1) (pointsMap B S hS Y.1 e.inv.hom ⁻¹' W)) :
    ((openSubspacesOrderIso B S hS Y.1 Y.2).symm ⟨_, hW'⟩).1 =
      ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨W, hW⟩).1.preimage e.inv.hom := by
  set G := (openSubspacesOrderIso B S hS X.1 X.2).symm ⟨W, hW⟩ with hGdef
  have hGr : Set.range (pointsMap B S hS G.1.toFunctor G.1.ι) = W := by
    rw [← openSubspacesOrderIso_apply B S hS _ X.2, hGdef, OrderIso.apply_symm_apply]
  have hG' : IsOpenSubspace B S hS (G.1.preimage e.inv.hom) :=
    isOpenSubspace_preimage B S hS e.inv.hom G.1 X.2 Y.2 G.2
  have : (openSubspacesOrderIso B S hS Y.1 Y.2).symm ⟨_, hW'⟩ = ⟨_, hG'⟩ := by
    apply (openSubspacesOrderIso B S hS Y.1 Y.2).injective
    rw [OrderIso.apply_symm_apply]
    apply TopologicalSpace.Opens.ext
    change pointsMap B S hS Y.1 e.inv.hom ⁻¹' W =
      Set.range (pointsMap B S hS (G.1.preimage e.inv.hom).toFunctor (G.1.preimage e.inv.hom).ι)
    rw [range_pointsMap_preimage_ι, hGr]
  rw [this]

/-! ### Approximation along an isomorphism -/

include e in
/-- Let `X ≅ Y`.  If approximation by perfect complexes holds on `Y`, then it holds on `X`. -/
theorem approximationByPerfectComplexes_of_iso
    (h : ApproximationByPerfectComplexes.{u, u} B S hS Y.1 Y.2) :
    ApproximationByPerfectComplexes.{u, u} B S hS X.1 X.2 := by
  intro Z hZ hqc
  have hZ' : IsClosed (pointsMap B S hS Y.1 e.inv.hom ⁻¹' Z) :=
    hZ.preimage (continuous_pointsMap B S hS e.inv.hom)
  have hqc' : IsQuasiCompact B S hS ((openSubspacesOrderIso B S hS Y.1 Y.2).symm
      ⟨(pointsMap B S hS Y.1 e.inv.hom ⁻¹' Z)ᶜ, hZ'.isOpen_compl⟩).1.ι := by
    have heq := openSubspacesOrderIso_symm_preimage B S hS e Zᶜ hZ.isOpen_compl
      (by rw [Set.preimage_compl]; exact hZ'.isOpen_compl)
    simp only [Set.preimage_compl] at heq
    rw [heq]
    exact isQuasiCompact_preimage_ι B S hS e hqc
  obtain ⟨r, hr⟩ := h _ hZ' hqc'
  refine ⟨r, fun E m hpc hsupp ↦ approximationHolds_of_iso B S hS e Z E m
    (hr _ m (isPseudoCoherentFrom_isoQcohTransport B S hS e E (m - r) hpc) fun i hi ↦ ?_)⟩
  exact fun p hp ↦ hsupp i hi ((supportOfSheaf_homology_isoQcohTransport B S hS e E i).subset hp)

end Derived

/-! ### Approximation on an affine algebraic space -/

section Main

attribute [local instance 10000] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective smallEtaleRingedSite_hasSheafify_over
  smallEtaleRingedSite_wEqualsLocallyBijective_over

variable (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Approximation by perfect complexes holds on an affine algebraic space. -/
@[stacks 08HM "second assertion"]
theorem approximationByPerfectComplexes_of_isAffineSpace (hXa : IsAffineSpace B S hS F) :
    ApproximationByPerfectComplexes.{u, u} B S hS F hF := by
  obtain ⟨U, hU, ⟨e₀⟩⟩ := hXa
  have := hU
  exact approximationByPerfectComplexes_of_iso B S hS
    (ObjectProperty.isoMk _ e₀ : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ≅
      ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)
    (approximationByPerfectComplexes_of_isAffine_represented B S hS U)

end Main

end AlgebraicGeometry.Space
