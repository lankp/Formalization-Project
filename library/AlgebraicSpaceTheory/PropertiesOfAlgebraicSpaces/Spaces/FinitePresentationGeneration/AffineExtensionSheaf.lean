/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/AffineExtensionSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImageRepresentableInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardAffineGeometry
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardRelation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.QuasicoherentExtension.Basic
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# Free modules and isomorphisms on the small étale site

Statements used to extend a module of finite presentation from a quasi-compact open of an affine
algebraic space.

## Main results

* `AlgebraicGeometry.Space.AffineExtension.freeHomEquiv_symm_app_freeSectionsMap`: the value of a
  morphism out of a free module on a finitely supported family.
* `AlgebraicGeometry.Space.AffineExtension.isIso_of_bijective_app_of_coversTop`: a morphism of
  modules is an isomorphism if it is bijective over the affine charts over a covering chart.
* `AlgebraicGeometry.Space.AffineExtension.isFinitePresentationOnSite_of_isFinitePresentation`:
  Mathlib's finite presentation implies finite presentation on the site.
* `AlgebraicGeometry.Space.AffineExtension.isQuasiCompact_of_isAffineSpace`: a morphism from a
  quasi-compact algebraic space to an affine one is quasi-compact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.AffineExtension

/-! ### Free modules on a general site -/

section Unit

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The morphism from the unit module given by a global section `s` sends a scalar `b` to `b •
s`. -/
theorem unitHomEquiv_symm_val_app (M : SheafOfModules.{u} R) (s : M.sections) (W : Cᵒᵖ)
    (b : R.obj.obj W) : (M.unitHomEquiv.symm s).val.app W b = b • s.eval W := by
  have h3 : (M.unitHomEquiv.symm s).val.app W (1 : R.obj.obj W) = s.eval W := by
    rw [← SheafOfModules.unitHomEquiv_apply_coe, Equiv.apply_symm_apply]
  calc _ = ((M.unitHomEquiv.symm s).val.app W).hom (b • (1 : R.obj.obj W)) := by
        rw [smul_eq_mul, mul_one]
    _ = _ := (((M.unitHomEquiv.symm s).val.app W).hom.map_smul b (1 : R.obj.obj W)).trans
        (congrArg (b • ·) h3)

end Unit

section Free

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism from a free module given by global sections `s i` sends a finitely supported family
`c` to `∑ i, c i • s i`. -/
theorem freeHomEquiv_symm_app_freeSectionsMap (M : SheafOfModules.{u} R) {I : Type u}
    (s : I → M.sections) (W : Cᵒᵖ) (c : I →₀ R.obj.obj W) :
    (M.freeHomEquiv.symm s).val.app W (DCAG.Sites.freeSectionsMap (R := R) I W c) =
      Finsupp.linearCombination (R.obj.obj W) (fun i ↦ (s i).eval W) c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single i b =>
    rw [DCAG.Sites.freeSectionsMap_single, Finsupp.linearCombination_single]
    have h : SheafOfModules.ιFree i ≫ M.freeHomEquiv.symm s = M.unitHomEquiv.symm (s i) := by
      rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply, Equiv.apply_symm_apply]
    have h' := congrArg (fun f ↦ f.val.app W b) h
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app] at h'
    rwa [unitHomEquiv_symm_val_app] at h'

/-- The section of a free module given by a finitely supported family is compatible with
restriction. -/
theorem map_freeSectionsMap {I : Type u} {W W' : Cᵒᵖ} (f : W ⟶ W') (c : I →₀ R.obj.obj W) :
    (SheafOfModules.free (R := R) I).val.map f (DCAG.Sites.freeSectionsMap (R := R) I W c) =
      DCAG.Sites.freeSectionsMap (R := R) I W'
        (Finsupp.mapRange (R.obj.map f) (map_zero _) c) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      ((congrArg _ Finsupp.mapRange_zero).trans (map_zero _)).symm)
  | add f₁ g₁ hf hg =>
    refine (congrArg _ (map_add _ _ _)).trans ((map_add _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) hf hg).trans
      ((congrArg _ (Finsupp.mapRange_add (map_add _) _ _)).trans (map_add _ _ _)).symm
  | single i b =>
    rw [DCAG.Sites.freeSectionsMap_single, Finsupp.mapRange_single,
      DCAG.Sites.freeSectionsMap_single]
    exact (PresheafOfModules.naturality_apply (SheafOfModules.ιFree (R := R) i).val f b).symm

end Free

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Isomorphisms detected on affine charts over a covering chart -/

section IsoCriterion

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The sieve of the morphisms to `U` that factor through an affine chart with a morphism to
`T₁`. -/
def affineOverSieve (T₁ : SmallEtale B S hS X) (U : SmallEtale B S hS X) : Sieve U where
  arrows W g := ∃ (A : SmallEtale B S hS X) (a : W ⟶ A) (b : A ⟶ U),
    IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj A) ∧
      Nonempty (A ⟶ T₁) ∧ a ≫ b = g
  downward_closed := by
    rintro W W' g ⟨A, a, b, hA, hT, rfl⟩ h
    exact ⟨A, h ≫ a, b, hA, hT, by simp⟩

include hX in
/-- If the chart `T₁` covers `X`, then the sieve `affineOverSieve` is covering. -/
theorem affineOverSieve_mem {T₁ : SmallEtale B S hS X}
    (hT₁ : (SmallEtale.topology B S hS X).CoversTop (fun _ : PUnit.{u + 2} ↦ T₁))
    (U : SmallEtale B S hS X) :
    affineOverSieve B S hS T₁ U ∈ SmallEtale.topology B S hS X U := by
  refine (SmallEtale.topology B S hS X).transitive (hT₁ U) _ fun W g hg ↦ ?_
  obtain ⟨-, ⟨t⟩⟩ := (Sieve.mem_ofObjects_iff _ g).1 hg
  refine (SmallEtale.topology B S hS X).superset_covering ?_
    ((SmallEtale.isCoverDense_affineEtaleInclusion B S hS X hX).is_cover W)
  rintro W' h ⟨⟨A, lift, map, fac⟩⟩
  exact ⟨(AffineEtale.inclusion B S hS X).obj A, lift, map ≫ g, A.property, ⟨map ≫ t⟩,
    by rw [← Category.assoc, fac]⟩

include hX in
/-- Let the chart `T₁` cover `X`. A morphism of modules that is bijective on the sections over every
affine chart with a morphism to `T₁` is an isomorphism. -/
theorem isIso_of_bijective_app_of_coversTop {T₁ : SmallEtale B S hS X}
    (hT₁ : (SmallEtale.topology B S hS X).CoversTop (fun _ : PUnit.{u + 2} ↦ T₁))
    {M N : Modules.{u, u} B S hS X hX} (φ : M ⟶ N)
    (h : ∀ A : SmallEtale B S hS X,
      IsAffine ((SmallEtale.toOver B S hS X ⋙ BigFppfOver.toScheme B S hS).obj A) →
        Nonempty (A ⟶ T₁) → Function.Bijective (φ.val.app (op A))) :
    IsIso φ := by
  have hinj : PresheafOfModules.IsLocallyInjective (smallEtaleRingedSite B S hS X hX).J
      φ.val := by
    refine ⟨fun {U} x y hxy ↦ ?_⟩
    refine (SmallEtale.topology B S hS X).superset_covering ?_
      (affineOverSieve_mem B S hS hX hT₁ U.unop)
    rintro W g ⟨A, a, b, hA, hT, rfl⟩
    refine (Presheaf.equalizerSieve x y).downward_closed ?_ a
    refine (h A hA hT).1 ?_
    exact (NatTrans.naturality_apply ((PresheafOfModules.toPresheaf _).map φ.val) b.op x).trans
      ((congrArg (((PresheafOfModules.toPresheaf _).obj N.val).map b.op) hxy).trans
        (NatTrans.naturality_apply ((PresheafOfModules.toPresheaf _).map φ.val) b.op y).symm)
  have hsurj : PresheafOfModules.IsLocallySurjective (smallEtaleRingedSite B S hS X hX).J
      φ.val := by
    refine ⟨fun {U} s ↦ ?_⟩
    refine (SmallEtale.topology B S hS X).superset_covering ?_
      (affineOverSieve_mem B S hS hX hT₁ U)
    rintro W g ⟨A, a, b, hA, hT, rfl⟩
    refine (Presheaf.imageSieve _ s).downward_closed ?_ a
    exact (h A hA hT).2 (((PresheafOfModules.toPresheaf _).obj N.val).map b.op s)
  exact DCAG.SheafOfModules.isIso_of_isLocallyBijective φ

end IsoCriterion

/-! ### The two renderings of finite presentation -/

/-- A module of finite presentation in Mathlib's sense on an algebraic space is of finite
presentation on the small étale site. -/
theorem isFinitePresentationOnSite_of_isFinitePresentation {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (M : Modules.{u, u} B S hS X hX)
    (hM : M.IsFinitePresentation) : SheafOfModules.IsFinitePresentationOnSite M := by
  classical
  obtain ⟨D, hD⟩ := hM.exists_quasicoherentData
  refine ⟨fun U ↦ ⟨{p : Σ W : (smallEtaleRingedSite B S hS X hX).C, (W ⟶ U) //
    ∃ i, Nonempty (p.1 ⟶ D.X i)},
    fun p ↦ p.1.1, fun p ↦ p.1.2, ?_, fun p ↦ ?_⟩⟩
  · refine (SmallEtale.topology B S hS X).superset_covering ?_ (D.coversTop U)
    intro W g hg
    obtain ⟨i, ⟨t⟩⟩ := (Sieve.mem_ofObjects_iff _ _).1 hg
    exact Sieve.ofArrows_mk (fun p : {p : Σ W : (smallEtaleRingedSite B S hS X hX).C, (W ⟶ U) //
      ∃ i, Nonempty (p.1 ⟶ D.X i)} ↦ p.1.1) (fun p ↦ p.1.2) ⟨⟨W, g⟩, i, ⟨t⟩⟩
  · obtain ⟨i, ⟨t⟩⟩ := p.2
    have := hD.isFinite_presentation i
    have : ∀ Z : (smallEtaleRingedSite B S hS X hX).C,
        HasSheafify ((smallEtaleRingedSite B S hS X hX).J.over Z) AddCommGrpCat.{u} :=
      fun _ ↦ AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    have : ∀ (V W : (smallEtaleRingedSite B S hS X hX).C) (f : W ⟶ V),
        PreservesColimitsOfSize.{u, u} (SheafOfModules.overMap.{u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O) f) :=
      fun _ _ f ↦ DCAG.SheafOfModules.overMap_preservesColimits _ f
    exact SheafOfModules.HasFiniteGlobalPresentation.of_presentation
      (DCAG.SheafOfModules.LocalKernel.presentationOver (M := M) t (D.presentation i))
      inferInstance

/-! ### Quasi-compactness of morphisms to affine spaces -/

/-- A morphism from a quasi-compact algebraic space to an affine scheme is quasi-compact. -/
theorem isQuasiCompact_to_yoneda {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hXqc : IsQuasiCompactSpace B S hS X)
    {T : BigFppfOver B S hS} (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (s : X ⟶ yoneda.obj T) : IsQuasiCompact B S hS s := by
  obtain ⟨W, a, hWaff, hasurj, -⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X hX).mp hXqc
  refine isQuasiCompact_of_forall_isQuasiCompactSpace_pullback B S hS s fun U hU p ↦ ?_
  have h' : IsQuasiCompactSpace B S hS (pullback (a ≫ s) p) :=
    isQuasiCompactSpace_of_iso B S hS (pullbackSymmetry p (a ≫ s))
      (isQuasiCompact_yoneda_of_isAffine B S hS (a ≫ s) hWaff hT (yoneda.obj U)
        (isAlgebraicSpace_yoneda B S hS U) (isQuasiCompact_yoneda_of_compact B S hS U hU) p)
  exact isQuasiCompactSpace_of_iso B S hS (pullbackSymmetry s p)
    (isQuasiCompactSpace_pullback_of_isSurjective B S hS p s a
      (isAlgebraicSpace_yoneda B S hS U) (isAlgebraicSpace_yoneda B S hS T) hX
      (isAlgebraicSpace_yoneda B S hS W) (isSurjective_of_presheafSurjective B S hS a hasurj)
      rfl h')

/-- A morphism from a quasi-compact algebraic space to an affine algebraic space is
quasi-compact. -/
theorem isQuasiCompact_of_isAffineSpace {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hXqc : IsQuasiCompactSpace B S hS X)
    (hY : IsAffineSpace B S hS Y) (f : X ⟶ Y) : IsQuasiCompact B S hS f := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hY
  have : Mono e.hom := IsIso.mono_of_iso _
  exact IsQuasiCompact.of_comp_mono B S hS f e.hom
    (isQuasiCompact_to_yoneda B S hS hX hXqc hT (f ≫ e.hom))

end AlgebraicGeometry.Space.AffineExtension

end
