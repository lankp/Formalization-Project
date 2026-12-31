/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationGeneration/GeometryChartCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.Basic
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpaceRationalFunctionChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.GeometryAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleIsoCongr
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SheavesOnSpaces.RingedSpace.OfSheaf
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.FiberSequence
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic

/-!
# A finite affine chart cover with affine overlaps

An algebraic space isomorphic to a quasi-compact scheme in which the intersection of two affine
opens is affine, for instance an open subscheme of an affine scheme, has a finite cover by affine
charts with affine overlaps, given by affine opens of the scheme.

## Main results

* `AlgebraicGeometry.Space.nonempty_finiteAffineChartCover_of_iso`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Two morphisms to an étale chart whose structure morphism is a monomorphism are equal. -/
theorem SmallEtale.hom_ext_of_mono {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Y Z : SmallEtale B S hS F} (hZ : Mono Z.1.hom) (a b : Y ⟶ Z) : a = b := by
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  apply yoneda.map_injective
  exact (cancel_mono Z.1.hom).1 ((CostructuredArrow.w a.hom).trans (CostructuredArrow.w b.hom).symm)

/-- An isomorphism of presheaves is injective on points. -/
theorem pointsMap_injective_of_iso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    Function.Injective (pointsMap B S hS F e.hom) := by
  intro x y h
  have h₁ : ∀ z, pointsMap B S hS F (e.hom ≫ e.inv) z = z := fun z ↦ by
    rw [e.hom_inv_id]
    exact congrFun (pointsMap_id B S hS F) z
  rw [← h₁ x, ← h₁ y, pointsMap_comp_apply, pointsMap_comp_apply, h]

/-- Let `C` be a chart that is injective on points, and let the chart `Y` map to the charts of the
opens `U` and `V` of `C`. Then the points of `Y` lie in the chart of `U ⊓ V`. -/
theorem range_pointsMap_subset_openChart_inf {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (C : SmallEtale B S hS F)
    (hinj : Function.Injective (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom))
    {U V : (chartScheme C).Opens} {Y : SmallEtale B S hS F}
    (a : Y ⟶ openChart B S hS F C U) (b : Y ⟶ openChart B S hS F C V) :
    Set.range (pointsMap B S hS _ Y.1.hom) ⊆
      Set.range (pointsMap B S hS _ (openChart B S hS F C (U ⊓ V)).1.hom) := by
  rintro _ ⟨y, rfl⟩
  have key : ∀ {W : (chartScheme C).Opens} (c : Y ⟶ openChart B S hS F C W),
      pointsMap B S hS _ Y.1.hom y ∈
        Set.range (pointsMap B S hS _ (openChart B S hS F C W).1.hom) := fun c ↦ by
    rw [← CostructuredArrow.w c.hom, pointsMap_comp_apply]
    exact ⟨_, rfl⟩
  have h₁ := key a
  have h₂ := key b
  rw [range_pointsMap_openChart] at h₁ h₂ ⊢
  obtain ⟨p, hp, hpe⟩ := h₁
  obtain ⟨q, hq, hqe⟩ := h₂
  obtain rfl : p = q := hinj (hpe.trans hqe.symm)
  exact ⟨_, ⟨hp, hq⟩, hpe⟩

/-- Let `e : F ≅ O` be an isomorphism with a representable presheaf. Opens that cover `O` give
charts that cover `F`. -/
theorem coversTop_openChart_isoChart {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {O : BigFppfOver B S hS} (e : F ≅ yoneda.obj O) {ι : Type*}
    (U : ι → (chartScheme (isoChart B S hS e.symm)).Opens) (hU : ∀ x, ∃ k, x ∈ U k) :
    (SmallEtale.topology B S hS F).CoversTop
      fun k ↦ openChart B S hS F (isoChart B S hS e.symm) (U k) := by
  intro Y
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro x
  let g := (isoChartIsTerminal B S hS e).from Y
  obtain ⟨k, hk⟩ := hU (chartSchemeMap g x)
  refine ⟨openChart B S hS F Y (chartSchemeMap g ⁻¹ᵁ U k),
    openChartInclusion B S hS F Y _,
    (Sieve.mem_ofObjects_iff _ _).2 ⟨k, ⟨openChartRestrict B S hS F g (U k)⟩⟩, ?_⟩
  rw [toScheme_map_toOver_map_openChartInclusion]
  exact (Scheme.Opens.range_ι (chartSchemeMap g ⁻¹ᵁ U k)).symm ▸ hk

/-- A quasi-compact scheme is covered by finitely many affine opens. -/
private theorem exists_affineOpens_fin_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ (n : ℕ) (U : Fin n → X.Opens), (∀ k, IsAffineOpen (U k)) ∧ ∀ x, ∃ k, x ∈ U k := by
  obtain ⟨s, hs, htop⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : X.Opens))).1 isCompact_univ
  have := hs.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨n, fun k ↦ (e.symm k).1, fun k ↦ (e.symm k).1.2, fun x ↦ ?_⟩
  have hx : x ∈ ⨆ i ∈ s, (i : X.Opens) := htop ▸ TopologicalSpace.Opens.mem_top x
  obtain ⟨i, hi, hx⟩ : ∃ i ∈ s, x ∈ (i : X.Opens) := by simpa using hx
  exact ⟨e ⟨i, hi⟩, by simpa using hx⟩

/-- An algebraic space isomorphic to a quasi-compact scheme `O`, in which the intersection of two
affine opens is affine, has a finite affine chart cover with affine overlaps. -/
theorem nonempty_finiteAffineChartCover_of_iso (P : AlgebraicSpaces B S hS)
    {O : BigFppfOver B S hS} (eP : P.1 ≅ yoneda.obj O)
    (hO : CompactSpace ((BigFppfOver.toScheme B S hS).obj O))
    (hsep : ∀ U V : ((BigFppfOver.toScheme B S hS).obj O).Opens,
      IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V)) :
    Nonempty (FiniteAffineChartCover B S hS P) := by
  let C := isoChart B S hS eP.symm
  have hC : IsOpenImmersion B S hS C.1.hom := isOpenImmersion_of_isIso B S hS eP.inv
  have : CompactSpace (chartScheme C) := hO
  obtain ⟨n, U, hU, hcov⟩ := exists_affineOpens_fin_cover (chartScheme C)
  have hmono (k : Fin n) : Mono (openChart B S hS P.1 C (U k)).1.hom :=
    mono_of_presheaf_isOpenImmersion (isOpenImmersion_openChart C hC (U k))
  refine ⟨{
    ι := Fin n
    finite := inferInstance
    T := fun k ↦ openChart B S hS P.1 C (U k)
    isAffine := hU
    coversTop := coversTop_openChart_isoChart B S hS eP U hcov
    T₂ := fun k l ↦ openChart B S hS P.1 C (U k ⊓ U l)
    p₁ := fun k l ↦ openChartHomOfLE B S hS P.1 C inf_le_left
    p₂ := fun k l ↦ openChartHomOfLE B S hS P.1 C inf_le_right
    isAffine₂ := fun k l ↦ hsep _ _ (hU k) (hU l)
    factor := fun k l Y a b ↦ ?_ }⟩
  obtain ⟨σ, hσ⟩ := exists_hom_of_range_pointsMap_subset _ (isOpenImmersion_openChart C hC _)
    Y.1.hom (range_pointsMap_subset_openChart_inf B S hS C
      (pointsMap_injective_of_iso B S hS eP.symm) a b)
  exact ⟨ObjectProperty.homMk (CostructuredArrow.homMk σ hσ),
    SmallEtale.hom_ext_of_mono B S hS (hmono k) _ _,
    SmallEtale.hom_ext_of_mono B S hS (hmono l) _ _⟩

end AlgebraicGeometry.Space
