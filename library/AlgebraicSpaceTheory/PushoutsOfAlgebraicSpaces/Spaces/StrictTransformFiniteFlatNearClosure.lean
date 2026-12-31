/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformFiniteFlatNearClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FieldPointGaloisDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformFunctoriality
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SpecStalkInSite
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.QuasiFiniteAtComposition
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartwiseVanishing
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleSplitting
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FibreDimension
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatteningMorphism
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteNormalization
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativeDimensionDenseOpen
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.UnramifiedMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ImmersionSchemeTheoreticallyDenseOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactYoneda
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportFlatPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSchemeTheoreticImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSmulOfAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointOfFieldValuedPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StrictTransformIsoNearClosure
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.EtaleCompactificationProperExtension
public import SchemeTheory.MoreOnFlatness.Flattening.VanishingAfterBaseChange
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeFinitePresentation

/-!
# A flat cover of the closure of an étale part, after a blowup

Let `f : X ⟶ Y` be a proper morphism of quasi-compact and quasi-separated algebraic spaces, `V ⊆ Y`
a quasi-compact open subspace, and `A` a closed subspace of `f⁻¹(V)` at whose points `f` is étale.

## Main results

* `AlgebraicGeometry.Space.isOpen_setOf_isEtaleAt`: the étale locus is open
* `AlgebraicGeometry.Space.exists_isAdmissibleBlowup_isFlat_cover`: there are a `V`-admissible
  blowup `Y' ⟶ Y` and a morphism from an algebraic space flat over `Y'` to the strict transform of
  `X` whose image contains the closure of `A`

## References

* [Stacks Project, Tag 0F48](https://stacks.math.columbia.edu/tag/0F48)
* [Stacks Project, Tag 0F46](https://stacks.math.columbia.edu/tag/0F46)
* [Stacks Project, Tag 087E](https://stacks.math.columbia.edu/tag/087E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The strict transform of a proper morphism is proper. -/
theorem isProper_strictTransformSpaceToBlowUp_of_isProper {A X A' : AlgebraicSpaces B S hS}
    (f : X ⟶ A) (b : A' ⟶ A) (E : Subfunctor A'.1) (hf : IsProper B S hS f.hom) :
    IsProper B S hS (strictTransformSpaceToBlowUp B S hS f b E).hom :=
  isProper_comp B S hS (strictTransformSpace B S hS f b E).2
    (strictTransformPullback B S hS f b).2 A'.2 _ _
    (isProper_of_isClosedImmersion B S hS (strictTransformSpace B S hS f b E).2
      (strictTransformPullback B S hS f b).2 _ (strictTransform B S hS f b E).2.2)
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_fiberProduct B S hS f b) hf)

/-! ### The étale locus -/

/-- The étale locus of a morphism is open. -/
theorem isOpen_setOf_isEtaleAt {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    IsOpen {x : points B S hS X | IsEtaleAt B S hS f x} := by
  refine isOpen_iff_forall_mem_open.2 fun x ⟨U, hU, x', hx', het⟩ ↦ ?_
  refine ⟨Set.range (pointsMap B S hS U.toFunctor U.ι), ?_,
    isOpen_range_pointsMap_of_isOpenImmersion B S hS _ hU.2, ⟨x', hx'⟩⟩
  rintro _ ⟨y', rfl⟩
  exact ⟨U, hU, y', rfl, het⟩

/-- A morphism étale at the image of a point under an étale morphism is étale at this point after
composition. -/
theorem isEtaleAt_comp_of_isEtale {N X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hN : IsAlgebraicSpace B S hS N) (hX : IsAlgebraicSpace B S hS X) (ψ : N ⟶ X)
    (hψ : IsEtale B S hS ψ) (f : X ⟶ Y) (n : points B S hS N)
    (h : IsEtaleAt B S hS f (pointsMap B S hS N ψ n)) :
    IsEtaleAt B S hS (ψ ≫ f) n := by
  obtain ⟨U, hU, x', hx', het⟩ := h
  have hN' : IsOpenSubspace B S hS (U.preimage ψ) := isOpenSubspace_preimage B S hS ψ U hX hN hU
  obtain ⟨n', hn'⟩ : n ∈ Set.range (pointsMap B S hS _ (U.preimage ψ).ι) := by
    rw [range_pointsMap_preimage_ι]
    exact ⟨x', hx'⟩
  refine ⟨U.preimage ψ, hN', n', hn', ?_⟩
  rw [← Category.assoc, ← Subfunctor.fromPreimage_ι U ψ, Category.assoc]
  exact isEtale_comp B S hS (isEtale_fromPreimage_of_isOpenSubspace hN hX ψ hψ U hU) het

/-- Let `c₁ : X₁ ⟶ X` be a blowup and `U ⊆ X` an open subspace off its center.  An étale morphism `N
⟶ X₁` into `c₁⁻¹(U)` is étale over `X`. -/
theorem isEtale_comp_of_range_le_preimage {X X₁ : AlgebraicSpaces B S hS}
    {Zc : ClosedSubspaces B S hS X.1} {c₁ : X₁ ⟶ X} (hb : IsBlowupAlong B S hS Zc c₁)
    (U : OpenSubspaces B S hS X.1)
    (hUZ : Disjoint (subspacePointSet B S hS X.1 U.1) (subspacePointSet B S hS X.1 Zc.1))
    {N : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (ν : N ⟶ X₁.1) (hν : IsEtale B S hS ν)
    (hrange : Subfunctor.range ν ≤ U.1.preimage c₁.hom) : IsEtale B S hS (ν ≫ c₁.hom) := by
  set C := openComplementOfClosedSubspace B S hS X Zc
  have hUC : U.1 ≤ C.1 := le_openComplementOfClosedSubspace Zc U hUZ
  have hle : Subfunctor.range ν ≤ C.1.preimage c₁.hom :=
    hrange.trans fun _ _ hx ↦ hUC _ hx
  have := isIso_fromPreimage_openComplement hb
  have hν' : ν = Subfunctor.lift ν hle ≫ (C.1.preimage c₁.hom).ι := (Subfunctor.lift_ι ν hle).symm
  have hlift : IsEtale B S hS (Subfunctor.lift ν hle) :=
    isEtale_of_comp_mono B S hS _ (C.1.preimage c₁.hom).ι (hν' ▸ hν)
  rw [hν', Category.assoc, ← Subfunctor.fromPreimage_ι]
  exact isEtale_comp B S hS hlift (isEtale_comp B S hS (isEtale_of_isIso B S hS _)
    (isEtale_ι_of_isOpenSubspace C.2))

/-- A point off the center of a blowup is the image of a point of the blowup. -/
private theorem exists_pointsMap_eq_of_isBlowupAlong {X X₁ : AlgebraicSpaces B S hS}
    {Z₁ : ClosedSubspaces B S hS X.1} {c₁ : X₁ ⟶ X} (hc₁ : IsBlowupAlong B S hS Z₁ c₁)
    {x : points B S hS X.1} (hx : x ∉ subspacePointSet B S hS X.1 Z₁.1) :
    ∃ x₁, pointsMap B S hS _ c₁.hom x₁ = x := by
  have := isIso_fromPreimage_openComplement hc₁
  obtain ⟨y, rfl⟩ : x ∈ subspacePointSet B S hS X.1
      (openComplementOfClosedSubspace B S hS X Z₁).1 := by
    rwa [subspacePointSet_openComplement]
  obtain ⟨z, rfl⟩ := pointsMap_surjective_of_isIso B S hS
    ((openComplementOfClosedSubspace B S hS X Z₁).1.fromPreimage c₁.hom) y
  exact ⟨pointsMap B S hS _ ((openComplementOfClosedSubspace B S hS X Z₁).1.preimage c₁.hom).ι z,
    by rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, Subfunctor.fromPreimage_ι]⟩

/-- Let `U` be a quasi-compact open subspace of a quasi-separated algebraic space `X`, and `A` a
closed subspace of `U` at whose points `f : X ⟶ Y` is étale.  Then `A` and the points of `U` at
which `f` is not étale are contained in disjoint closed constructible subsets of `|U|`. -/
private theorem exists_isConstructible_disjoint_of_isEtaleAt
    {X : AlgebraicSpaces B S hS} (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X.1 ⟶ Y) (U : OpenSubspaces B S hS X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor) (A : ClosedSubspaces B S hS U.1.toFunctor)
    (het : ∀ a : points B S hS A.1.toFunctor,
      IsEtaleAt B S hS f (pointsMap B S hS _ (A.1.ι ≫ U.1.ι) a)) :
    ∃ T T' : Set (points B S hS U.1.toFunctor), IsClosed T ∧ IsClosed T' ∧
      Topology.IsConstructible T ∧ Topology.IsConstructible T' ∧
        Set.range (pointsMap B S hS _ A.1.ι) ⊆ T ∧
          (∀ u, ¬ IsEtaleAt B S hS f (pointsMap B S hS _ U.1.ι u) → u ∈ T') ∧ Disjoint T T' := by
  classical
  have : CompactSpace (points B S hS U.1.toFunctor) :=
    compactSpace_points_of_isQuasiCompactSpace B S hS U.2.1 hUqc
  have : QuasiSeparatedSpace (points B S hS X.1) :=
    quasiSeparatedSpace_points_of_isAbsolutelyQuasiSeparated B S hS X.1 X.2 hXqs
  have : QuasiSeparatedSpace (points B S hS U.1.toFunctor) :=
    (isOpenEmbedding_pointsMap B S hS U.1.ι U.2.2).quasiSeparatedSpace
  have : PrespectralSpace (points B S hS U.1.toFunctor) := prespectralSpace_points B S hS _ U.2.1
  have hT' : IsClosed (pointsMap B S hS _ U.1.ι ⁻¹' {x | IsEtaleAt B S hS f x}ᶜ) :=
    (isOpen_setOf_isEtaleAt f).isClosed_compl.preimage (continuous_pointsMap B S hS _)
  obtain ⟨T, T', hT, hT'', hTc, hT'c, hAT, hET, hTT'⟩ :=
    Topology.exists_isConstructible_isClosed_supersets_of_disjoint
      (isClosed_range_pointsMap_of_isClosedImmersion B S hS U.2.1 _ A.2.2) hT'
      (Set.disjoint_left.2 fun _ ⟨a, ha⟩ hx ↦ hx (by
        rw [← ha, Set.mem_ofPred_eq, ← pointsMap_comp_apply]
        exact het a))
  exact ⟨T, T', hT, hT'', hTc, hT'c, hAT, fun u hu ↦ hET hu, hTT'⟩

/-- Let `U` be a quasi-compact open subspace of a quasi-compact and quasi-separated algebraic space
`X`, and `A` a closed subspace of `U` at whose points `f : X ⟶ Y` is étale.  There are a blowup `X₁
⟶ X` in a closed subspace of finite presentation off `U` and a quasi-compact open subspace of `X₁`
which contains the closure of the preimage of `A`, such that `f` is étale at the images of its
points in `U`. -/
private theorem exists_isBlowupAlong_isQuasiCompactSpace_openSubspace {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X.1 ⟶ Y) (U : OpenSubspaces B S hS X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1.toFunctor) (A : ClosedSubspaces B S hS U.1.toFunctor)
    (het : ∀ a : points B S hS A.1.toFunctor,
      IsEtaleAt B S hS f (pointsMap B S hS _ (A.1.ι ≫ U.1.ι) a)) :
    ∃ (X₁ : AlgebraicSpaces B S hS) (c : X₁ ⟶ X) (Z₁ : ClosedSubspaces B S hS X.1)
      (O : OpenSubspaces B S hS X₁.1), IsFinitePresentation B S hS Z₁.1.ι ∧
      Disjoint (subspacePointSet B S hS X.1 U.1) (subspacePointSet B S hS X.1 Z₁.1) ∧
      IsBlowupAlong B S hS Z₁ c ∧ IsQuasiCompactSpace B S hS O.1.toFunctor ∧
      closure (pointsMap B S hS _ c.hom ⁻¹' Set.range (pointsMap B S hS _ (A.1.ι ≫ U.1.ι))) ⊆
        subspacePointSet B S hS X₁.1 O.1 ∧
      ∀ x, pointsMap B S hS _ (O.1.ι ≫ c.hom) x ∈ subspacePointSet B S hS X.1 U.1 →
        IsEtaleAt B S hS f (pointsMap B S hS _ (O.1.ι ≫ c.hom) x) := by
  obtain ⟨T, T', hT, hT', hTc, hT'c, hAT, hET, hTT'⟩ :=
    exists_isConstructible_disjoint_of_isEtaleAt hXqs f U hUqc A het
  obtain ⟨X₁, c, ⟨Z₁, hZ₁fp, hZ₁U, hc⟩, hsep⟩ :=
    exists_isAdmissibleBlowup_disjoint_closure hXqc hXqs U hUqc T T' hT hT' hTc hT'c hTT'
  obtain ⟨hX₁qc, hX₁qs⟩ :=
    isQuasiCompactSpace_and_isAbsolutelyQuasiSeparated_of_isBlowupAlong hXqc hXqs hZ₁fp hc
  have : CompactSpace (points B S hS X₁.1) :=
    compactSpace_points_of_isQuasiCompactSpace B S hS X₁.2 hX₁qc
  have : QuasiSeparatedSpace (points B S hS X₁.1) :=
    quasiSeparatedSpace_points_of_isAbsolutelyQuasiSeparated B S hS X₁.1 X₁.2 hX₁qs
  have : PrespectralSpace (points B S hS X₁.1) := prespectralSpace_points B S hS _ X₁.2
  obtain ⟨G, hGc, hGo, hTG, hGT'⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    isClosed_closure.isCompact isClosed_closure.isOpen_compl
    (Set.subset_compl_iff_disjoint_right.2 hsep)
  have hG := range_pointsMap_ι_openSubspaceOfPoints B S hS G
  refine ⟨X₁, c, Z₁, ⟨openSubspaceOfPoints B S hS X₁.1 G,
    isOpenSubspace_openSubspaceOfPoints B S hS X₁.2 G hGo⟩, hZ₁fp, hZ₁U, hc,
    isQuasiCompactSpace_openSubspaceOfPoints hGo hGc, (closure_mono ?_).trans (hTG.trans hG.ge),
    fun x ⟨u, hu⟩ ↦ ?_⟩
  · rw [pointsMap_comp, Set.range_comp]
    exact Set.preimage_mono (Set.image_mono hAT)
  · by_contra hx
    refine hGT' (hG.subset ⟨x, rfl⟩) (subset_closure ⟨u, hET u (by rwa [hu]), ?_⟩)
    rw [hu, pointsMap_comp_apply]

/-- Let `c : X₁ ⟶ X` be a blowup whose center does not meet `f⁻¹(V)`, and `O` an open subspace of
`X₁` such that `f : X ⟶ Y` is étale at the images of the points of `O` over `V`.  Then `O ⟶ Y` is
étale over `V`. -/
private theorem isEtale_pullback_snd_of_isEtaleAt {X Y X₁ : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    {c : X₁ ⟶ X} {Z₁ : ClosedSubspaces B S hS X.1} (hc : IsBlowupAlong B S hS Z₁ c)
    (V : OpenSubspaces B S hS Y.1) (hZ₁ : Disjoint
      (subspacePointSet B S hS X.1 (V.1.preimage f.hom)) (subspacePointSet B S hS X.1 Z₁.1))
    (O : OpenSubspaces B S hS X₁.1)
    (h : ∀ x, pointsMap B S hS _ (O.1.ι ≫ c.hom) x ∈
      subspacePointSet B S hS X.1 (V.1.preimage f.hom) →
        IsEtaleAt B S hS f.hom (pointsMap B S hS _ (O.1.ι ≫ c.hom) x)) :
    IsEtale B S hS (pullback.snd (O.1.ι ≫ c.hom ≫ f.hom) V.1.ι) := by
  set g := O.1.ι ≫ c.hom ≫ f.hom
  set N := V.1.preimage g
  have hN : IsOpenSubspace B S hS N := isOpenSubspace_preimage B S hS g V.1 Y.2 O.2.1 V.2
  have hψ : IsEtale B S hS (N.ι ≫ O.1.ι ≫ c.hom) := by
    refine isEtale_comp_of_range_le_preimage hc
      ⟨_, isOpenSubspace_preimage B S hS f.hom V.1 Y.2 X.2 V.2⟩ hZ₁ (N.ι ≫ O.1.ι)
      (isEtale_comp B S hS (isEtale_ι_of_isOpenSubspace hN) (isEtale_ι_of_isOpenSubspace O.2)) ?_
    rintro T _ ⟨y, rfl⟩
    exact y.2
  have hψE (n) : IsEtaleAt B S hS f.hom (pointsMap B S hS _ (N.ι ≫ O.1.ι ≫ c.hom) n) := by
    rw [pointsMap_comp_apply]
    refine h _ ?_
    rw [subspacePointSet_preimage, Set.mem_preimage, ← pointsMap_comp_apply, ← pointsMap_comp_apply]
    change pointsMap B S hS _ (N.ι ≫ g) n ∈ _
    rw [← Subfunctor.fromPreimage_ι V.1 g, pointsMap_comp_apply]
    exact Set.mem_range_self _
  have hNet : IsEtale B S hS (V.1.fromPreimage g) := by
    refine isEtale_of_comp_mono B S hS _ V.1.ι ?_
    rw [Subfunctor.fromPreimage_ι]
    exact isEtale_of_forall_isEtaleAt B S hS hN.1 Y.2 _ fun n ↦
      isEtaleAt_comp_of_isEtale hN.1 X.2 _ hψ f.hom n (hψE n)
  have hsq := (Subfunctor.isPullback_preimage g V.1).flip
  rw [← hsq.isoPullback_inv_snd]
  exact isEtale_comp B S hS (isEtale_of_isIso B S hS _) hNet

/-- A quasi-compact open subspace of a quasi-compact and quasi-separated algebraic space which is
proper over `Y` is of finite type and quasi-separated over `Y`. -/
private theorem isFiniteType_and_isQuasiSeparated_ι_comp
    {X₁ Y : AlgebraicSpaces B S hS} (hX₁qc : IsQuasiCompactSpace B S hS X₁.1)
    (hX₁qs : IsAbsolutelyQuasiSeparated B S hS X₁.1) (O : OpenSubspaces B S hS X₁.1)
    (hO : IsQuasiCompactSpace B S hS O.1.toFunctor) {h : X₁.1 ⟶ Y.1} (hh : IsProper B S hS h) :
    IsFiniteType B S hS (O.1.ι ≫ h) ∧ IsQuasiSeparated B S hS (O.1.ι ≫ h) :=
  ⟨isFiniteType_comp' B S hS _ _ X₁.2 Y.2
      ⟨isLocallyOfFiniteType_of_isEtale B S hS X₁.2 (isEtale_ι_of_isOpenSubspace O.2),
        (isQuasiCompact_iff_isQuasiCompactSpace_openSubspace B S hS X₁ hX₁qc hX₁qs O).2 hO⟩
      hh.2.1,
    isQuasiSeparated_comp B S hS O.2.1 X₁.2 O.1.ι _
      (isQuasiSeparated_of_mono B S hS _ inferInstance)
      (isQuasiSeparated_of_isSeparated B S hS hh.1)⟩

/-- Let `X` and `X₁ ⟶ X` be proper over `Y`.  A morphism from the strict transform of `X₁` to that
of `X` over the blowup of `Y` is closed on points. -/
private theorem isClosedMap_pointsMap_strictTransformSpace {X X₁ Y Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {c : X₁ ⟶ X} (hf : IsProper B S hS f.hom) (hcf : IsProper B S hS (c ≫ f).hom)
    (b : Y' ⟶ Y) {E : Subfunctor Y'.1}
    {p : strictTransformSpace B S hS (c ≫ f) b E ⟶ strictTransformSpace B S hS f b E}
    (hp : p ≫ strictTransformSpaceToBlowUp B S hS f b E =
      strictTransformSpaceToBlowUp B S hS (c ≫ f) b E) :
    IsClosedMap (pointsMap B S hS _ p.hom) := by
  have hF := isProper_strictTransformSpaceToBlowUp_of_isProper (c ≫ f) b E hcf
  rw [← hp] at hF
  have hpP : IsProper B S hS p.hom :=
    isProper_of_comp_of_isSeparated B S hS (strictTransformSpace B S hS (c ≫ f) b E).2
      (strictTransformSpace B S hS f b E).2 Y'.2 p.hom _ hF
      (isSeparated_strictTransformSpaceToBlowUp f b E hf.1)
  exact isClosedMap_pointsMap_of_pullback_fst_id B S hS p.hom
    (hpP.2.2 _ (strictTransformSpace B S hS f b E).2 (𝟙 _))

/-- Let `c : X₁ ⟶ X` be a blowup in `Z₁`, `b : Y' ⟶ Y` one in `Yc`, and `T` a set of points of `X`
off `Z₁` whose image in `Y` does not meet `Yc`.  Let `O` be an open subspace of `X₁` which contains
the closure of `c⁻¹ T`.  If the strict transform of `X₁` maps to that of `X` by a closed map, then
every point in the closure of the preimage of `T` in the strict transform of `X` comes from the
strict transform of `O`. -/
private theorem exists_pointsMap_eq_of_mem_closure_preimage {X X₁ Y Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {c : X₁ ⟶ X} {Z₁ : ClosedSubspaces B S hS X.1} (hc : IsBlowupAlong B S hS Z₁ c)
    {Yc : ClosedSubspaces B S hS Y.1} {b : Y' ⟶ Y} (hb : IsBlowupAlong B S hS Yc b)
    {T : Set (points B S hS X.1)} (hTZ : ∀ x ∈ T, x ∉ subspacePointSet B S hS X.1 Z₁.1)
    (hTY : ∀ x ∈ T, pointsMap B S hS _ f.hom x ∉ subspacePointSet B S hS Y.1 Yc.1)
    (O : OpenSubspaces B S hS X₁.1)
    (hTO : closure (pointsMap B S hS _ c.hom ⁻¹' T) ⊆ subspacePointSet B S hS X₁.1 O.1)
    {p : strictTransformSpace B S hS (c ≫ f) b (preimageClosedSubspace b Yc).1 ⟶
      strictTransformSpace B S hS f b (preimageClosedSubspace b Yc).1}
    (hp : p ≫ strictTransformSpaceι B S hS f b (preimageClosedSubspace b Yc).1 =
      strictTransformSpaceι B S hS (c ≫ f) b (preimageClosedSubspace b Yc).1 ≫
        strictTransformPullbackMap B S hS c f b) (hpcl : IsClosedMap (pointsMap B S hS _ p.hom))
    {i : (⟨O.1.toFunctor, O.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X₁} (hi : i.hom = O.1.ι)
    {p' : strictTransformSpace B S hS (i ≫ c ≫ f) b (preimageClosedSubspace b Yc).1 ⟶
      strictTransformSpace B S hS (c ≫ f) b (preimageClosedSubspace b Yc).1}
    (hp' : p' ≫ strictTransformSpaceι B S hS (c ≫ f) b (preimageClosedSubspace b Yc).1 =
      strictTransformSpaceι B S hS (i ≫ c ≫ f) b (preimageClosedSubspace b Yc).1 ≫
        strictTransformPullbackMap B S hS i (c ≫ f) b)
    {a : points B S hS (strictTransformSpace B S hS f b (preimageClosedSubspace b Yc).1).1}
    (ha : a ∈ closure (pointsMap B S hS _ (strictTransformSpaceι B S hS f b
      (preimageClosedSubspace b Yc).1 ≫ strictTransformPullbackToSource B S hS f b).hom ⁻¹' T)) :
    ∃ a₀, pointsMap B S hS _ (p' ≫ p).hom a₀ = a := by
  set T₁ := pointsMap B S hS _ (strictTransformSpaceι B S hS (c ≫ f) b
    (preimageClosedSubspace b Yc).1 ≫ strictTransformPullbackToSource B S hS (c ≫ f) b).hom ⁻¹'
      (pointsMap B S hS _ c.hom ⁻¹' T) with hT₁
  obtain ⟨a₁, ha₁, rfl⟩ : a ∈ pointsMap B S hS _ p.hom '' closure T₁ := by
    refine closure_minimal (fun a ha ↦ ?_) (hpcl _ isClosed_closure) ha
    obtain ⟨x₁, hx₁⟩ := exists_pointsMap_eq_of_isBlowupAlong hc (hTZ _ ha)
    obtain ⟨a₁, ha₁, hπ⟩ := exists_strictTransformSpace_point_of_notMem Yc hb f c p hp a x₁ hx₁
      (by rw [hx₁]; exact hTY _ ha)
    refine ⟨a₁, subset_closure ?_, ha₁⟩
    rwa [hT₁, Set.mem_preimage, Set.mem_preimage, hπ, hx₁]
  obtain ⟨x₀, hx₀⟩ := hTO ((continuous_pointsMap B S hS _).closure_preimage_subset _ ha₁)
  obtain ⟨a₀, ha₀, -⟩ := exists_strictTransformSpace_point_of_isEtale Yc hb (c ≫ f) i
    (by rw [hi]; exact isEtale_ι_of_isOpenSubspace O.2) p' hp' a₁ x₀ (by rw [hi]; exact hx₀)
  exact ⟨a₀, by rw [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp_apply, ha₀]⟩

/-- Let `f : X ⟶ Y` be a proper morphism of quasi-compact and quasi-separated algebraic spaces, `V ⊆
Y` a quasi-compact open subspace, and `A` a closed subspace of `f⁻¹(V)` at whose points `f` is
étale.  Then there are a `V`-admissible blowup `b : Y' ⟶ Y` and a morphism `p₀ : E ⟶ X'` to the
strict transform `X'` of `X` such that `E` is flat over `Y'` and the image of `p₀` contains the
closure of the preimage of `A`. -/
theorem exists_isAdmissibleBlowup_isFlat_cover {X Y : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
    (f : X ⟶ Y) (hf : IsProper B S hS f.hom)
    (V : OpenSubspaces B S hS Y.1) (hVqc : IsQuasiCompactSpace B S hS V.1.toFunctor)
    (A : ClosedSubspaces B S hS (V.1.preimage f.hom).toFunctor)
    (het : ∀ a : points B S hS A.1.toFunctor,
      IsEtaleAt B S hS f.hom (pointsMap B S hS _ (A.1.ι ≫ (V.1.preimage f.hom).ι) a)) :
    ∃ (Y' : AlgebraicSpaces B S hS) (b : Y' ⟶ Y) (Yc : ClosedSubspaces B S hS Y.1),
      IsAdmissibleBlowup B S hS V b ∧
        Disjoint (subspacePointSet B S hS Y.1 V.1) (subspacePointSet B S hS Y.1 Yc.1) ∧
          IsBlowupAlong B S hS Yc b ∧
            ∃ (E : AlgebraicSpaces B S hS)
              (p₀ : E ⟶ strictTransformSpace B S hS f b (Yc.1.preimage b.hom)),
              IsFlat B S hS (p₀.hom ≫
                (strictTransformSpaceToBlowUp B S hS f b (Yc.1.preimage b.hom)).hom) ∧
              ∀ a ∈ closure (pointsMap B S hS _
                  (strictTransformSpaceι B S hS f b (Yc.1.preimage b.hom) ≫
                    strictTransformPullbackToSource B S hS f b).hom ⁻¹'
                  Set.range (pointsMap B S hS _ (A.1.ι ≫ (V.1.preimage f.hom).ι))),
                ∃ a₀ : points B S hS E.1, pointsMap B S hS _ p₀.hom a₀ = a := by
  let U : OpenSubspaces B S hS X.1 :=
    ⟨V.1.preimage f.hom, isOpenSubspace_preimage B S hS f.hom V.1 Y.2 X.2 V.2⟩
  obtain ⟨X₁, c, Z₁, O, hZ₁fp, hZ₁U, hc, hO, hAO, hOet⟩ :=
    exists_isBlowupAlong_isQuasiCompactSpace_openSubspace hXqc hXqs f.hom U
      (isQuasiCompactSpace_preimage_of_isQuasiCompact B S hS Y.2 X.2 f.hom hf.2.1.2 V.2 hVqc) A het
  obtain ⟨hX₁qc, hX₁qs⟩ :=
    isQuasiCompactSpace_and_isAbsolutelyQuasiSeparated_of_isBlowupAlong hXqc hXqs hZ₁fp hc
  have hcf : IsProper B S hS (c ≫ f).hom := isProper_comp B S hS X₁.2 X.2 Y.2 _ _
    (isProper_of_isBlowupAlong_of_isFinitePresentation B S hS Z₁ c hZ₁fp hc) hf
  let i : (⟨O.1.toFunctor, O.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X₁ := ObjectProperty.homMk O.1.ι
  obtain ⟨hgft, hgqs⟩ := isFiniteType_and_isQuasiSeparated_ι_comp hX₁qc hX₁qs O hO hcf
  have hget := isEtale_pullback_snd_of_isEtaleAt f hc V hZ₁U O hOet
  obtain ⟨Y', b, Yc, hYcfp, hYcV, hb, hflat, -⟩ :=
    exists_isBlowupAlong_isFlat_isFinitePresentation_strictTransformSpaceToBlowUp
      (i ≫ c ≫ f) V hYqc hYqs hVqc hgft hgqs (isFlat_of_isEtale B S hS hget)
      (isLocallyOfFinitePresentation_of_isEtale B S hS hget)
  obtain ⟨p, hpι, -, hpB⟩ := exists_strictTransformSpace_map Yc hb f c
  obtain ⟨p', hp'ι, -, hp'B⟩ := exists_strictTransformSpace_map Yc hb (c ≫ f) i
  refine ⟨Y', b, Yc, ⟨Yc, hYcfp, hYcV, hb⟩, hYcV, hb, _, p' ≫ p, ?_, fun a ha ↦
    exists_pointsMap_eq_of_mem_closure_preimage hc hb ?_ ?_ O hAO hpι
      (isClosedMap_pointsMap_strictTransformSpace hf hcf b hpB) rfl hp'ι ha⟩
  · exact (congrArg (fun k ↦ IsFlat B S hS k.hom) ((Category.assoc _ _ _).trans
      ((congrArg (p' ≫ ·) hpB).trans hp'B))).mpr hflat
  · rintro _ ⟨x, rfl⟩
    rw [pointsMap_comp_apply]
    exact Set.disjoint_left.1 hZ₁U (Set.mem_range_self _)
  · rintro _ ⟨x, rfl⟩
    rw [← pointsMap_comp_apply, Category.assoc, ← Subfunctor.fromPreimage_ι, ← Category.assoc,
      pointsMap_comp_apply]
    exact Set.disjoint_left.1 hYcV (Set.mem_range_self _)

end AlgebraicGeometry.Space
