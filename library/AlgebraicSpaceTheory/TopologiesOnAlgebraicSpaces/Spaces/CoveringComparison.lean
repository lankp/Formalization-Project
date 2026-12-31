/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoveringComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject

/-!
# Fppf coverings of algebraic spaces

An fppf covering of an algebraic space is refined by an fppf covering by schemes, and it is an fpqc
covering.  So a property of morphisms that is local on the base for the fpqc topology is so for the
fppf topology.

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isStableUnderBaseChange`
* `AlgebraicGeometry.Space.isFppfCovering_fibreProduct`,
  `AlgebraicGeometry.Space.isFppfCovering_comp`: base change and composition of fppf coverings.
* `AlgebraicGeometry.Space.exists_fppfCovering_scheme_refinement`: the refinement by schemes.
* `AlgebraicGeometry.Space.isFpqcCovering_of_isFppfCovering`,
  `AlgebraicGeometry.Space.fppfPrecoverage_le_fpqcPrecoverage`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03XR, 03Y9, 0429, 042T, 0DFQ
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u v w

/-! ### Base change and composition -/

/-- **Stacks 03XR.** Morphisms of algebraic spaces locally of finite presentation are stable under
base change. -/
@[stacks 03XR "locally of finite presentation"]
theorem isLocallyOfFinitePresentation_isStableUnderBaseChange
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    MorphismProperty.IsStableUnderBaseChange
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        IsLocallyOfFinitePresentation B S hS f.hom) :=
  holdsOnEveryEtaleChart_isStableUnderBaseChange B S hS
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget

attribute [instance] isLocallyOfFinitePresentation_isStableUnderBaseChange
  isFlat_isStableUnderBaseChange

/-- **Stacks 03Y9.** The base change of an fppf covering of an algebraic space along a morphism of
algebraic spaces is an fppf covering. -/
@[stacks 03Y9 "base_change_cover"]
theorem isFppfCovering_fibreProduct
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {X X' : AlgebraicSpaces B S hS}
    (Xi : I → AlgebraicSpaces B S hS)
    (f : ∀ i, Xi i ⟶ X) (g : X' ⟶ X)
    (hf : IsFppfCovering B S hS (fun i ↦ (Xi i).1) (fun i ↦ (f i).hom)) :
    IsFppfCovering B S hS
      (fun i ↦ (AlgebraicSpaces.fiberProduct B S hS g (f i)).1)
      (fun i ↦ pullback.fst g.hom (f i).hom) := by
  refine ⟨X'.property,
    (fun i ↦ (AlgebraicSpaces.fiberProduct B S hS g (f i)).property), ?_, ?_, ?_⟩
  · intro i
    exact (isFlat_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_fiberProduct B S hS g (f i)).flip (hf.flat i)
  · intro i
    exact (isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback
      (AlgebraicSpaces.isPullback_fiberProduct B S hS g (f i)).flip
      (hf.locallyOfFinitePresentation i)
  · refine Set.eq_univ_of_forall fun x' ↦ ?_
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1
      (Set.eq_univ_iff_forall.1 hf.jointly_surjective (pointsMap B S hS X'.1 g.hom x'))
    obtain ⟨w, hw, _⟩ := exists_point_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_fiberProduct B S hS g (f i)) x' y hy.symm
    exact Set.mem_iUnion.2 ⟨i, w, hw⟩

/-- **Stacks 03Y9.** Fppf coverings of the members of an fppf covering compose to an fppf
covering. -/
@[stacks 03Y9 "composition_cover"]
theorem isFppfCovering_comp
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (I : Type v) (J : I → Type w)
    (Xᵢ : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (Xᵢⱼ : ∀ i, J i → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (f : ∀ i, Xᵢ i ⟶ X) (g : ∀ i j, Xᵢⱼ i j ⟶ Xᵢ i)
    (hf : IsFppfCovering B S hS Xᵢ f)
    (hg : ∀ i, IsFppfCovering B S hS (Xᵢⱼ i) (g i)) :
    IsFppfCovering B S hS (fun p : Σ i, J i ↦ Xᵢⱼ p.1 p.2)
      (fun p ↦ g p.1 p.2 ≫ f p.1) := by
  refine ⟨hf.target_isAlgebraicSpace,
    fun p ↦ (hg p.1).source_isAlgebraicSpace p.2, fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · exact isFlat_comp B S hS ((hg p.1).source_isAlgebraicSpace p.2)
      (hf.source_isAlgebraicSpace p.1) hf.target_isAlgebraicSpace (g p.1 p.2) (f p.1)
      ((hg p.1).flat p.2) (hf.flat p.1)
  · exact isLocallyOfFinitePresentation_comp B S hS
      ((hg p.1).source_isAlgebraicSpace p.2) (hf.source_isAlgebraicSpace p.1)
      hf.target_isAlgebraicSpace (g p.1 p.2) (f p.1)
      ((hg p.1).locallyOfFinitePresentation p.2) (hf.locallyOfFinitePresentation p.1)
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hf.jointly_surjective x)
    obtain ⟨j, z, hz⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp (hg i).jointly_surjective y)
    refine Set.mem_iUnion.mpr ⟨⟨i, j⟩, z, ?_⟩
    rw [pointsMap_comp B S hS (Xᵢⱼ i j) (g i j) (f i), Function.comp_apply, hz, hy]

/-- **Stacks 042T.** An fppf covering of an algebraic space has a refinement by schemes that is an
fppf covering. -/
@[stacks 042T]
theorem exists_fppfCovering_scheme_refinement
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F)
    (hf : IsFppfCovering B S hS X f) :
    ∃ (T : I → BigFppfOver B S hS) (h : ∀ i, yoneda.obj (T i) ⟶ X i),
      IsFppfCovering B S hS (fun i ↦ yoneda.obj (T i)) (fun i ↦ h i ≫ f i) := by
  choose T h hsurj hetale using fun i ↦ (hf.source_isAlgebraicSpace i).exists_atlas
  exact ⟨T, h, IsFppfCovering.reindex B S hS
    (isFppfCovering_comp B S hS I (fun _ ↦ PUnit.{v + 1}) X (fun i _ ↦ yoneda.obj (T i)) f
      (fun i _ ↦ h i) hf fun i ↦ isFppfCovering_atlas B S hS (hf.source_isAlgebraicSpace i)
        (hsurj i) (hetale i))
    (σ := fun i ↦ ⟨i, PUnit.unit⟩) fun p ↦ ⟨p.1, rfl⟩⟩

section

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The point of the presheaf of a scheme with values in the residue field at a point `x`. -/
noncomputable def residueFieldValuedPoint (U : BigFppfOver B S hS)
    (x : (BigFppfOver.toScheme B S hS).obj U) : FieldValuedPoint B S hS (yoneda.obj U) :=
  have hSpec : B.Contains (Spec (.of (((BigFppfOver.toScheme B S hS).obj U).residueField x))) :=
    B.residueField_spec_contains
      (show B.Contains ((BigFppfOver.toScheme B S hS).obj U) from U.left.property) x
  let π : B.inclusion.obj (B.obj hSpec) ⟶
      B.inclusion.obj ((BigFppfOver.forget B S hS).obj U) :=
    ((BigFppfOver.toScheme B S hS).obj U).fromSpecResidueField x
  { carrier := ((BigFppfOver.toScheme B S hS).obj U).residueField x
    contained := hSpec
    toBase := π ≫ B.inclusion.map U.hom
    value := Over.homMk (B.inclusion.preimage π) (by
      ext
      change (B.inclusion.map (B.inclusion.preimage π)) ≫ B.inclusion.map U.hom =
        π ≫ B.inclusion.map U.hom
      rw [B.inclusion.map_preimage]) }

/-- An fppf covering of algebraic spaces whose members and target are schemes is an fppf covering of
schemes. -/
theorem yoneda_fppfCovering_mem_fppfPrecoverage
    {I : Type v} (U : I → BigFppfOver B S hS) (T : BigFppfOver B S hS) (f : ∀ i, U i ⟶ T)
    (hf : IsFppfCovering B S hS (fun i ↦ yoneda.obj (U i)) (fun i ↦ yoneda.map (f i))) :
    (({ I₀ := I, X := fun i ↦ U i, f := f } : PreZeroHypercover T).map
        (BigFppfOver.toScheme B S hS)).presieve₀ ∈
      Scheme.fppfPrecoverage ((BigFppfOver.toScheme B S hS).obj T) := by
  rw [Scheme.fppfPrecoverage, Scheme.presieve₀_mem_precoverage_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨p, hp⟩ := surjective_pointsToScheme B S hS T x
    obtain ⟨i, y, rfl⟩ := (isJointlySurjective_iff B S hS _ _).1 hf.jointly_surjective p
    exact ⟨i, pointsToScheme B S hS (U i) y,
      (pointsToScheme_pointsMap_yoneda B S hS (f i) y).symm.trans hp⟩
  · exact hf.flat i (U i) T (𝟙 _) (𝟙 _) (f i) (presheaf_etale_id B S hS (U i))
      (presheaf_etale_id B S hS T) (by simp)
  · exact hf.locallyOfFinitePresentation i (U i) T (𝟙 _) (𝟙 _) (f i)
      (presheaf_etale_id B S hS (U i)) (presheaf_etale_id B S hS T) (by simp)

variable {B S hS}

/-- The base change of an fppf covering along a morphism `g` from a scheme `U` is refined by an fppf
covering of `U` by schemes. -/
theorem IsFppfCovering.exists_pullback_refinement {I : Type v}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : ∀ i, X i ⟶ F} (hf : IsFppfCovering B S hS X f) {U : BigFppfOver B S hS}
    (g : yoneda.obj U ⟶ F) :
    ∃ (T : I → BigFppfOver B S hS) (q : ∀ i, T i ⟶ U) (b : ∀ i, yoneda.obj (T i) ⟶ X i),
      (∀ i, b i ≫ f i = yoneda.map (q i) ≫ g) ∧
      Presieve.ofArrows (fun i ↦ (BigFppfOver.toScheme B S hS).obj (T i))
          (fun i ↦ (BigFppfOver.toScheme B S hS).map (q i)) ∈
        Scheme.fppfPrecoverage ((BigFppfOver.toScheme B S hS).obj U) := by
  let F' : AlgebraicSpaces B S hS := ⟨F, hf.target_isAlgebraicSpace⟩
  let X' (i : I) : AlgebraicSpaces B S hS := ⟨X i, hf.source_isAlgebraicSpace i⟩
  let U' : AlgebraicSpaces B S hS := ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩
  have hP : IsFppfCovering B S hS (fun i ↦ pullback g (f i)) (fun i ↦ pullback.fst g (f i)) :=
    isFppfCovering_fibreProduct B S hS (X := F') (X' := U') X' (fun i ↦ ObjectProperty.homMk (f i))
      (ObjectProperty.homMk g) hf
  obtain ⟨T, a, hT⟩ := exists_fppfCovering_scheme_refinement B S hS _ _ hP
  let q (i : I) : T i ⟶ U := yoneda.preimage (a i ≫ pullback.fst g (f i))
  have hq (i : I) : yoneda.map (q i) = a i ≫ pullback.fst g (f i) := yoneda.map_preimage _
  refine ⟨T, q, fun i ↦ a i ≫ pullback.snd g (f i), fun i ↦ ?_,
    yoneda_fppfCovering_mem_fppfPrecoverage B S hS T U q (by simpa only [hq] using hT)⟩
  rw [hq, Category.assoc, Category.assoc, pullback.condition]

/-- An fppf covering of an affine scheme `T` by schemes of the site is refined by a finite fpqc
covering by affine schemes of the site. -/
private theorem exists_finite_affine_fpqcCovering {T : BigAffineFppf B S hS} {I : Type v}
    (U : I → BigFppfOver B S hS) (q : ∀ i, U i ⟶ (BigAffineFppf.inclusion B S hS).obj T)
    (hq : Presieve.ofArrows (fun i ↦ (BigFppfOver.toScheme B S hS).obj (U i))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map (q i)) ∈
      Scheme.fppfPrecoverage ((BigAffineFppf.toScheme B S hS).obj T)) :
    ∃ W : PreZeroHypercover.{u + 1} T, Finite W.I₀ ∧
      Presieve.map (BigAffineFppf.toScheme B S hS) W.presieve₀ ∈
        Scheme.fpqcPrecoverage ((BigAffineFppf.toScheme B S hS).obj T) ∧
      ∀ k, ∃ (i : I) (m : (BigAffineFppf.inclusion B S hS).obj (W.X k) ⟶ U i),
        m ≫ q i = (BigAffineFppf.inclusion B S hS).map (W.f k) := by
  let G := BigFppfOver.toScheme B S hS
  let R : PreZeroHypercover ((BigAffineFppf.toScheme B S hS).obj T) :=
    ⟨I, fun i ↦ G.obj (U i), fun i ↦ G.map (q i)⟩
  have : QuasiCompactCover R :=
    Scheme.presieve₀_mem_qcPrecoverage_iff.1 (Scheme.fppfPrecoverage_le_fpqcPrecoverage _ hq).1
  have hq' := ((Scheme.ofArrows_mem_precoverage_iff _).1 hq).2
  obtain ⟨n, i, V, hV, hVT⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact R
    (isAffineOpen_top ((BigAffineFppf.toScheme B S hS).obj T)).isCompact
  let W (k : Fin n) : BigAffineFppf B S hS := ⟨openSiteObject B S hS (U (i k)) (V k), hV k⟩
  let w (k : Fin n) : W k ⟶ T :=
    ObjectProperty.homMk (openSiteObjectHom B S hS (U (i k)) (V k) ≫ q (i k))
  refine ⟨⟨ULift.{u + 1} (Fin n), fun k ↦ W k.down, fun k ↦ w k.down⟩, inferInstance, ?_,
    fun k ↦ ⟨i k.down, openSiteObjectHom B S hS (U (i k.down)) (V k.down), rfl⟩⟩
  refine Scheme.fppfPrecoverage_le_fpqcPrecoverage _ ?_
  rw [Presieve.map_ofArrows, Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun z ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨k, y, hy, hz⟩ := Set.mem_iUnion.1 (hVT.ge (Set.mem_univ z))
    exact ⟨⟨k⟩, ⟨y, hy⟩, hz⟩
  · have := (hq' (i k.down)).1
    have := (hq' (i k.down)).2
    exact ⟨inferInstanceAs (Flat ((V k.down).ι ≫ G.map (q (i k.down)))),
      inferInstanceAs (LocallyOfFinitePresentation ((V k.down).ι ≫ G.map (q (i k.down))))⟩

end

/-! ### An fppf covering is an fpqc covering -/

/-- **Stacks 0DFQ.** An fppf covering of an algebraic space is an fpqc covering. -/
@[stacks 0DFQ "fppf coverings"]
theorem isFpqcCovering_of_isFppfCovering
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (f : ∀ i, X i ⟶ F)
    (hf : IsFppfCovering B S hS X f) :
    IsFpqcCovering B S hS f := by
  refine ⟨hf.flat, fun T h ↦ ?_⟩
  obtain ⟨U, q, b, hb, hq⟩ := hf.exists_pullback_refinement h
  obtain ⟨W, hW, hW', hWq⟩ := exists_finite_affine_fpqcCovering U q hq
  refine ⟨W, hW, hW', fun k ↦ ?_⟩
  obtain ⟨i, m, hm⟩ := hWq k
  exact ⟨i, yoneda.map m ≫ b i, by rw [Category.assoc, hb, ← hm, yoneda.map_comp, Category.assoc]⟩

/-! ### The comparison of the precoverages -/

/-- The fppf coverings of algebraic spaces are fpqc coverings, as precoverages. -/
theorem fppfPrecoverage_le_fpqcPrecoverage
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Topology.fppf.precoverage.{u, v} B S hS ≤ Topology.fpqc.precoverage.{u, v} B S hS := by
  intro Y R hR
  obtain ⟨I, Yi, g, rfl, hg⟩ := hR
  exact ⟨I, Yi, g, rfl, hg.1, hg.2.1,
    isFpqcCovering_of_isFppfCovering B S hS
      (fun i ↦ (Yi i).obj) (fun i ↦ (g i).hom) hg.2.2⟩

/-- **Stacks 0429.** Smoothness of morphisms of algebraic spaces is local on the base for the fppf
topology. -/
@[stacks 0429 "the fppf precoverage"]
instance smooth_isLocalAtTarget_fppf (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) :
    (smoothMorphismProperty B S hS).IsLocalAtTarget
      (Topology.fppf.precoverage.{u, v} B S hS) :=
  .of_le (fppfPrecoverage_le_fpqcPrecoverage B S hS)

end AlgebraicGeometry.Space

end
