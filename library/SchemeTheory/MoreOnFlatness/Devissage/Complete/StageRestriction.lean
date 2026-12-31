/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/StageRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Devissage.Complete.BaseChange
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.StandardShrinking
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.Shrinking
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre

/-!
# Restricting a stage of a complete dévissage to standard opens

A standard shrinking of the one-step dévissage of a stage with a cartesian square of finite
morphisms defines a restriction of the stage. Shrinkings with this property exist with a given open
of the smooth scheme or inside a given neighbourhood of the point, after shrinking the base.

## Main definitions

* `AlgebraicGeometry.OneStepDevissage.ShrinkingOpens`: four principal opens for such a shrinking
* `AlgebraicGeometry.cokernelIsoOfStageIsStandardRestriction`: the cokernel of the restriction of a
  stage

## Main results

* `AlgebraicGeometry.exists_stageIsStandardRestriction_of_standardShrinking`,
  `AlgebraicGeometry.exists_stageIsStandardRestriction_of_shrinkingOpens`: the restriction of a
  stage
* `AlgebraicGeometry.exists_shrinkingOpens_smooth`: a given open of the smooth scheme
* `AlgebraicGeometry.exists_shrinkingOpens_source`: a given neighbourhood of the point

## References

* [Stacks Project, Tag 05HA](https://stacks.math.columbia.edu/tag/05HA)
* [Stacks Project, Tag 05HL](https://stacks.math.columbia.edu/tag/05HL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A morphism that is heterogeneously equal to the restriction of `f` to open subschemes commutes
with the inclusions. -/
private lemma eqToHom_comp_ι_comp_of_heq {X Y A B : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (eA : A = V.toScheme) (eB : B = U.toScheme) {p : A ⟶ B}
    (h : HEq p (f.resLE U V e)) : (eqToHom eA ≫ V.ι) ≫ f = p ≫ eqToHom eB ≫ U.ι := by
  rw [(CategoryTheory.conj_eqToHom_iff_heq p _ eA eB).2 h]
  simp

/-- The identification of two equal schemes maps a point to every heterogeneously equal point. -/
private lemma eqToHom_apply_of_heq {X Y : Scheme.{u}} (e : X = Y) {x : X} {y : Y}
    (h : HEq x y) : (eqToHom e) x = y := by
  subst e
  cases h
  rfl

/-- An open immersion heterogeneously equal to the inclusion of `U` has the image `U`. -/
lemma opensRange_eq_of_heq_ι {X Y : Scheme.{u}} (U : Y.Opens) (j : X ⟶ Y)
    [IsOpenImmersion j] (hX : X = U.toScheme) (hj : HEq j U.ι) : j.opensRange = U := by
  subst hX
  obtain rfl := eq_of_heq hj
  exact Scheme.Opens.opensRange_ι U

/-- A module heterogeneously equal to a restriction along an open immersion is an inverse image. -/
private def pullbackIsoOfHEqRestrict {Z Z' T : Scheme.{u}} (j : T ⟶ Z) [IsOpenImmersion j]
    (G : Z.Modules) (G' : Z'.Modules) (e : Z' = T) (hG : HEq G' (G.restrict j)) :
    G' ≅ (Scheme.Modules.pullback (eqToHom e ≫ j)).obj G := by
  subst e
  cases hG
  exact (Scheme.Modules.restrictFunctorIsoPullback j).app G ≪≫
    (Scheme.Modules.pullbackCongr (Category.id_comp j).symm).app G

/-- In a commutative square whose horizontal morphisms are open immersions and whose right morphism
is geometrically irreducible, the generic point of a fibre maps to the generic point of a fibre. -/
lemma map_fiberι_genericPoint_of_isOpenImmersion {Y S Y' S' : Scheme.{u}} (g : Y ⟶ S)
    (g' : Y' ⟶ S') (jY : Y' ⟶ Y) (jS : S' ⟶ S) [hjY : IsOpenImmersion jY]
    [IsOpenImmersion jS] [GeometricallyIrreducible g] (comm : jY ≫ g = g' ≫ jS) {s : S}
    {s' : S'} (hs : jS s' = s)
    {η : g.fiber s} {η' : g'.fiber s'} (hη : IsGenericPoint η Set.univ)
    (hη' : IsGenericPoint η' Set.univ) : jY (g'.fiberι s' η') = g.fiberι s η := by
  have hset : g' ⁻¹' {s'} = jY ⁻¹' (g ⁻¹' {s}) := by
    ext y
    change g' y = s' ↔ g (jY y) = s
    rw [← hs, ← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply]
    exact jS.isOpenEmbedding.injective.eq_iff.symm
  let e : g'.fiber s' ≃ₜ (jY ⁻¹' (g ⁻¹' {s})) :=
    (g'.fiberHomeo s').trans (Homeomorph.setCongr hset)
  let j := (g.fiberHomeo s).symm ∘ (g ⁻¹' {s}).restrictPreimage jY ∘ e
  have hj : Topology.IsOpenEmbedding j :=
    (g.fiberHomeo s).symm.isOpenEmbedding.comp
      ((jY.isOpenEmbedding.restrictPreimage (g ⁻¹' {s})).comp e.isOpenEmbedding)
  have hcongr := congrArg (g.fiberι s)
    (IsGenericPoint.map_eq_of_isOpenEmbedding hj hη' hη)
  simpa [j, e, Homeomorph.setCongr, Set.restrictPreimage, Scheme.Hom.fiberHomeo_apply]
    using hcongr

section Cokernel

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {F : X.Modules} {F' : X'.Modules}
  {s : S} {s' : S'} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
  [LocallyOfFiniteType f'] [F'.IsQuasicoherent] [F'.IsFiniteType] {jS : S' ⟶ S} {jX : X' ⟶ X}
  {D : DevissageStage f F s} {D' : DevissageStage f' F' s'}

/-- Let a stage be the restriction of another one with a cartesian square of finite morphisms. Then
its cokernel is the restriction of the cokernel of the other one. -/
def cokernelIsoOfStageIsStandardRestriction (h : StageIsStandardRestriction jS jX D D')
    (hcart : IsPullback h.jZ D'.oneStep.π D.oneStep.π h.jY) :
    (Scheme.Modules.pullback h.jY).obj D.coker ≅ D'.coker :=
  cokernelIsoOfAlphaComparison hcart h.G_eq h.rank_eq h.alpha_restrict

/-- If a stage has zero cokernel, then so has a restriction of it with a cartesian square of finite
morphisms. -/
lemma isZero_coker_of_stageIsStandardRestriction (h : StageIsStandardRestriction jS jX D D')
    (hcart : IsPullback h.jZ D'.oneStep.π D.oneStep.π h.jY) (hz : IsZero D.coker) :
    IsZero D'.coker :=
  ((Scheme.Modules.pullback h.jY).map_isZero hz).of_iso
    (cokernelIsoOfStageIsStandardRestriction h hcart).symm

end Cokernel

/-- The schemes of a standard shrinking are open subschemes of those of the dévissage, compatibly
with the morphisms, the modules and the distinguished points. -/
private lemma exists_openImmersion_of_standardShrinking {X S : Scheme.{u}} {f : X ⟶ S}
    {F : X.Modules} {x : X} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    {A : OneStepDevissageAt f F x} (E : OneStepDevissageAt.StandardShrinking f F x A)
    (hπ : E.Z' = A.toOneStepDevissage.π ⁻¹ᵁ E.Y') :
    letI := E.locally_finite_type
    letI := E.quasi_coherent
    letI := E.finite_type
    let B := E.restricted_devissage
    ∃ (jZ : B.toOneStepDevissage.Z ⟶ A.toOneStepDevissage.Z)
      (jY : B.toOneStepDevissage.Y ⟶ A.toOneStepDevissage.Y) (_ : IsOpenImmersion jZ)
      (_ : IsOpenImmersion jY),
      (jZ.opensRange = E.Z' ∧ jY.opensRange = E.Y' ∧ HEq jY E.Y'.ι) ∧
      (jZ ≫ A.toOneStepDevissage.i = B.toOneStepDevissage.i ≫ E.X'.ι ∧
        jY ≫ A.toOneStepDevissage.g = B.toOneStepDevissage.g ≫ E.S'.ι ∧
        IsPullback jZ B.toOneStepDevissage.π A.toOneStepDevissage.π jY) ∧
      Nonempty (B.toOneStepDevissage.G ≅
        (Scheme.Modules.pullback jZ).obj A.toOneStepDevissage.G) ∧
      jZ B.z = A.z ∧ jY B.y = A.y := by
  have := E.locally_finite_type
  have := E.quasi_coherent
  have := E.finite_type
  intro B
  have eZ : B.toOneStepDevissage.Z = E.Z'.toScheme := eq_of_heq E.restricted_closed
  have eY : B.toOneStepDevissage.Y = E.Y'.toScheme := eq_of_heq E.restricted_smooth
  have hZ : (eqToHom eZ ≫ E.Z'.ι).opensRange = E.Z' :=
    (Scheme.Hom.opensRange_comp_of_isIso _ E.Z'.ι).trans E.Z'.opensRange_ι
  have hY : (eqToHom eY ≫ E.Y'.ι).opensRange = E.Y' :=
    (Scheme.Hom.opensRange_comp_of_isIso _ E.Y'.ι).trans E.Y'.opensRange_ι
  refine ⟨eqToHom eZ ≫ E.Z'.ι, eqToHom eY ≫ E.Y'.ι, inferInstance, inferInstance,
    ⟨hZ, hY, eqToHom_comp_heq E.Y'.ι eY⟩, ⟨?_, ?_, ?_⟩,
    ⟨pullbackIsoOfHEqRestrict E.Z'.ι _ _ eZ E.restricted_closed_module⟩,
    congrArg E.Z'.ι (eqToHom_apply_of_heq eZ E.restricted_z),
    congrArg E.Y'.ι (eqToHom_apply_of_heq eY E.restricted_y)⟩
  · simpa using eqToHom_comp_ι_comp_of_heq _ E.closed_over_source eZ rfl E.restricted_closed_map
  · simpa using eqToHom_comp_ι_comp_of_heq _ E.smooth_over_base eY rfl E.restricted_smooth_map
  · exact (IsOpenImmersion.isPullback _ _ _ _
      (eqToHom_comp_ι_comp_of_heq _ E.closed_over_smooth eZ eY E.restricted_finite_map)
      (by rw [hY, hZ, hπ])).flip

/-- Let a standard shrinking of the one-step dévissage of a stage with distinguished points be given
whose square of finite morphisms is cartesian. Then there is a stage with distinguished points for
every module isomorphic to the restriction of `F` that is a restriction of the given one to the
opens of the shrinking. -/
lemma exists_stageIsStandardRestriction_of_standardShrinking {X S : Scheme.{u}} {f : X ⟶ S}
    {F : X.Modules} {x : X} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : DevissageStage f F (f x)) (P : PointedDevissageStage f F (f x) x D)
    (E : OneStepDevissageAt.StandardShrinking f F x P.atPoint)
    (hπ : E.Z' = P.atPoint.toOneStepDevissage.π ⁻¹ᵁ E.Y') (M : E.X'.toScheme.Modules)
    [hqM : M.IsQuasicoherent] [htM : M.IsFiniteType] (eM : M ≅ F.restrict E.X'.ι)
    {s' : E.S'.toScheme} (hs' : E.restricted_morphism ⟨x, E.mem_source⟩ = s') :
    letI := E.locally_finite_type
    ∃ D' : DevissageStage E.restricted_morphism M s',
      ∃ P' : PointedDevissageStage E.restricted_morphism M s' ⟨x, E.mem_source⟩ D',
        ∃ R : StageIsStandardRestriction E.S'.ι E.X'.ι D D',
          ∃ _ : PointedStageIsStandardRestriction E.S'.ι E.X'.ι P P' R,
            IsPullback R.jZ D'.oneStep.π D.oneStep.π R.jY ∧ D'.oneStep.Y = E.Y'.toScheme ∧
              HEq R.jY E.Y'.ι ∧
              HEq D'.oneStep.g (P.atPoint.toOneStepDevissage.g.resLE E.S' E.Y'
                E.smooth_over_base) ∧
              HEq P'.y (⟨P.atPoint.y, E.mem_smooth⟩ : E.Y'.toScheme) := by
  subst hs'
  obtain ⟨step, rank, alpha, η, hη, hα⟩ := D
  obtain ⟨A, hA, y, hy⟩ := P
  cases hA
  cases hy
  have := E.locally_finite_type
  have := E.quasi_coherent
  have := E.finite_type
  obtain ⟨jZ, jY, hoZ, hoY, ⟨hZ, hY, hYι⟩, ⟨hi, hg, hcart⟩, ⟨eG⟩, hzpt, hypt⟩ :=
    exists_openImmersion_of_standardShrinking E hπ
  have hGqc : ((Scheme.Modules.pullback jZ).obj A.toOneStepDevissage.G).IsQuasicoherent :=
    DCAG.Modules.isQuasicoherent_pullback jZ _ inferInstance
  have hGft : ((Scheme.Modules.pullback jZ).obj A.toOneStepDevissage.G).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType jZ.toLRSHom.toShHom A.toOneStepDevissage.G
  let A' := (E.restricted_devissage.ofClosedModuleIso _ hGqc hGft eG.symm).ofModuleIso eM
  let D₀ : DevissageStage f F (f x) := ⟨A.toOneStepDevissage, rank, alpha, η, hη, hα⟩
  have hs : E.S'.ι (E.restricted_morphism ⟨x, E.mem_source⟩) = f x := by
    rw [E.restricted_morphism_eq]; exact Scheme.Hom.coe_resLE_apply _ _ _
  have : IsOpenImmersion (X := A'.toOneStepDevissage.Y) (Y := A.toOneStepDevissage.Y) jY := hoY
  let D' := D₀.ofIsPullback A'.toOneStepDevissage (pY := jY) (pZ := jZ) hcart rfl
    (map_fiberι_genericPoint_of_isOpenImmersion A.toOneStepDevissage.g A'.toOneStepDevissage.g
      jY E.S'.ι hg hs hη A'.toOneStepDevissage.isGenericPoint_fiberGenericPoint)
  let R : StageIsStandardRestriction E.S'.ι E.X'.ι D₀ D' :=
    { jZ := jZ, jY := jY, openImmersion_jZ := hoZ, openImmersion_jY := hoY
      closed_section := E.closed_section, smooth_section := E.smooth_section
      closed_standard := hZ.trans E.closed_standard, smooth_standard := hY.trans E.smooth_standard
      closed_comm := hi, finite_comm := hcart.w, smooth_comm := hg, G_eq := rfl, rank_eq := rfl
      alpha_restrict := baseChangedAlpha_comp D₀ A'.toOneStepDevissage hcart rfl }
  exact ⟨D', ⟨A', .rfl, A'.y, .rfl⟩, R, ⟨rfl, hypt, A.z, A'.z, hzpt, .rfl, .rfl⟩, hcart,
    eq_of_heq E.restricted_smooth, hYι, E.restricted_smooth_map, E.restricted_y⟩

/-- Principal opens `S'`, `X'`, `Z'` and `Y'` of the four schemes of a one-step dévissage with
`f x ∈ S'`, `x ∈ X'` and `y ∈ Y'`, such that `X'` and `Y'` lie over `S'`, `Z'` is the inverse image
of `X'` and of `Y'` and `Y' → S'` is surjective. -/
structure OneStepDevissage.ShrinkingOpens {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
    {s : S} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : OneStepDevissage f F s) (x : X) (y : D.Y) (S' : S.Opens) (X' : X.Opens) where
  /-- The principal open of the closed subscheme. -/
  Z' : D.Z.Opens
  /-- The principal open of the smooth scheme. -/
  Y' : D.Y.Opens
  /-- A global function cutting out `S'`. -/
  base_section : Γ(S, ⊤)
  /-- A global function cutting out `X'`. -/
  source_section : Γ(X, ⊤)
  /-- A global function cutting out `Z'`. -/
  closed_section : Γ(D.Z, ⊤)
  /-- A global function cutting out `Y'`. -/
  smooth_section : Γ(D.Y, ⊤)
  base_standard : S' = S.basicOpen base_section
  source_standard : X' = X.basicOpen source_section
  closed_standard : Z' = D.Z.basicOpen closed_section
  smooth_standard : Y' = D.Y.basicOpen smooth_section
  mem_base : f x ∈ S'
  mem_source : x ∈ X'
  mem_smooth : y ∈ Y'
  source_over_base : X' ≤ f ⁻¹ᵁ S'
  closed_eq_source : Z' = D.i ⁻¹ᵁ X'
  closed_eq_smooth : Z' = D.π ⁻¹ᵁ Y'
  smooth_over_base : Y' ≤ D.g ⁻¹ᵁ S'
  smooth_surjOn : ∀ t : S, t ∈ S' → ∃ p : D.Y, p ∈ Y' ∧ D.g p = t

namespace OneStepDevissage.ShrinkingOpens

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S} [LocallyOfFiniteType f]
  [F.IsQuasicoherent] [F.IsFiniteType] {D : OneStepDevissage f F s} {x : X} {y : D.Y}
  {S' : S.Opens} {X' : X.Opens}

/-- The restriction of the smooth morphism to the opens of a shrinking is surjective. -/
lemma surjective_resLE (A : D.ShrinkingOpens x y S' X') :
    Surjective (D.g.resLE S' A.Y' A.smooth_over_base) :=
  ⟨fun t ↦
    have ⟨p, hp, hpt⟩ := A.smooth_surjOn t.val t.property
    ⟨⟨p, hp⟩, (resLE_apply_eq_iff D.g A.smooth_over_base _ t).2 hpt⟩⟩

/-- The intersection of four opens for a shrinking with the inverse images of a smaller principal
open of the base. -/
def restrict (A : D.ShrinkingOpens x y S' X') (S'' : S.Opens) (a : Γ(S, ⊤))
    (hS'' : S'' = S.basicOpen a) (hsub : S'' ≤ S') (hs'' : f x ∈ S'') (hgy : D.g y = f x) :
    D.ShrinkingOpens x y S'' (X' ⊓ f ⁻¹ᵁ S'') where
  Z' := A.Z' ⊓ (D.i ≫ f) ⁻¹ᵁ S''
  Y' := A.Y' ⊓ D.g ⁻¹ᵁ S''
  base_section := a
  source_section := A.source_section * f.appTop a
  closed_section := A.closed_section * (D.i ≫ f).appTop a
  smooth_section := A.smooth_section * D.g.appTop a
  base_standard := hS''
  source_standard := by
    rw [Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen_top, ← A.source_standard, ← hS'']
  closed_standard := by
    rw [Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen_top, ← A.closed_standard, ← hS'']
  smooth_standard := by
    rw [Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen_top, ← A.smooth_standard, ← hS'']
  mem_base := hs''
  mem_source := ⟨A.mem_source, hs''⟩
  mem_smooth := ⟨A.mem_smooth, by change D.g y ∈ S''; rwa [hgy]⟩
  source_over_base := inf_le_right
  closed_eq_source := by
    rw [Scheme.Hom.preimage_inf, A.closed_eq_source, Scheme.Hom.comp_preimage]
  closed_eq_smooth := by
    rw [Scheme.Hom.preimage_inf, A.closed_eq_smooth, D.over_base, Scheme.Hom.comp_preimage]
  smooth_over_base := inf_le_right
  smooth_surjOn t ht := by
    obtain ⟨p, hp, hpt⟩ := A.smooth_surjOn t (hsub ht)
    exact ⟨p, ⟨hp, by change D.g p ∈ S''; rwa [hpt]⟩, hpt⟩

end OneStepDevissage.ShrinkingOpens

/-- The inverse image in the closed subscheme of a principal open of the smooth scheme is the
inverse image of a principal open of the source. -/
private lemma OneStepDevissage.exists_preimage_basicOpen_eq {X S : Scheme.{u}} {f : X ⟶ S}
    {F : X.Modules} {s : S} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : OneStepDevissage f F s) (a : Γ(D.Y, ⊤)) :
    ∃ h : Γ(X, ⊤), D.i ⁻¹ᵁ X.basicOpen h = D.π ⁻¹ᵁ D.Y.basicOpen a := by
  have := D.affine_X
  obtain ⟨h, hh⟩ := D.i.app_surjective ⊤ (isAffineOpen_top X) (D.π.appTop a)
  refine ⟨h, ?_⟩
  rw [Scheme.preimage_basicOpen_top, Scheme.preimage_basicOpen_top]
  exact congrArg D.Z.basicOpen hh

/-- Let `W` be an open of `Y` and let `U` and `U₀` be opens of `X`. If the inverse images of `W` and
`U` in `Z` are equal and lie in that of `U₀`, then `W ⊓ g ⁻¹ᵁ V` and `U ⊓ U₀ ⊓ f ⁻¹ᵁ V` have the
same inverse image in `Z`. -/
private lemma OneStepDevissage.preimage_inf_eq {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
    {s : S} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : OneStepDevissage f F s) {W : D.Y.Opens} {U U₀ : X.Opens} (V : S.Opens)
    (hU : D.i ⁻¹ᵁ U = D.π ⁻¹ᵁ W) (hU₀ : D.π ⁻¹ᵁ W ≤ D.i ⁻¹ᵁ U₀) :
    D.π ⁻¹ᵁ (W ⊓ D.g ⁻¹ᵁ V) = D.i ⁻¹ᵁ (U ⊓ U₀ ⊓ f ⁻¹ᵁ V) := by
  rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf, hU,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, D.over_base, inf_eq_left.mpr hU₀]

/-- Let `W` and `U₀` be principal opens of the smooth scheme and of the source of a one-step
dévissage at `x` that contain the distinguished points, and let the inverse image of `W` in the
closed subscheme lie in that of `U₀`. Then there are four opens for a shrinking over some `S'` with
the open `W ⊓ g ⁻¹ᵁ S'` of the smooth scheme and an open of the source inside `U₀`. -/
lemma exists_shrinkingOpens_smooth_inside {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissageAt f F x)
    (W : D.toOneStepDevissage.Y.Opens) (a : Γ(D.toOneStepDevissage.Y, ⊤))
    (hW : W = D.toOneStepDevissage.Y.basicOpen a) (hy : D.y ∈ W) (U₀ : X.Opens) (b : Γ(X, ⊤))
    (hU₀ : U₀ = X.basicOpen b) (hx : x ∈ U₀)
    (hWU : D.toOneStepDevissage.π ⁻¹ᵁ W ≤ D.toOneStepDevissage.i ⁻¹ᵁ U₀) :
    ∃ (S' : S.Opens) (X' : X.Opens) (A : D.toOneStepDevissage.ShrinkingOpens x D.y S' X'),
      A.Y' = W ⊓ (D.toOneStepDevissage.g ⁻¹ᵁ S') ∧ X' ≤ U₀ := by
  let A := D.toOneStepDevissage
  have := A.affine_S
  subst hW hU₀
  let O : S.Opens := ⟨A.g '' (A.Y.basicOpen a : Set A.Y), A.g.isOpenMap _ (A.Y.basicOpen a).isOpen⟩
  obtain ⟨c, hcO, hc⟩ :=
    (isAffineOpen_top S).exists_basicOpen_le (⟨f x, D.y, hy, D.g_y⟩ : O) trivial
  obtain ⟨h, hpre⟩ := A.exists_preimage_basicOpen_eq a
  have hd : A.Y.basicOpen a ⊓ A.g ⁻¹ᵁ S.basicOpen c = A.Y.basicOpen (a * A.g.appTop c) := by
    rw [Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen_top]
  refine ⟨S.basicOpen c, X.basicOpen h ⊓ X.basicOpen b ⊓ f ⁻¹ᵁ S.basicOpen c,
    { Z' := A.π ⁻¹ᵁ (A.Y.basicOpen a ⊓ A.g ⁻¹ᵁ S.basicOpen c)
      Y' := A.Y.basicOpen a ⊓ A.g ⁻¹ᵁ S.basicOpen c
      base_section := c
      source_section := h * b * f.appTop c
      closed_section := A.π.appTop (a * A.g.appTop c)
      smooth_section := a * A.g.appTop c
      base_standard := rfl
      source_standard := by simp only [Scheme.basicOpen_mul, ← Scheme.preimage_basicOpen_top]
      closed_standard := by rw [hd, Scheme.preimage_basicOpen_top]
      smooth_standard := hd
      mem_base := hc
      mem_source := ⟨⟨by rw [← D.i_z]; exact hpre.ge (by rwa [← D.π_z] at hy), hx⟩, hc⟩
      mem_smooth := ⟨hy, by change A.g D.y ∈ S.basicOpen c; rwa [D.g_y]⟩
      source_over_base := inf_le_right
      closed_eq_source := A.preimage_inf_eq _ hpre hWU
      closed_eq_smooth := rfl
      smooth_over_base := inf_le_right
      smooth_surjOn := fun t ht ↦ (hcO ht).elim fun p hp ↦
        ⟨p, ⟨hp.1, by change A.g p ∈ S.basicOpen c; rwa [hp.2]⟩, hp.2⟩ },
    rfl, inf_le_left.trans inf_le_right⟩

/-- Let `W` be a principal open of the smooth scheme of a one-step dévissage at `x` that contains
the distinguished point. Then there are four opens for a shrinking over some `S'` with the open
`W ⊓ g ⁻¹ᵁ S'` of the smooth scheme. -/
lemma exists_shrinkingOpens_smooth {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissageAt f F x)
    (W : D.toOneStepDevissage.Y.Opens) (a : Γ(D.toOneStepDevissage.Y, ⊤))
    (hW : W = D.toOneStepDevissage.Y.basicOpen a) (hy : D.y ∈ W) :
    ∃ (S' : S.Opens) (X' : X.Opens) (A : D.toOneStepDevissage.ShrinkingOpens x D.y S' X'),
      A.Y' = W ⊓ (D.toOneStepDevissage.g ⁻¹ᵁ S') := by
  obtain ⟨S', X', A, hA, -⟩ :=
    exists_shrinkingOpens_smooth_inside f F x D W a hW hy ⊤ 1 (by simp) trivial (by simp)
  exact ⟨S', X', A, hA⟩

/-- Let `U` be a neighbourhood of `x`. The distinguished point of the smooth scheme of a one-step
dévissage at `x` has a principal open neighbourhood `V` such that, for every principal open
neighbourhood `W ⊆ V` of it, there are four opens for a shrinking over some `S'` with the open
`W ⊓ g ⁻¹ᵁ S'` of the smooth scheme and an open of the source inside `U`. -/
lemma exists_shrinkingOpens_source {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissageAt f F x)
    (U : X.Opens) (hx : x ∈ U) :
    ∃ (V : D.toOneStepDevissage.Y.Opens) (d : Γ(D.toOneStepDevissage.Y, ⊤)),
      V = D.toOneStepDevissage.Y.basicOpen d ∧ D.y ∈ V ∧
        ∀ (W : D.toOneStepDevissage.Y.Opens) (c : Γ(D.toOneStepDevissage.Y, ⊤)),
          W = D.toOneStepDevissage.Y.basicOpen c → D.y ∈ W → W ≤ V →
            ∃ (S' : S.Opens) (X' : X.Opens)
              (A : D.toOneStepDevissage.ShrinkingOpens x D.y S' X'),
              A.Y' = W ⊓ (D.toOneStepDevissage.g ⁻¹ᵁ S') ∧ X' ≤ U := by
  let A := D.toOneStepDevissage
  have : IsAffine X := A.affine_X
  obtain ⟨b, hbU, hb⟩ := (isAffineOpen_top X).exists_basicOpen_le (⟨x, hx⟩ : U) trivial
  have hz : D.z ∈ A.i ⁻¹ᵁ X.basicOpen b := by
    change A.i D.z ∈ X.basicOpen b
    rwa [D.i_z]
  obtain ⟨V₀, hy, hV₀⟩ :=
    exists_open_preimage_le A.π D.z D.y D.π_z D.fiber_eq_singleton (A.i ⁻¹ᵁ X.basicOpen b) hz
  obtain ⟨d, hdV, hd⟩ := (isAffineOpen_top A.Y).exists_basicOpen_le (⟨D.y, hy⟩ : V₀) trivial
  refine ⟨A.Y.basicOpen d, d, rfl, hd, fun W c hWc hyW hWV => ?_⟩
  obtain ⟨S', X', B, hB, hXU⟩ := exists_shrinkingOpens_smooth_inside f F x D W c hWc hyW
    (X.basicOpen b) b rfl hb ((A.π.preimage_mono (hWV.trans hdV)).trans hV₀)
  exact ⟨S', X', B, hB, hXU.trans hbU⟩

/-- Four opens for a shrinking of the one-step dévissage of a stage with distinguished points define
a restriction of the stage to these opens, for every module isomorphic to the restriction of `F`. -/
lemma exists_stageIsStandardRestriction_of_shrinkingOpens {X S : Scheme.{u}} {f : X ⟶ S}
    {F : X.Modules} {x : X} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : DevissageStage f F (f x)) (P : PointedDevissageStage f F (f x) x D) {S' : S.Opens}
    {X' : X.Opens} (A : D.oneStep.ShrinkingOpens x P.y S' X') (M : X'.toScheme.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (eM : M ≅ F.restrict X'.ι) :
    ∃ D' : DevissageStage (f.resLE S' X' A.source_over_base) M ⟨f x, A.mem_base⟩,
      ∃ P' : PointedDevissageStage (f.resLE S' X' A.source_over_base) M ⟨f x, A.mem_base⟩
          ⟨x, A.mem_source⟩ D',
        ∃ R : StageIsStandardRestriction S'.ι X'.ι D D',
          ∃ _ : PointedStageIsStandardRestriction S'.ι X'.ι P P' R,
            IsPullback R.jZ D'.oneStep.π D.oneStep.π R.jY ∧ D'.oneStep.Y = A.Y'.toScheme ∧
              HEq R.jY A.Y'.ι ∧
              HEq D'.oneStep.g (D.oneStep.g.resLE S' A.Y' A.smooth_over_base) ∧
              HEq P'.y (⟨P.y, A.mem_smooth⟩ : A.Y'.toScheme) := by
  obtain ⟨step, rank, alpha, η, hη, hα⟩ := D
  obtain ⟨B, hB, y, hy⟩ := P
  cases hB
  cases hy
  have := A.surjective_resLE
  have hz : B.z ∈ A.Z' := by
    rw [A.closed_eq_source]
    exact (congrArg (· ∈ X') B.i_z).mpr A.mem_source
  exact exists_stageIsStandardRestriction_of_standardShrinking
    ⟨B.toOneStepDevissage, rank, alpha, η, hη, hα⟩ ⟨B, .rfl, B.y, .rfl⟩
    (standardShrinkingOfOpens f F x B S' X' A.Z' A.Y' A.base_section A.source_section
      A.closed_section A.smooth_section A.base_standard A.source_standard A.closed_standard
      A.smooth_standard A.mem_base A.mem_source hz A.mem_smooth A.source_over_base
      A.closed_eq_source A.closed_eq_smooth A.smooth_over_base)
    A.closed_eq_smooth M (hqM := ‹_›) (htM := ‹_›) eM
    (Subtype.ext (Scheme.Hom.coe_resLE_apply f A.source_over_base ⟨x, A.mem_source⟩))

end AlgebraicGeometry

end
