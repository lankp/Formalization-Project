/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleHomSheafGlue
public import SchemeTheory.Descent.SmallAffineRingedTopos
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering

/-!
# Quasi-coherent modules on the small étale site are cartesian between affine objects

Let `S` be a scheme of a big étale site and `𝒢` a quasi-coherent sheaf of modules on the small étale
site of `S`. For a morphism `T ⟶ T'` of objects whose underlying schemes are affine, the base-change
map `Γ(T) ⊗_{Γ(T')} 𝒢(T') ⟶ 𝒢(T)` is bijective.

## Main definitions

* `AlgebraicGeometry.SmallEtale.affineChartRings`: the presheaf of rings of global functions on the
  small affine étale site of `S`.
* `AlgebraicGeometry.SmallEtale.affineChartModule` and
  `AlgebraicGeometry.SmallEtale.affineChartPresheaf`: the restriction of a sheaf of modules to the
  small affine étale site.

## Main results

* `AlgebraicGeometry.SmallEtale.faithfullyFlat_pi_affineChartRings`: a finite covering family is
  faithfully flat on global functions.
* `AlgebraicGeometry.SmallEtale.isIso_restrictionBaseChange_affineChart_of_isQuasicoherentOnSite`: a
  quasi-coherent sheaf of modules on the small affine étale site is cartesian.
* `AlgebraicGeometry.SmallEtale.bijective_restrictionBaseChange_of_isQuasicoherentOnSite`: a
  quasi-coherent sheaf of modules on the small étale site is cartesian between affine objects.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0H04](https://stacks.math.columbia.edu/tag/0H04)
* [Stacks Project, Tag 021B](https://stacks.math.columbia.edu/tag/021B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v m

namespace AlgebraicGeometry.SmallEtale

open DCAG.PresheafOfModules

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The rings of the affine objects of the small étale site -/

/-- The presheaf of rings of global functions on the small affine étale site of `S`, the
restriction of the structure presheaf. -/
noncomputable abbrev affineChartRings : (SmallAffineEtale B S hS)ᵒᵖ ⥤ CommRingCat.{u} :=
  (SmallAffineEtale.inclusion B S hS).op ⋙ commStructurePresheaf B S hS

/-- The restriction map of `affineChartRings` along a morphism is the map of global functions of
the underlying morphism of schemes. -/
theorem affineChartRings_map {U V : SmallAffineEtale B S hS} (f : U ⟶ V) :
    (affineChartRings B S hS).map f.op =
      ((SmallAffineEtale.toScheme B S hS).map f).appTop :=
  rfl

/-- The underlying morphism of schemes of a morphism of the small affine étale site is étale. -/
theorem etale_smallAffineEtale_toScheme_map {U V : SmallAffineEtale B S hS} (f : U ⟶ V) :
    Etale ((SmallAffineEtale.toScheme B S hS).map f) :=
  inferInstanceAs (Etale ((toScheme B S hS).map ((SmallAffineEtale.inclusion B S hS).map f)))

/-- The underlying morphism of schemes of a morphism of the small affine étale site is flat. -/
theorem flat_smallAffineEtale_toScheme_map {U V : SmallAffineEtale B S hS} (f : U ⟶ V) :
    Flat ((SmallAffineEtale.toScheme B S hS).map f) :=
  (Etale.iff_flat_and_formallyUnramified.mp
    (etale_smallAffineEtale_toScheme_map B S hS f)).1

/-- The restriction maps of `affineChartRings` are flat. -/
theorem flat_affineChartRings_map {U V : SmallAffineEtale B S hS} (f : U ⟶ V) :
    ((affineChartRings B S hS).map f.op).hom.Flat := by
  rw [affineChartRings_map]
  exact HasRingHomProperty.appTop (P := @Flat) _ (flat_smallAffineEtale_toScheme_map B S hS f)

/-- For a finite jointly surjective family `V i ⟶ U` in the small affine étale site, the ring of
global functions on `U` maps faithfully flatly to the product of those on the `V i`. -/
theorem faithfullyFlat_pi_affineChartRings {U : SmallAffineEtale B S hS}
    {I : Type v} [Finite I] (V : I → SmallAffineEtale B S hS) (g : ∀ i, V i ⟶ U)
    (hcover : ∀ x, ∃ i, x ∈ Set.range ((SmallAffineEtale.toScheme B S hS).map (g i))) :
    (RingHom.pi
      (fun i ↦ ((affineChartRings B S hS).map (g i).op).hom)).FaithfullyFlat := by
  change (RingHom.pi
    (fun i ↦ (((SmallAffineEtale.toScheme B S hS).map (g i)).appTop).hom)).FaithfullyFlat
  have := fun i ↦ flat_smallAffineEtale_toScheme_map B S hS (g i)
  exact AlgebraicGeometry.Scheme.faithfullyFlat_pi_appTop
    (fun i ↦ (SmallAffineEtale.toScheme B S hS).obj (V i))
    (fun i ↦ (SmallAffineEtale.toScheme B S hS).map (g i)) hcover

/-- A fibre product square of the small affine étale site becomes a pushout square of the rings
of global functions. -/
theorem isPushout_affineChartRings
    {X Y Z P : SmallAffineEtale B S hS}
    {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback fst snd a b) :
    IsPushout ((affineChartRings B S hS).map a.op)
      ((affineChartRings B S hS).map b.op)
      ((affineChartRings B S hS).map fst.op)
      ((affineChartRings B S hS).map snd.op) :=
  DCAG.Sites.isPushout_schemeRings_of_isPullback (SmallAffineEtale.toScheme B S hS)
    (affineChartRings B S hS) rfl h

/-- A fibre product square of a slice of the small affine étale site becomes a pushout square of
the rings of global functions. -/
theorem isPushout_affineChartRings_over (U : SmallAffineEtale B S hS)
    {X Y Z P : Over U}
    {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback fst snd a b) :
    IsPushout (((Over.forget U).op ⋙ affineChartRings B S hS).map a.op)
      (((Over.forget U).op ⋙ affineChartRings B S hS).map b.op)
      (((Over.forget U).op ⋙ affineChartRings B S hS).map fst.op)
      (((Over.forget U).op ⋙ affineChartRings B S hS).map snd.op) := by
  have _ : PreservesLimitsOfShape WalkingCospan
      (Over.forget U ⋙ SmallAffineEtale.toScheme B S hS) := by
    apply comp_preservesLimitsOfShape
  have _ : ∀ V : Over U, AlgebraicGeometry.IsAffine
      ((Over.forget U ⋙ SmallAffineEtale.toScheme B S hS).obj V) :=
    fun V ↦ SmallAffineEtale.isAffine_toScheme_obj B S hS V.left
  exact DCAG.Sites.isPushout_schemeRings_of_isPullback
    (Over.forget U ⋙ SmallAffineEtale.toScheme B S hS)
    ((Over.forget U).op ⋙ affineChartRings B S hS) rfl h

/-- The underlying family of schemes of a covering family of the small affine étale site is a
flat covering. -/
private theorem presieve₀_map_mem_precoverage_flat {U : SmallAffineEtale B S hS}
    (E : PreZeroHypercover U) (hE : SmallAffineEtale.IsCovering B S hS ⟨U, E⟩) :
    (E.map (SmallAffineEtale.toScheme B S hS)).presieve₀ ∈
      Scheme.precoverage @Flat ((SmallAffineEtale.toScheme B S hS).obj U) := by
  have _ := hE.2
  obtain ⟨hs, het⟩ := (Scheme.presieve₀_mem_precoverage_iff
    (E.map (SmallAffineEtale.toScheme B S hS))).mp (BigEtaleSite.IsCovering.etale hE.1)
  exact (Scheme.presieve₀_mem_precoverage_iff _).mpr
    ⟨hs, fun i ↦ by have := het i; infer_instance⟩

/-- The covering families of the small affine étale site of `S` are finite, and flat coverings on
the underlying schemes. -/
theorem smallAffineEtale_covering_finite_flat {U : SmallAffineEtale B S hS} (P : Presieve U)
    (hP : P ∈ SmallAffineEtale.precoverage B S hS U) :
    P.uncurry.Finite ∧ P.map (SmallAffineEtale.toScheme B S hS) ∈
      Scheme.precoverage @Flat ((SmallAffineEtale.toScheme B S hS).obj U) := by
  obtain ⟨E, rfl, hE⟩ := hP
  have _ := hE.2
  refine ⟨Precoverage.ofArrows_mem_finite _ _, ?_⟩
  rw [← PreZeroHypercover.presieve₀_map]
  exact presieve₀_map_mem_precoverage_flat B S hS E hE

/-! ### A cartesian module over the chart rings is a sheaf -/

/-- A cartesian presheaf of modules over the rings of global functions on a slice of the small
affine étale site is a sheaf. -/
theorem isSheaf_of_cartesian_affineChart_over (U : SmallAffineEtale B S hS)
    (M : PresheafOfModules.{max m (u + 1)}
      ((Over.forget U).op ⋙ affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat))
    (hM : ∀ {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y),
      IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)}
        (R := (Over.forget U).op ⋙ affineChartRings B S hS) M f)) :
    Presheaf.IsSheaf ((SmallAffineEtale.topology B S hS).over U) M.presheaf := by
  have _ : PreservesLimitsOfShape WalkingCospan
      (Over.forget U ⋙ SmallAffineEtale.toScheme B S hS) := by
    apply comp_preservesLimitsOfShape
  refine isSheaf_of_cartesian_of_flat_refinements.{u, u + 1, u, m, u}
    (Over.forget U ⋙ SmallAffineEtale.toScheme B S hS)
    ((Over.forget U).op ⋙ affineChartRings B S hS) ?_ ?_ M hM _ ?_
  · intro V E hfin hE
    have _ := hfin
    obtain ⟨hcov, -⟩ := (Scheme.presieve₀_mem_precoverage_iff
      (E.map (Over.forget U ⋙ SmallAffineEtale.toScheme B S hS))).mp hE
    exact faithfullyFlat_pi_affineChartRings B S hS (fun k ↦ (E.X k).left)
      (fun k ↦ (E.f k).left) hcov
  · intro _ _ _ _ _ _ _ _ h
    exact isPushout_affineChartRings_over B S hS U h
  · intro V T hT
    exact DCAG.Sites.exists_finite_flat_refinement_over
      (SmallAffineEtale.toScheme B S hS) (SmallAffineEtale.precoverage B S hS)
      (smallAffineEtale_covering_finite_flat B S hS) U T hT

/-! ### Quasi-coherent modules on the small affine étale site -/

/-- A sheaf of modules on the small affine étale site with a global presentation on a slice is
cartesian on that slice. -/
theorem isIso_restrictionBaseChange_chart_over_of_hasGlobalPresentation
    (hRing : Presheaf.IsSheaf (SmallAffineEtale.topology B S hS)
      (affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat))
    (M : SheafOfModules.{max m (u + 1)}
      (⟨affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat, hRing⟩ :
        Sheaf (SmallAffineEtale.topology B S hS) RingCat.{u}))
    (U : SmallAffineEtale B S hS) (hM : (M.over U).HasGlobalPresentation)
    {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y) :
    IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)}
      (R := (Over.forget U).op ⋙ affineChartRings B S hS) (M.over U).val f) := by
  apply isIso_restrictionBaseChange_of_hasGlobalPresentation.{u + 1, u, u, m}
    ((Over.forget U).op ⋙ affineChartRings B S hS)
    (Sheaf.over (⟨affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat, hRing⟩ :
      Sheaf (SmallAffineEtale.topology B S hS) RingCat.{u}) U).property
    (fun N hN ↦ isSheaf_of_cartesian_affineChart_over B S hS U N hN)
    (M.over U) hM f

/-- The base change of a covering family of the small affine étale site is a covering family. -/
private theorem ofArrows_pullback_fst_mem_topology {U V : SmallAffineEtale B S hS} (f : U ⟶ V)
    {I : Type*} (W : I → SmallAffineEtale B S hS) (gw : ∀ i, W i ⟶ V)
    (hcover : Sieve.ofArrows W gw ∈ SmallAffineEtale.topology B S hS V) :
    Sieve.ofArrows (fun i ↦ pullback f (gw i)) (fun i ↦ pullback.fst f (gw i)) ∈
      SmallAffineEtale.topology B S hS U := by
  refine (SmallAffineEtale.topology B S hS).superset_covering ?_
    ((SmallAffineEtale.topology B S hS).pullback_stable f hcover)
  intro Z h hh
  obtain ⟨Y, g₁, g₂, ⟨i⟩, hg⟩ := hh
  have hmem := (Sieve.ofArrows (fun i ↦ pullback f (gw i))
      (fun i ↦ pullback.fst f (gw i))).downward_closed
    (Sieve.ofArrows_mk (fun i ↦ pullback f (gw i)) (fun i ↦ pullback.fst f (gw i)) i)
    (pullback.lift h g₁ hg.symm)
  rwa [pullback.lift_fst] at hmem

/-- A sheaf of modules on the small affine étale site of `S` that is cartesian on each member of
a finite covering family of `V` is cartesian along every morphism to `V`. -/
theorem isIso_restrictionBaseChange_affineChart_of_cover
    (M : PresheafOfModules.{max m (u + 1)}
      (affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat))
    (hs : Presheaf.IsSheaf (SmallAffineEtale.topology B S hS) M.presheaf)
    {V : SmallAffineEtale B S hS} {I : Type (u + 1)} [Finite I]
    (W : I → SmallAffineEtale B S hS) (gw : ∀ i, W i ⟶ V)
    (hcover : Sieve.ofArrows W gw ∈ SmallAffineEtale.topology B S hS V)
    (hcart : ∀ (i : I) {X Y : SmallAffineEtale B S hS} (x : X ⟶ W i) (y : Y ⟶ W i)
      (a : X ⟶ Y), a ≫ y = x →
      IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M a.op))
    {U : SmallAffineEtale B S hS} (f : U ⟶ V) :
    IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M f.op) := by
  classical
  have hsT : Presieve.IsSheaf (SmallAffineEtale.topology B S hS)
      (M.presheaf ⋙ forget AddCommGrpCat) := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact (Presheaf.isSheaf_iff_isSheaf_comp (SmallAffineEtale.topology B S hS)
      M.presheaf (forget AddCommGrpCat)).mp hs
  have hcoverU := ofArrows_pullback_fst_mem_topology B S hS f W gw hcover
  have hsfV : Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows W gw) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hsT _ hcover)
  have hsfU : Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows (fun i ↦ pullback f (gw i)) (fun i ↦ pullback.fst f (gw i))) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hsT _ hcoverU)
  exact isIso_restrictionBaseChange_of_cover M f W gw
    (flat_affineChartRings_map B S hS f) hsfV hsfU
    (fun i ↦ isPushout_affineChartRings B S hS (IsPullback.of_hasPullback f (gw i)))
    (fun c ↦ isPushout_affineChartRings B S hS (IsPullback.of_hasPullback f _))
    (fun i ↦ hcart i (pullback.snd f (gw i)) (𝟙 _) (pullback.snd f (gw i)) (by simp))
    (fun c ↦ hcart c.1 (pullback.snd f (pullback.fst (gw c.1) (gw c.2) ≫ gw c.1) ≫
      pullback.fst (gw c.1) (gw c.2)) (pullback.fst (gw c.1) (gw c.2))
      (pullback.snd f (pullback.fst (gw c.1) (gw c.2) ≫ gw c.1)) rfl)

/-- A quasi-coherent sheaf of modules on the small affine étale site of `S` is cartesian. -/
theorem isIso_restrictionBaseChange_affineChart_of_isQuasicoherentOnSite
    (hRing : Presheaf.IsSheaf (SmallAffineEtale.topology B S hS)
      (affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat))
    (M : SheafOfModules.{max m (u + 1)}
      (⟨affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat, hRing⟩ :
        Sheaf (SmallAffineEtale.topology B S hS) RingCat.{u}))
    (hM : M.IsQuasicoherentOnSite)
    {U V : SmallAffineEtale B S hS} (f : U ⟶ V) :
    IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M.val f.op) := by
  classical
  obtain ⟨I, hI, W, g, hcover, hpres⟩ :=
    DCAG.SheafOfModules.exists_finite_globalPresentation_cover.{u + 1, u, u, m}
      (SmallAffineEtale.precoverage B S hS)
      (fun P hP ↦ (smallAffineEtale_covering_finite_flat B S hS P hP).1) M hM V
  have hcart (i : I) {X Y : (Over (W i))ᵒᵖ} (a : X ⟶ Y) :=
    isIso_restrictionBaseChange_chart_over_of_hasGlobalPresentation B S hS hRing M (W i)
      (hpres i) a
  have _ := hI
  have hcart' : ∀ (i : I) {X Y : SmallAffineEtale B S hS} (x : X ⟶ W i) (y : Y ⟶ W i)
      (a : X ⟶ Y), a ≫ y = x →
      IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M.val a.op) := by
    intro i X Y x y a ha
    exact hcart i (Quiver.Hom.op (Over.homMk (U := Over.mk x) (V := Over.mk y) a ha))
  exact isIso_restrictionBaseChange_affineChart_of_cover B S hS M.val M.isSheaf W g
    hcover hcart' f

/-! ### Quasi-coherent modules on the small étale site -/

/-- The inclusion of the small affine étale site is continuous on every slice. -/
instance smallAffineEtale_overPost_isContinuous (X : SmallAffineEtale B S hS) :
    (Over.post (X := X) (SmallAffineEtale.inclusion B S hS)).IsContinuous
      ((SmallAffineEtale.topology B S hS).over X)
      ((topology B S hS).over ((SmallAffineEtale.inclusion B S hS).obj X)) := by
  have _ := DCAG.Sites.overPost_isDenseSubsite
    (J := SmallAffineEtale.topology B S hS) (K := topology B S hS)
    (SmallAffineEtale.inclusion B S hS) X
  infer_instance

/-- The restriction to the small affine étale site of a sheaf of modules on the small étale site
of `S`, over the restriction of the structure sheaf. -/
noncomputable abbrev affineChartModule (G : SheafOfModules.{u} (structureSheaf B S hS)) :
    SheafOfModules.{u}
      (((SmallAffineEtale.inclusion B S hS).sheafPushforwardContinuous RingCat.{u}
        (SmallAffineEtale.topology B S hS) (topology B S hS)).obj (structureSheaf B S hS)) :=
  (_root_.SheafOfModules.pushforward.{u} (𝟙 _)).obj G

/-- The underlying presheaf of `affineChartModule`, as a presheaf of modules over
`affineChartRings`. -/
noncomputable abbrev affineChartPresheaf (G : SheafOfModules.{u} (structureSheaf B S hS)) :
    PresheafOfModules.{u} (affineChartRings B S hS ⋙ forget₂ CommRingCat RingCat) :=
  (affineChartModule B S hS G).val

/-- The restriction to the small affine étale site of a quasi-coherent sheaf of modules on the
small étale site is cartesian. -/
theorem bijective_restrictionBaseChange_affineChartModule
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : G.IsQuasicoherentOnSite)
    {X Y : (SmallAffineEtale B S hS)ᵒᵖ} (a : X ⟶ Y) :
    Function.Bijective (restrictionBaseChange.{u + 1, u, u, u}
      (R := affineChartRings B S hS) (affineChartPresheaf B S hS G) a) := by
  have h₁ := DCAG.SheafOfModules.isQuasicoherentOnSite_restriction
    (J := topology B S hS) (K := SmallAffineEtale.topology B S hS)
    (SmallAffineEtale.inclusion B S hS) (structureSheaf B S hS) G hG
  have h₂ := _root_.SheafOfModules.isQuasicoherentOnSite_uliftForPresentation h₁
  have h₃ := isIso_restrictionBaseChange_affineChart_of_isQuasicoherentOnSite.{u, u}
    B S hS _ _ h₂ a.unop
  exact bijective_restrictionBaseChange_of_uliftForPresentation
    (affineChartRings B S hS) _ _ _ h₃

/-- Let `𝒢` be a quasi-coherent sheaf of modules on the small étale site of `S` and `f : T ⟶ T'`
a morphism of objects whose underlying schemes are affine. Then the base-change map
`Γ(T) ⊗_{Γ(T')} 𝒢(T') ⟶ 𝒢(T)` is bijective. -/
theorem bijective_restrictionBaseChange_of_isQuasicoherentOnSite
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : G.IsQuasicoherentOnSite)
    {T T' : SmallEtale B S hS}
    (hT : AlgebraicGeometry.IsAffine ((toScheme B S hS).obj T))
    (hT' : AlgebraicGeometry.IsAffine ((toScheme B S hS).obj T'))
    (f : T ⟶ T') :
    Function.Bijective
      (restrictionBaseChange (R := commStructurePresheaf B S hS) G.val f.op) := by
  have h := bijective_restrictionBaseChange_of_restriction
    (J := topology B S hS) (K := SmallAffineEtale.topology B S hS)
    (SmallAffineEtale.inclusion B S hS) (commStructurePresheaf B S hS) _ G _
    (bijective_restrictionBaseChange_affineChartModule B S hS G hG
      ((SmallAffineEtale.inclusion B S hS).preimage
        (X := (⟨T, hT⟩ : SmallAffineEtale B S hS)) (Y := ⟨T', hT'⟩) f).op)
  rwa [(SmallAffineEtale.inclusion B S hS).map_preimage] at h

/-- A sheaf of modules `𝒢` on the small étale site of `S` is cartesian on affine objects if, for
every morphism `T ⟶ T'` of objects with affine underlying schemes, the base change of `𝒢(T')` along
`Γ(T', 𝒪) ⟶ Γ(T, 𝒪)` is `𝒢(T)`. -/
def IsCartesianOnAffines (G : SheafOfModules.{u} (structureSheaf B S hS)) : Prop :=
  ∀ {T T' : SmallEtale B S hS} (g : T ⟶ T'),
    AlgebraicGeometry.IsAffine ((toScheme B S hS).obj T) →
      AlgebraicGeometry.IsAffine ((toScheme B S hS).obj T') →
        Function.Bijective (DCAG.PresheafOfModules.restrictionBaseChange
          (R := commStructurePresheaf B S hS) G.val g.op)

/-- A quasi-coherent module on the small étale site of `S` is cartesian on affine objects. -/
theorem isCartesianOnAffines_of_isQuasicoherentOnSite
    (G : SheafOfModules.{u} (structureSheaf B S hS)) (hG : G.IsQuasicoherentOnSite) :
    IsCartesianOnAffines B S hS G :=
  fun g hT hT' ↦ bijective_restrictionBaseChange_of_isQuasicoherentOnSite B S hS G hG hT hT' g

end AlgebraicGeometry.SmallEtale

end
