/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjTwistTransition.lean,
with parts of the files RelativeProjTwist.lean and RelativeProjDirected.lean beside it
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Descent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Descent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Functorial
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing

/-!
# The twisting sheaves of a relative `Proj`

Let `s` be a quasi-coherent graded algebra `𝒜` on a scheme. Its relative `Proj` is glued from the
charts `Proj 𝒜(W)`, for the affine opens `W` of the base. For `W ≤ W'` the morphism
`r : Proj 𝒜(W) ⟶ Proj 𝒜(W')` of charts carries an isomorphism `r^* 𝒪(n) ≅ 𝒪(n)`. These isomorphisms
are locally directed glueing data for the sheaves `𝒪(n)` on the charts, and `𝒪_{Proj(s)}(n)` is the
glued sheaf.

## Main definitions

* `DCAG.RelativeProj.Situation.twistChart`: the sheaf `𝒪(n)` on a chart.
* `DCAG.RelativeProj.Situation.twistPushforwardMap`: the comparison of the direct images of the
  sheaves `𝒪(n)` on two charts.
* `DCAG.RelativeProj.Situation.twistDirectedGlueData`: the glueing data.
* `DCAG.RelativeProj.Situation.twistSheaf`: the sheaf `𝒪_{Proj(s)}(n)`.
* `DCAG.RelativeProj.Situation.twistSheafChartIso`: its restriction to a chart is `𝒪(n)`.

## Main results

* `DCAG.RelativeProj.Situation.locallyDirected_relativeProjChart`: the intersection of the charts
  over `W` and `W'` is covered by the charts over the affine opens contained in `W ⊓ W'`.
* `DCAG.RelativeProj.Situation.bijective_twistPushforwardMap_app`: the comparison is bijective on
  the sections over an open of the smaller chart.
* `DCAG.RelativeProj.Situation.twistPushforwardMap_chartSectionsIso`: the values of a section of
  `𝒪_{Proj(s)}(n)` on two charts correspond.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjTwistComparison DCAG.SheafOfModules

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.ProjTwistComparison

variable {A B C : Type u} {σ τ ρ : Type u}
  [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike ρ C] [AddSubgroupClass ρ C]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ρ} [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

/-- The map on the fibres of the twists at a point given by a composite of homomorphisms of graded
rings is the composite of the maps given by the factors. -/
theorem fibreMap_comp_of_eq (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ) (ψ : ℬ →+*ᵍ 𝒞)
    (hψ : 𝒞₊ ≤ ℬ₊.map ψ) (χ : 𝒜 →+*ᵍ 𝒞) (hχ : 𝒞₊ ≤ 𝒜₊.map χ) (hc : χ = ψ.comp φ)
    (x : ProjectiveSpectrum 𝒞) {P : ProjectiveSpectrum 𝒜 → Prop}
    (f : ∀ q : Subtype P, ModuleFiber (M := A) 𝒜 q.1)
    (h₁ : P (ProjectiveSpectrum.comapFun χ hχ x))
    (h₂ : P (ProjectiveSpectrum.comapFun φ hφ (ProjectiveSpectrum.comapFun ψ hψ x))) :
    fibreMap χ hχ x (f ⟨_, h₁⟩)
      = fibreMap ψ hψ x (fibreMap φ hφ (ProjectiveSpectrum.comapFun ψ hψ x) (f ⟨_, h₂⟩)) := by
  subst hc
  exact fibreMap_comp φ hφ ψ hψ hχ x (f ⟨_, h₁⟩)

end DCAG.ProjTwistComparison

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- The charts of a relative `Proj` are ordered by inclusion of the affine opens of the base. -/
theorem opensRange_relativeProjChart_mono {W W' : s.base.affineOpens} (h : W ≤ W') :
    (relativeProjChart s W).opensRange ≤ (relativeProjChart s W').opensRange := by
  rw [opensRange_relativeProjChart, opensRange_relativeProjChart]
  exact fun x hx ↦ h hx

/-- The intersection of the charts over two affine opens `W` and `W'` of the base is covered by the
charts over the affine opens contained in `W ⊓ W'`. -/
theorem locallyDirected_relativeProjChart (W W' : s.base.affineOpens) :
    (relativeProjChart s W).opensRange ⊓ (relativeProjChart s W').opensRange
      ≤ ⨆ m : {m : s.base.affineOpens // m ≤ W ∧ m ≤ W'},
          (relativeProjChart s m.1).opensRange := by
  rw [opensRange_relativeProjChart, opensRange_relativeProjChart]
  intro x hx
  obtain ⟨-, ⟨V, hVaff, rfl⟩, hxV, hVle⟩ :=
    s.base.isBasis_affineOpens.exists_subset_of_mem_open
      (show relativeProjToBase s x ∈ ((W.1 ⊓ W'.1 : s.base.Opens) : Set s.base) from ⟨hx.1, hx.2⟩)
      (W.1 ⊓ W'.1).isOpen
  refine TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨⟨V, hVaff⟩, fun y hy ↦ (hVle hy).1, fun y hy ↦ (hVle hy).2⟩, ?_⟩
  rw [opensRange_relativeProjChart]
  exact hxV

variable (n : ℤ)

/-- The twisting sheaf `𝒪(n)` on the chart `Proj 𝒜(W)` of a relative `Proj`. It is an abbreviation
so that the instances for twisting sheaves apply. -/
abbrev twistChart (W : s.base.affineOpens) :
    (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).Modules :=
  ProjectiveSpectrum.Proj.twistingSheaf (s.sectionRingGrading W.1) n

/-- Restriction along an equality of opens is bijective. -/
theorem bijective_presheaf_map_eqToHom {Y : Scheme.{u}} (M : Y.Modules)
    {P Q : Y.Opens} (e : P = Q) :
    Function.Bijective (M.presheaf.map (eqToHom e).op) := by
  subst e
  simpa using Function.bijective_id

/-- The inverse image of an open `V` in the chart over `W` is the inverse image under the morphism
of charts of its inverse image in the chart over `W'`. -/
theorem preimage_relativeProjChart_eq {W W' : s.base.affineOpens} (h : W ≤ W')
    (V : (relativeProj s).Opens) :
    relativeProjChart s W ⁻¹ᵁ V =
      projInclusionMap s W.1 W'.1 h W.2 W'.2 ⁻¹ᵁ (relativeProjChart s W' ⁻¹ᵁ V) :=
  congrArg (fun f ↦ f ⁻¹ᵁ V) (relativeProjChart_transition s h).symm

/-- The morphism of charts is compatible with the charts, on points. -/
private theorem relativeProjChart_projInclusionMap_apply {W W' : s.base.affineOpens} (h : W ≤ W')
    (z : AlgebraicGeometry.Proj (s.sectionRingGrading W.1)) :
    relativeProjChart s W' (projInclusionMap s W.1 W'.1 h W.2 W'.2 z)
      = relativeProjChart s W z := by
  rw [← Scheme.Hom.comp_apply, relativeProjChart_transition s h]

/-- The morphism of charts maps a point over `V` of the chart over `W` to a point over `V` of the
chart over `W'`. -/
theorem comapFun_gradedSectionRestriction_mem {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (x : relativeProjChart s W ⁻¹ᵁ V) :
    ProjectiveSpectrum.comapFun (gradedSectionRestriction s W.1 W'.1 h)
        (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2) x.1
      ∈ relativeProjChart s W' ⁻¹ᵁ V := by
  change relativeProjChart s W' (projInclusionMap s W.1 W'.1 h W.2 W'.2 x.1) ∈ V
  rw [relativeProjChart_projInclusionMap_apply]
  exact x.2

/-- For `W ≤ W'`, the comparison of the direct images in the relative `Proj` of the sheaf `𝒪(n)` on
the chart over `W'` and on the chart over `W`. -/
def twistPushforwardMap {W W' : s.base.affineOpens} (h : W ≤ W') :
    (Scheme.Modules.pushforward (relativeProjChart s W')).obj (twistChart s n W') ⟶
      (Scheme.Modules.pushforward (relativeProjChart s W)).obj (twistChart s n W) :=
  (Scheme.Modules.pushforward (relativeProjChart s W')).map
      (pushforwardTwistMap (gradedSectionRestriction s W.1 W'.1 h)
        (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2) n) ≫
    (Scheme.Modules.pushforwardComp
        (projInclusionMap s W.1 W'.1 h W.2 W'.2) (relativeProjChart s W')).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (relativeProjChart_transition s h)).hom.app _

/-- On the sections over `V`, the comparison is the map of twists of the homomorphism
`𝒜(W') ⟶ 𝒜(W)`. -/
theorem twistPushforwardMap_apply {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens}
    (y : ToType (openSections (relativeProjChart s W') (twistChart s n W') V)) :
    ((twistPushforwardMap s n h).val.app (op V)).hom y =
      (twistChart s n W).presheaf.map (eqToHom (preimage_relativeProjChart_eq s h V)).op
        (sectionsMap (gradedSectionRestriction s W.1 W'.1 h)
          (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2) n
          (relativeProjChart s W' ⁻¹ᵁ V) y) := rfl

/-- The comparison is bijective on the sections over an open contained in the chart over `W`. -/
theorem bijective_twistPushforwardMap_app {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange) :
    Function.Bijective ((twistPushforwardMap s n h).val.app (op V)).hom := by
  have hfun : ⇑((twistPushforwardMap s n h).val.app (op V)).hom =
      (fun z ↦ (twistChart s n W).presheaf.map
          (eqToHom (preimage_relativeProjChart_eq s h V)).op z) ∘
        sectionsMap (gradedSectionRestriction s W.1 W'.1 h)
          (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2) n
          (relativeProjChart s W' ⁻¹ᵁ V) :=
    funext (twistPushforwardMap_apply s n h)
  rw [hfun]
  refine Function.Bijective.comp (bijective_presheaf_map_eqToHom _ _) ?_
  refine bijective_sectionsMap_gradedSectionRestriction s h W.2 W'.2 n _ fun x ↦ ?_
  obtain ⟨z, hz⟩ := hV x.2
  refine ⟨z, (relativeProjChart s W').isOpenEmbedding.injective ?_⟩
  exact (relativeProjChart_projInclusionMap_apply s h z).trans hz

/-- The comparison for `W ≤ W''` is the composite of those for `W' ≤ W''` and `W ≤ W'`. -/
theorem twistPushforwardMap_comp_apply {W W' W'' : s.base.affineOpens} (h : W ≤ W')
    (h' : W' ≤ W'') {V : (relativeProj s).Opens}
    (y : ToType (openSections (relativeProjChart s W'') (twistChart s n W'') V)) :
    ((twistPushforwardMap s n (h.trans h')).val.app (op V)).hom y
      = ((twistPushforwardMap s n h).val.app (op V)).hom
          (((twistPushforwardMap s n h').val.app (op V)).hom y) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  exact fibreMap_comp_of_eq (gradedSectionRestriction s W'.1 W''.1 h')
    (irrelevant_le_map_gradedSectionRestriction s W'.1 W''.1 h' W'.2 W''.2)
    (gradedSectionRestriction s W.1 W'.1 h)
    (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
    (gradedSectionRestriction s W.1 W''.1 (h.trans h'))
    (irrelevant_le_map_gradedSectionRestriction s W.1 W''.1 (h.trans h') W.2 W''.2)
    (gradedSectionRestriction_comp s W.1 W'.1 W''.1 h h') x.1 y.1
    (comapFun_gradedSectionRestriction_mem s (h.trans h') x)
    (comapFun_gradedSectionRestriction_mem s h' ⟨_, comapFun_gradedSectionRestriction_mem s h x⟩)

/-- The comparison commutes with restriction. -/
theorem twistPushforwardMap_naturality {W W' : s.base.affineOpens} (h : W ≤ W')
    {V U : (relativeProj s).Opens} (hUV : U ≤ V)
    (y : ToType (openSections (relativeProjChart s W') (twistChart s n W') V)) :
    ((twistPushforwardMap s n h).val.app (op U)).hom
        (((Scheme.Modules.pushforward (relativeProjChart s W')).obj
          (twistChart s n W')).val.map (homOfLE hUV).op y)
      = ((Scheme.Modules.pushforward (relativeProjChart s W)).obj
          (twistChart s n W)).val.map (homOfLE hUV).op
          (((twistPushforwardMap s n h).val.app (op V)).hom y) :=
  PresheafOfModules.naturality_apply (twistPushforwardMap s n h).val (homOfLE hUV).op y

/-- For an open `V` of the chart over `W ≤ W'`, the linear isomorphism of the sections over `V` of
`𝒪(n)` on the chart over `W` with those on the chart over `W'`, inverse to the comparison. -/
def twistTransEquiv {W W' : s.base.affineOpens} (h : W ≤ W') {V : (relativeProj s).Opens}
    (hV : V ≤ (relativeProjChart s W).opensRange) :
    openSections (relativeProjChart s W) (twistChart s n W) V
      ≃ₗ[ToType ((relativeProj s).ringCatSheaf.obj.obj (op V))]
      openSections (relativeProjChart s W') (twistChart s n W') V :=
  (LinearEquiv.ofBijective ((twistPushforwardMap s n h).val.app (op V)).hom
    (bijective_twistPushforwardMap_app s n h hV)).symm

/-- The comparison is a left inverse of `twistTransEquiv`. -/
theorem twistPushforwardMap_twistTransEquiv {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange)
    (t : ToType (openSections (relativeProjChart s W) (twistChart s n W) V)) :
    ((twistPushforwardMap s n h).val.app (op V)).hom (twistTransEquiv s n h hV t) = t :=
  (LinearEquiv.ofBijective _ (bijective_twistPushforwardMap_app s n h hV)).apply_symm_apply t

/-- The locally directed glueing data of the sheaves `𝒪(n)` on the charts. -/
def twistDirectedGlueData :
    ModulesDirectedGlueData (relativeProj s) (relativeProjChart s) where
  mod := twistChart s n
  opensRange_mono := opensRange_relativeProjChart_mono s
  locallyDirected := locallyDirected_relativeProjChart s
  trans := fun {_ _} h {_} hV ↦ twistTransEquiv s n h hV
  trans_map := by
    intro W W' h V U hV hUV t
    refine (bijective_twistPushforwardMap_app s n h (hUV.trans hV)).1 ?_
    refine (twistPushforwardMap_twistTransEquiv s n h (hUV.trans hV) _).trans
      ((twistPushforwardMap_naturality s n h hUV _).trans (congrArg
        (fun z ↦ ((Scheme.Modules.pushforward (relativeProjChart s W)).obj
          (twistChart s n W)).val.map (homOfLE hUV).op z)
        (twistPushforwardMap_twistTransEquiv s n h hV t))).symm
  trans_trans := by
    intro W W' W'' h h' V hV t
    refine (bijective_twistPushforwardMap_app s n (h.trans h') hV).1 ?_
    rw [twistPushforwardMap_twistTransEquiv s n (h.trans h') hV,
      twistPushforwardMap_comp_apply s n h h',
      twistPushforwardMap_twistTransEquiv s n h'
        (hV.trans (opensRange_relativeProjChart_mono s h)),
      twistPushforwardMap_twistTransEquiv s n h hV]

/-- The twisting sheaf `𝒪_{Proj(s)}(n)` of a relative `Proj`, glued from the sheaves `𝒪(n)` on the
charts. -/
def twistSheaf : (relativeProj s).Modules := (twistDirectedGlueData s n).glued

/-- The restriction of `𝒪_{Proj(s)}(n)` to the chart over `W` is the sheaf `𝒪(n)` on `Proj 𝒜(W)`. -/
def twistSheafChartIso (W : s.base.affineOpens) :
    (twistSheaf s n).restrict (relativeProjChart s W) ≅ twistChart s n W :=
  (twistDirectedGlueData s n).chartIso W

/-- For `W ≤ W'` and an open `V` of the chart over `W`, the comparison sends the value of a section
of `𝒪_{Proj(s)}(n)` over `V` on the chart over `W'` to its value on the chart over `W`. -/
theorem twistPushforwardMap_chartSectionsIso {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange)
    (x : ToType ((twistSheaf s n).val.obj (op V))) :
    ((twistPushforwardMap s n h).val.app (op V)).hom
        (((twistDirectedGlueData s n).chartSectionsIso W'
          (hV.trans (opensRange_relativeProjChart_mono s h))).hom x)
      = ((twistDirectedGlueData s n).chartSectionsIso W hV).hom x :=
  (((twistDirectedGlueData s n).pairTrans_eq_trans_symm h hV _).symm).trans
    ((twistDirectedGlueData s n).toModulesGlueData.trans_chartSectionsIso W' W
      (hV.trans (opensRange_relativeProjChart_mono s h)) hV x)

end DCAG.RelativeProj.Situation

end
