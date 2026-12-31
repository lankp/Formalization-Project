/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricEvaluationSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartLocalRingGermsOnOpens
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricEvaluation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPointOfSpecHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdentityNeighborhood
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.QuasiCoherent.ZariskiGluing
public import SchemeTheory.Divisors.InvertiblePullbackFlat.FiberChart
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import SchemeTheory.LimitsOfSchemes.Descending.ConstructibleImage
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import SchemeTheory.LimitsOfSchemes.ResidueFieldSpreading
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible

/-!
# The value of a germ at a geometric point given by a ring map

## Main results

* `AlgebraicGeometry.ΓSpecIso_hom_appLE_fromSpec`: the morphism $\operatorname{Spec}\Omega \to X$ of
  a ring map $\varepsilon \colon \Gamma(X, U) \to \Omega$, for $U$ affine, induces $\varepsilon$ on
  sections over $U$.
* `AlgebraicGeometry.Space.geometricEval_chartLocalRingToEtaleLocalRing_germ`: the value at a
  geometric point of the germ of a function on an open of an étale neighbourhood.

## References

* [Stacks Project, Tag 0486](https://stacks.math.columbia.edu/tag/0486)
* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite

universe u

namespace AlgebraicGeometry

/-- The map induced by a morphism of schemes on global sections, as the map of sections over the
whole schemes. -/
theorem appLE_top_top {Z Z' : Scheme.{u}} (f : Z ⟶ Z') (e : (⊤ : Z.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = Scheme.Γ.map f.op := by
  simp only [Scheme.Hom.appLE, Scheme.Γ_map_op, Scheme.Hom.appTop]
  exact (congrArg (f.app ⊤ ≫ ·) (Z.presheaf.map_id (op (f ⁻¹ᵁ (⊤ : Z'.Opens))))).trans
    (Category.comp_id _)

/-- A morphism to a scheme which factors through an affine open $U$ has image in $U$. -/
theorem le_preimage_of_comp_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {Z : Scheme.{u}} (g : Z ⟶ Spec Γ(X, U)) :
    (⊤ : Z.Opens) ≤ (g ≫ hU.fromSpec) ⁻¹ᵁ U :=
  fun z _ ↦ hU.range_fromSpec.le ⟨g.base z, rfl⟩

/-- Let $U$ be an affine open of a scheme $X$. The morphism $\operatorname{Spec}\Omega \to X$ of a
ring map $\varepsilon \colon \Gamma(X, U) \to \Omega$ induces $\varepsilon$ on the sections over
$U$. -/
theorem ΓSpecIso_hom_appLE_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {Ω : CommRingCat.{u}} (ε : Γ(X, U) ⟶ Ω) (a : Γ(X, U)) :
    (Scheme.ΓSpecIso Ω).hom.hom
        (((Spec.map ε ≫ hU.fromSpec).appLE U ⊤
          (le_preimage_of_comp_fromSpec hU (Spec.map ε))).hom a) = ε.hom a := by
  have e₂ : (⊤ : (Spec Ω).Opens) ≤ Spec.map ε ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) :=
    le_preimage_of_comp_fromSpec hU (Spec.map ε)
  have e₃ : (⊤ : (Spec Ω).Opens) ≤ Spec.map ε ⁻¹ᵁ (⊤ : (Spec Γ(X, U)).Opens) := le_top
  have key : (Spec.map ε ≫ hU.fromSpec).appLE U ⊤
        (le_preimage_of_comp_fromSpec hU (Spec.map ε)) ≫ (Scheme.ΓSpecIso Ω).hom = ε := by
    have s1 : hU.fromSpec.appLE U (hU.fromSpec ⁻¹ᵁ U) le_rfl ≫
          (Spec.map ε).appLE (hU.fromSpec ⁻¹ᵁ U) ⊤ e₂ =
        (Spec.map ε ≫ hU.fromSpec).appLE U ⊤
          (le_preimage_of_comp_fromSpec hU (Spec.map ε)) :=
      Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
    have s2 : (Spec Γ(X, U)).presheaf.map (eqToHom hU.fromSpec_preimage_self).op ≫
          (Spec.map ε).appLE (hU.fromSpec ⁻¹ᵁ U) ⊤ e₂ =
        (Spec.map ε).appLE ⊤ ⊤ e₃ :=
      Scheme.Hom.map_appLE' (Spec.map ε) e₃ hU.fromSpec_preimage_self
    rw [← s1, Scheme.Hom.appLE_eq_app, hU.fromSpec_app_self]
    simp only [Category.assoc]
    rw [reassoc_of% s2, appLE_top_top, Scheme.Γ_map_op, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) a

/-- The stalk map of $f$ at $u$ sends the germ of a section at $f(u)$ to the germ at $u$ of its
pullback. -/
theorem germ_stalkMap_appLE_apply {X Y : Scheme.{u}} (f : X ⟶ Y) {W' : Y.Opens} {U' : X.Opens}
    (hUW : U' ≤ f ⁻¹ᵁ W') {u : X} (hu : u ∈ U') (r : Γ(Y, W')) :
    (f.stalkMap u).hom ((Y.presheaf.germ W' (f.base u) (hUW hu)).hom r) =
      (X.presheaf.germ U' u hu).hom ((f.appLE W' U' hUW).hom r) :=
  CategoryTheory.congr_fun (germ_stalkMap_appLE f W' U' hUW u hu) r

/-- For equal points $x = y$, the identification of the stalks sends the germ of a section at $x$ to
its germ at $y$. -/
theorem eqToHom_stalk_germ {X : Scheme.{u}} {x y : X} (hxy : x = y) {U : X.Opens}
    (hx : x ∈ U) (hy : y ∈ U) (a : Γ(X, U)) :
    (eqToHom (congrArg (fun z ↦ X.presheaf.stalk z) hxy)).hom
        (X.presheaf.germ U x hx a) = X.presheaf.germ U y hy a := by
  subst hxy; simp

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The image under $g \colon U \to W$ of the geometric point of $\sigma \colon
\operatorname{Spec}\Omega \to U$ is that of $g \circ \sigma$. -/
theorem geometricPointMap_geometricPointOfSpecHom_of_eq {U W : BigFppfOver B S hS} (g : U ⟶ W)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (hΩ : B.Contains (Spec (.of Ω)))
    (tb : Spec (.of Ω) ⟶ S)
    (σ : Spec (.of Ω) ⟶ (BigFppfOver.toScheme B S hS).obj U)
    (hσ : σ ≫ B.inclusion.map U.hom = tb)
    (σW : Spec (.of Ω) ⟶ (BigFppfOver.toScheme B S hS).obj W)
    (hσW : σ ≫ (BigFppfOver.toScheme B S hS).map g = σW)
    (h : σW ≫ B.inclusion.map W.hom = tb) :
    geometricPointMap (yoneda.map g) (geometricPointOfSpecHom B S hS U hΩ tb σ hσ) =
      geometricPointOfSpecHom B S hS W hΩ tb σW h := by
  subst hσW; rfl

/-- Let $g \colon Z \to W$ be a morphism to an open $W$ of a scheme $X$, with composite
$h \colon Z \to X$.  The pullbacks along $g$ and along $h$ of a function on $W$ agree. -/
private theorem Γ_map_topIso_inv_apply {Z X : Scheme.{u}} (W : X.Opens) (g : Z ⟶ W.toScheme)
    (h : Z ⟶ X) (hg : g ≫ W.ι = h) (hle : (⊤ : Z.Opens) ≤ h ⁻¹ᵁ W) (a : Γ(X, W)) :
    (Scheme.Γ.map g.op).hom (W.topIso.inv.hom a) = (h.appLE W ⊤ hle).hom a := by
  subst hg
  have hW : W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv :=
    (Scheme.Opens.ι_appLE _ _ _ _).trans (congrArg X.presheaf.map (Subsingleton.elim _ _))
  have hc := Scheme.Hom.appLE_comp_appLE g W.ι W ⊤ ⊤ W.ι_preimage_self.ge (by simp)
  rw [← hc, hW]
  exact (CommRingCat.comp_apply _ _ a).symm.trans
    (congrArg (fun φ ↦ (W.topIso.inv ≫ φ).hom a) (appLE_top_top g _).symm)

/-- For equal geometric points, the values of a germ agree under the identifications of the local
rings and of the fields. -/
theorem geometricEval_eqToHom_cast {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {z₁ z₂ : GeometricPoint B S hS F} (h : z₁ = z₂)
    (t : ↥(etaleLocalRing B S hS F z₁)) (Ω : Type u)
    (c₁ : z₁.val.carrier = Ω) (c₂ : z₂.val.carrier = Ω) :
    cast c₂ (geometricEval B S hS F z₂
        ((eqToHom (congrArg (etaleLocalRing B S hS F) h)).hom t)) =
      cast c₁ (geometricEval B S hS F z₁ t) := by
  subst h; simp

/-- Let $V$ be an étale neighbourhood of a geometric point $\bar x$ and $W$ an open of $V$ which
contains the image of $\bar x$. The value at $\bar x$ of the germ of a function $a$ on $W$ is the
pullback of $a$ to $\bar x$. -/
theorem geometricEval_chartLocalRingToEtaleLocalRing_germ
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x)
    (W : (chartScheme V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hle : (⊤ : ((BigFppfOver.toScheme B S hS).obj x.val.siteObject).Opens) ≤
      (BigFppfOver.toScheme B S hS).map V.point ⁻¹ᵁ W)
    (a : Γ(chartScheme V.chart, W)) :
    geometricEval B S hS X x
        (chartLocalRingToEtaleLocalRing B S hS X hX V
          ((chartScheme V.chart).presheaf.germ W (chartPoint B S hS X V) hw a)) =
      (Scheme.ΓSpecIso (CommRingCat.of x.val.carrier)).hom.hom
        ((((BigFppfOver.toScheme B S hS).map V.point).appLE W ⊤ hle).hom a) := by
  refine (congrArg (geometricEval B S hS X x)
    (chartLocalRingToEtaleLocalRing_germ_open B S hS hX V W hw a)).trans ?_
  refine (geometricEval_etaleLocalRingGerm B S hS X x
    (chartOpenNeighborhood B S hS V W hw)
    (show (structurePresheaf B S hS X).obj
      (op (chartOpenNeighborhood B S hS V W hw).chart) from W.topIso.inv a)).trans ?_
  change (Scheme.ΓSpecIso (CommRingCat.of x.val.carrier)).hom.hom
      ((Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        (chartOpenNeighborhood B S hS V W hw).point).op).hom (W.topIso.inv a)) = _
  refine congrArg (Scheme.ΓSpecIso (CommRingCat.of x.val.carrier)).hom.hom ?_
  exact Γ_map_topIso_inv_apply W _ _ (chartOpenLift_comp B S hS V W hw) hle a

end Space

end AlgebraicGeometry
