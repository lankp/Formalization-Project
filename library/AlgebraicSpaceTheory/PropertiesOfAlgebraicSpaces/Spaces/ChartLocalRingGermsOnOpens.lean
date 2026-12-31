/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartLocalRingGermsOnOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange

/-!
# Germs over opens of a chart and the étale local ring

Let $X$ be an algebraic space and let $V$ be a small étale neighbourhood of a geometric point $x̄$,
with chart $U$ and point $u ∈ U$. The canonical map $𝒪_{U,u} → 𝒪_{X,x̄}$ sends the germ at $u$ of a
function on an open $W ∋ u$ of $U$ to the germ of the same function at $x̄$.

## Main results

* `AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing_germ_open`: the statement above.
* `AlgebraicGeometry.Space.germ_stalkMap_openTop`: the stalk map of the inclusion of an open $W$
  sends the germ of a function on $W$ to its germ as a global function on $W$.

## References

* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

/-- The stalk map of the inclusion of an open $W$ of a scheme sends the germ of a function on $W$ to
its germ as a global function on the scheme $W$. -/
theorem germ_stalkMap_openTop (Z : Scheme.{u}) (W : Z.Opens) (p : W.toScheme)
    (a : Γ(Z, W)) :
    (W.ι.stalkMap p).hom (Z.presheaf.germ W p.1 p.2 a) =
      W.toScheme.presheaf.germ ⊤ p trivial (W.topIso.inv a) := by
  have hmap : (W.topIso.inv : Γ(Z, W) ⟶ Γ(W.toScheme, ⊤)) =
      Z.presheaf.map (homOfLE (le_of_eq W.ι_image_top)).op := rfl
  have h1 := Scheme.Opens.germ_stalkIso_inv W ⊤ p trivial
  rw [Scheme.Opens.stalkIso_inv W p] at h1
  have h3 := (ConcreteCategory.comp_apply
      (Z.presheaf.germ (W.ι ''ᵁ (⊤ : W.toScheme.Opens)) p.1 ⟨p, trivial, rfl⟩)
      (W.ι.stalkMap p) (W.topIso.inv a)).symm.trans
    (ConcreteCategory.congr_hom h1 (W.topIso.inv a))
  refine Eq.trans (congrArg _ ?_) h3
  rw [hmap]
  exact (ConcreteCategory.congr_hom
    (Z.presheaf.germ_res (homOfLE (le_of_eq W.ι_image_top)) p.1 ⟨p, trivial, rfl⟩) a).symm

/-- The statement of `AlgebraicGeometry.Space.germ_stalkMap_openTop` for a point of the ambient
scheme that equals the image of the point of the open. -/
theorem germ_stalkMap_openTop_of_eq (Z : Scheme.{u}) (W : Z.Opens) (p : W.toScheme)
    (y : Z) (hy : W.ι p = y) (hyW : y ∈ W) (a : Γ(Z, W)) :
    (W.ι.stalkMap p).hom (hy.symm ▸ Z.presheaf.germ W y hyW a) =
      W.toScheme.presheaf.germ ⊤ p trivial (W.topIso.inv a) := by
  subst y
  exact germ_stalkMap_openTop Z W p a

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- An open $W$ of a scheme $Y$ in a big étale site, as an object of the small étale site
of $Y$. -/
private def opensSmallEtale (E : BigEtaleSite.{u}) (Y : Scheme.{u}) (hY : E.Contains Y)
    (W : Y.Opens) : _root_.AlgebraicGeometry.SmallEtale E Y hY :=
  ⟨Over.mk (ObjectProperty.homMk W.ι :
      E.obj W.toScheme ((Scheme.size_coe_opens_le _ W).trans_lt hY) ⟶ E.obj Y hY),
    (inferInstance : Etale W.ι)⟩

/-- Let `g` be a geometric point of a scheme $Y$ that factors through an open $W$ of $Y$. The
canonical map from the local ring of $Y$ to its étale local ring sends the germ of a function on
$W$ to the class of the same function on the étale neighbourhood $W$. -/
private theorem structureSheafStalkFromLocalRing_germ_opens (E : BigEtaleSite.{u})
    (Y : Scheme.{u}) (hY : E.Contains Y) (g : _root_.AlgebraicGeometry.GeometricPoint Y)
    (W : Y.Opens) (pt : g.source ⟶ W.toScheme) (hpt : pt ≫ W.ι = g.hom)
    (hw : g.hom (closedPoint g.residueField) ∈ W) (a : Γ(Y, W)) :
    structureSheafStalkFromLocalRing E Y hY g
        (Y.presheaf.germ W (g.hom (closedPoint g.residueField)) hw a) =
      (colimit.ι ((Functor.Elements.π (geometricPointFiber E Y hY g)).op ⋙
          (_root_.AlgebraicGeometry.SmallEtale.structureSheaf E Y hY).obj)
        (op ((geometricPointFiber E Y hY g).elementsMk
          (opensSmallEtale E Y hY W) ⟨pt, hpt⟩))).hom (W.topIso.inv a) :=
  structureSheafStalkFromLocalRing_germ E Y hY g _ _ _
    (germ_stalkMap_openTop_of_eq Y W (pt (closedPoint g.residueField)) _
      ((Scheme.Hom.comp_apply pt W.ι _).symm.trans
        (congrArg (fun f : g.source ⟶ Y ↦ f (closedPoint g.residueField)) hpt)) hw a)

/-- The canonical map $𝒪_{U,u} → 𝒪_{X,x̄}$ sends the germ at $u$ of a regular function on an open $W
∋ u$ of the chart to the germ at $x̄$ of the same function on the small étale neighbourhood given by
$W$. -/
@[stacks 05VP "the comparison map on germs of functions on an open of the chart"]
theorem chartLocalRingToEtaleLocalRing_germ_open {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (chartScheme V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (a : Γ(chartScheme V.chart, W)) :
    chartLocalRingToEtaleLocalRing B S hS X hX V
        ((chartScheme V.chart).presheaf.germ W (chartPoint B S hS X V) hw a) =
      etaleLocalRingGerm B S hS X x (op (chartOpenNeighborhood B S hS V W hw))
        (W.topIso.inv a) := by
  let E := bigEtaleSiteOfFppfSite B
  have hV : E.Contains (neighborhoodChartScheme V) := V.chart.obj.left.left.property
  let g := chartGeometricPoint V
  let T := chartHenselizationTower B S hS X V
  let N := chartOpenNeighborhood B S hS V W hw
  let e := etaleLocalRingEquivChart hX V E hV
  let c := strictHenselizationEquivEtaleStalk E (chartScheme V.chart) hV g T
  apply e.val.injective
  refine Eq.trans ?_ (e.property.2 N (chartOpenNeighborhoodHom B S hS V W hw)
    (op ((geometricPointFiber E (chartScheme V.chart) hV g).elementsMk
      (opensSmallEtale E (chartScheme V.chart) hV W)
      ⟨(chartGeometricPoint N).hom, chartOpenLift_comp B S hS V W hw⟩))
    (W.topIso.inv a) rfl HEq.rfl HEq.rfl).symm
  refine Eq.trans ?_ (structureSheafStalkFromLocalRing_germ_opens E (chartScheme V.chart) hV g W
    (chartGeometricPoint N).hom (chartOpenLift_comp B S hS V W hw) hw a)
  change e.val ((c.val.trans e.val.symm)
    (algebraMap _ T.strictHenselization
      ((chartScheme V.chart).presheaf.germ W (chartPoint B S hS X V) hw a))) = _
  rw [RingEquiv.trans_apply, e.val.apply_symm_apply]
  exact c.property.1 _

/-- On sections over an open $W$ of the chart, the comparison of structure sheaves is the
identification of $Γ(U, W)$ with the global functions on the scheme $W$. -/
theorem chartRestrictionRingHom_app_apply {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (chartScheme V.chart).Opens)
    (a : Γ(chartScheme V.chart, W)) :
    ((chartRestrictionRingHom B S hS hX V.chart).app (op W)).hom a = W.topIso.inv a := rfl

/-- The statement of `AlgebraicGeometry.Space.chartLocalRingToEtaleLocalRing_germ_open` with the
function on the small étale neighbourhood written through
`AlgebraicGeometry.Space.chartRestrictionRingHom`. -/
@[stacks 05VP "the comparison map on germs, through the chart restriction of functions"]
theorem chartLocalRingToEtaleLocalRing_germ_open' {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (chartScheme V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (a : Γ(chartScheme V.chart, W)) :
    chartLocalRingToEtaleLocalRing B S hS X hX V
        ((chartScheme V.chart).presheaf.germ W (chartPoint B S hS X V) hw a) =
      etaleLocalRingGerm B S hS X x (op (chartOpenNeighborhood B S hS V W hw))
        (((chartRestrictionRingHom B S hS hX V.chart).app (op W)).hom a) :=
  chartLocalRingToEtaleLocalRing_germ_open B S hS hX V W hw a

end AlgebraicGeometry.Space

end
