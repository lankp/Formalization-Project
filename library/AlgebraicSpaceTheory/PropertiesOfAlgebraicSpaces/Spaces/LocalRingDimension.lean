/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LocalRingDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import SchemeTheory.Descent.Germs.EtaleStalkDimension

/-!
# The dimension of the local ring at a point of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.ChartPoint`: the point `u` of a chart lies over the point `x` of `F`.
* `AlgebraicGeometry.Space.HasChartLocalRingDimension`: an étale chart has a local ring of dimension
  `d` at a point over `x`.
* `AlgebraicGeometry.Space.AllChartsLocalRingDimension`: All étale charts have local rings of
  dimension `d` at the points over `x`.
* `AlgebraicGeometry.Space.localRingDimension`: the dimension of the local ring of `F` at `x`: that
  of an étale chart at a point over `x`.

## Main results

* `AlgebraicGeometry.GermOfScheme.isEtaleLocal_ringKrullDim_stalk_eq`: the property that the local
  ring has dimension `d` is étale-local.
* `AlgebraicGeometry.Space.chartPoint_pointsToScheme`: the point of the scheme of a point `y` of
  `yoneda.obj U` lies over the image of `y`.
* `AlgebraicGeometry.Space.hasChartLocalRingDimension_iff_allChartsLocalRingDimension`: One étale
  chart has a local ring of dimension `d` over `x` if and only if all have.
* `AlgebraicGeometry.Space.localRingDimension_eq_iff_hasChartLocalRingDimension`: the dimension of
  the local ring at `x` is `d` if and only if an étale chart has a local ring of dimension `d` over
  `x`.
* `AlgebraicGeometry.Space.localRingDimension_eq_of_chartPoint`: the dimension of the local ring at
  `x` is that of every étale chart at every point over `x`.

## References

* [Stacks Project, Tag 04NA](https://stacks.math.columbia.edu/tag/04NA)
* [Stacks Project, Tag 0BAM](https://stacks.math.columbia.edu/tag/0BAM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The property that the local ring has dimension `d` is étale-local. -/
theorem GermOfScheme.isEtaleLocal_ringKrullDim_stalk_eq (d : WithBot ℕ∞) :
    GermOfScheme.IsEtaleLocal fun X : GermOfScheme.{u} ↦
      ringKrullDim (X.scheme.presheaf.stalk X.point) = d := by
  intro X Y f hf
  obtain ⟨g, -, hg⟩ := hf
  have : Etale g.hom := hg
  have : Etale (Scheme.Opens.ι g.source) := inferInstance
  have h := (ringKrullDim_stalk_eq_of_etale (Scheme.Opens.ι g.source)
      ⟨X.point, g.mem_source⟩).symm.trans
    (ringKrullDim_stalk_eq_of_etale g.hom ⟨X.point, g.mem_source⟩)
  rw [show Scheme.Opens.ι g.source ⟨X.point, g.mem_source⟩ = X.point from rfl,
    g.map_point] at h
  change (ringKrullDim (Y.scheme.presheaf.stalk Y.point) = d) ↔
    (ringKrullDim (X.scheme.presheaf.stalk X.point) = d)
  rw [h]

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The point `u` of a chart lies over the point `x` of `F`. -/
def ChartPoint (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
    (u : (BigFppfOver.toScheme B S hS).obj U) (x : points B S hS F) : Prop :=
  ∃ p : FieldValuedPoint B S hS (yoneda.obj U),
    schemePoint B S hS U p = u ∧
      pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x

/-- The point of the scheme of a point `y` of `yoneda.obj U` lies over the image of `y`. -/
theorem chartPoint_pointsToScheme (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
    (y : points B S hS (yoneda.obj U)) :
    ChartPoint B S hS U a (pointsToScheme B S hS U y)
      (pointsMap B S hS (yoneda.obj U) a y) :=
  Quot.inductionOn y fun q ↦ ⟨q, rfl, rfl⟩

/-- An étale chart has a local ring of dimension `d` at a point over `x`. -/
abbrev HasChartLocalRingDimension (x : points B S hS F) (d : ℕ∞) : Prop :=
  ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
    (u : (BigFppfOver.toScheme B S hS).obj U),
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a ∧
    ChartPoint B S hS U a u x ∧
    ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) = (d : WithBot ℕ∞)

/-- All étale charts have local rings of dimension `d` at the points over `x`. -/
abbrev AllChartsLocalRingDimension (x : points B S hS F) (d : ℕ∞) : Prop :=
  ∀ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
    (u : (BigFppfOver.toScheme B S hS).obj U),
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a →
    ChartPoint B S hS U a u x →
    ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) = (d : WithBot ℕ∞)

/-- The property `HasChartLocalRingDimension` in terms of points with values in fields. -/
private theorem hasChartLocalRingDimension_iff_fieldChart (x : points B S hS F) (d : ℕ∞) :
    HasChartLocalRingDimension B S hS x d ↔
      ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) a ∧
        ∃ p : FieldValuedPoint B S hS (yoneda.obj U),
          pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x ∧
          ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk
            (schemePoint B S hS U p)) = (d : WithBot ℕ∞) := by
  constructor
  · rintro ⟨U, a, u, ha, ⟨p, rfl, hx⟩, hd⟩
    exact ⟨U, a, ha, p, hx, hd⟩
  · rintro ⟨U, a, ha, p, hx, hd⟩
    exact ⟨U, a, _, ha, ⟨p, rfl, hx⟩, hd⟩

/-- One étale chart has a local ring of dimension `d` over `x` if and only if all have. -/
@[stacks 0BAM "equivalence of étale-chart conditions"]
theorem hasChartLocalRingDimension_iff_allChartsLocalRingDimension
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) (d : ℕ∞) :
    HasChartLocalRingDimension B S hS x d ↔ AllChartsLocalRingDimension B S hS x d := by
  have hchart := forall_etale_chart_iff_exists_etale_chart B S hS F hF x
    (fun X : GermOfScheme.{u} ↦
      ringKrullDim (X.scheme.presheaf.stalk X.point) = (d : WithBot ℕ∞))
    (GermOfScheme.isEtaleLocal_ringKrullDim_stalk_eq (d : WithBot ℕ∞))
  rw [hasChartLocalRingDimension_iff_fieldChart]
  constructor
  · rintro h V b w hb ⟨q, rfl, hx⟩
    exact hchart.mpr h V b hb q hx
  · intro hall
    refine hchart.mp fun U a ha q hx ↦ hall U a _ ha ⟨q, rfl, hx⟩

/-- The dimension of a local ring of a scheme is not `⊥`. -/
private theorem exists_coe_eq_ringKrullDim_stalk (X : Scheme.{u}) (x : X) :
    ∃ d : ℕ∞, ringKrullDim (X.presheaf.stalk x) = (d : WithBot ℕ∞) := by
  have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) :=
    ringKrullDim_nonneg_of_nontrivial
  exact WithBot.ne_bot_iff_exists.mp
    (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (0 : ℕ∞)) hnonneg)) |>.imp fun _ h ↦ h.symm

/-- Every point has an étale chart with a local ring of some dimension over it. -/
private theorem exists_hasChartLocalRingDimension (hF : IsAlgebraicSpace B S hS F)
    (x : points B S hS F) : ∃ d : ℕ∞, HasChartLocalRingDimension B S hS x d := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS F hF x
  obtain ⟨d, hd⟩ := exists_coe_eq_ringKrullDim_stalk
    ((BigFppfOver.toScheme B S hS).obj U) (schemePoint B S hS U p)
  exact ⟨d, U, a, _, ha, ⟨p, rfl, hp⟩, hd⟩

/-- The dimension in `HasChartLocalRingDimension` is unique. -/
private theorem hasChartLocalRingDimension_unique (hF : IsAlgebraicSpace B S hS F)
    (x : points B S hS F) {d e : ℕ∞} (hd : HasChartLocalRingDimension B S hS x d)
    (he : HasChartLocalRingDimension B S hS x e) : d = e := by
  obtain ⟨U, a, u, ha, hu, hdim⟩ := he
  exact_mod_cast ((hasChartLocalRingDimension_iff_allChartsLocalRingDimension
    B S hS hF x d).mp hd U a u ha hu).symm.trans hdim

/-- The dimension of the local ring of `F` at `x`: that of an étale chart at a point over `x`. -/
@[stacks 04NA "dimension"]
noncomputable def localRingDimension (x : points B S hS F) : ℕ∞ :=
  sInf {d : ℕ∞ | HasChartLocalRingDimension B S hS x d}

/-- The dimension of the local ring at `x` is `d` if and only if an étale chart has a local ring of
dimension `d` over `x`. -/
@[stacks 04NA "characterization by étale charts"]
theorem localRingDimension_eq_iff_hasChartLocalRingDimension (hF : IsAlgebraicSpace B S hS F)
    (x : points B S hS F) (d : ℕ∞) :
    localRingDimension B S hS x = d ↔ HasChartLocalRingDimension B S hS x d := by
  obtain ⟨d₀, h₀⟩ := exists_hasChartLocalRingDimension B S hS hF x
  have hset : {e : ℕ∞ | HasChartLocalRingDimension B S hS x e} = {d₀} := by
    ext e
    exact ⟨fun he ↦ hasChartLocalRingDimension_unique B S hS hF x he h₀, fun he ↦ he ▸ h₀⟩
  rw [localRingDimension, hset, sInf_singleton]
  exact ⟨fun h ↦ h ▸ h₀, fun h ↦ (hasChartLocalRingDimension_unique B S hS hF x h h₀).symm⟩

/-- The dimension of the local ring at `x` is that of every étale chart at every point over `x`. -/
theorem localRingDimension_eq_of_chartPoint (hF : IsAlgebraicSpace B S hS F)
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a)
    (u : (BigFppfOver.toScheme B S hS).obj U) (x : points B S hS F)
    (hu : ChartPoint B S hS U a u x) :
    (localRingDimension B S hS x : WithBot ℕ∞) =
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) := by
  obtain ⟨d, hd⟩ := exists_coe_eq_ringKrullDim_stalk ((BigFppfOver.toScheme B S hS).obj U) u
  rw [hd]
  exact congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞))
    ((localRingDimension_eq_iff_hasChartLocalRingDimension B S hS hF x d).2
      ⟨U, a, u, ha, hu, hd⟩)

end Space

end AlgebraicGeometry

end
