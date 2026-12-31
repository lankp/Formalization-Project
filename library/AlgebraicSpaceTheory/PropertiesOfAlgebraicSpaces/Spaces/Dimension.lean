/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GermPropertyAtPoint
public import SchemeTheory.Descent.Germs.EtaleLocalDimension

/-!
# The dimension of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.dimensionAtPoint`: the dimension of `F` at a point: that of an étale
  chart at a point over it.
* `AlgebraicGeometry.Space.dimension`: the dimension of `F`: the supremum of the dimensions at its
  points.

## Main results

* `AlgebraicGeometry.Space.exists_etale_chart_at_point`: every point of an algebraic space has an
  étale chart with a point over it.
* `AlgebraicGeometry.Space.dimensionAtPoint_eq_of_etale_chart`: the dimension of `F` at a point is
  that of every étale chart at every point over it.

## References

* [Stacks Project, Tag 04N5](https://stacks.math.columbia.edu/tag/04N5)
* [Stacks Project, Tag 04N6](https://stacks.math.columbia.edu/tag/04N6)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- The dimension of `F` at a point: that of an étale chart at a point over it. -/
@[stacks 04N5 "dimension at a point"]
noncomputable def dimensionAtPoint (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_hF : IsAlgebraicSpace B S hS F)
    (x : points B S hS F) : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F),
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a ∧
    ∃ p : FieldValuedPoint B S hS (yoneda.obj U),
      pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x ∧
      topologicalKrullDimAt ((BigFppfOver.toScheme B S hS).obj U)
        (schemePoint B S hS U p) = d}

/-- Every point of an algebraic space has an étale chart with a point over it. -/
@[stacks 04N5 "existence of a chart at the point"]
theorem exists_etale_chart_at_point (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) :
    ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ F),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a ∧
      ∃ p : FieldValuedPoint B S hS (yoneda.obj U),
        pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x := by
  obtain ⟨U, a, hsurj, ha⟩ := hF.exists_atlas
  obtain ⟨q, hq⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U a).mp hsurj x
  obtain ⟨p, rfl⟩ := Quot.exists_rep q
  exact ⟨U, a, ha, p, hq⟩

/-- The dimension of `F` at a point is that of every étale chart at every point over it. -/
@[stacks 04N5 "independence of the étale chart"]
theorem dimensionAtPoint_eq_of_etale_chart (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) (U : BigFppfOver B S hS)
    (a : yoneda.obj U ⟶ F)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) a)
    (p : FieldValuedPoint B S hS (yoneda.obj U))
    (hp : pointsMap B S hS (yoneda.obj U) a (p.class B S hS (yoneda.obj U)) = x) :
    dimensionAtPoint B S hS F hF x =
      topologicalKrullDimAt ((BigFppfOver.toScheme B S hS).obj U)
        (schemePoint B S hS U p) := by
  let d := topologicalKrullDimAt ((BigFppfOver.toScheme B S hS).obj U)
    (schemePoint B S hS U p)
  let P : GermOfScheme.{u} → Prop := fun Z ↦ topologicalKrullDimAt Z.scheme Z.point = d
  have hP : GermOfScheme.IsEtaleLocal P := by
    rintro X Y f ⟨r, -, her⟩
    have : Etale r.hom := her
    let xU : r.source.toScheme := ⟨X.point, r.mem_source⟩
    have hUX := topologicalKrullDimAt_eq_of_etale (Scheme.Opens.ι r.source) xU
    have hUS := topologicalKrullDimAt_eq_of_etale r.hom xU
    rw [show (Scheme.Opens.ι r.source) xU = X.point by simp [xU, Scheme.Opens.ι_apply]] at hUX
    rw [r.map_point] at hUS
    change (topologicalKrullDimAt Y.scheme Y.point = d) ↔
      (topologicalKrullDimAt X.scheme X.point = d)
    rw [← hUS, ← hUX]
  have hall := (forall_etale_chart_iff_exists_etale_chart B S hS F hF x P hP).2
    ⟨U, a, ha, p, hp, rfl⟩
  rw [dimensionAtPoint]
  refine le_antisymm (sInf_le ⟨U, a, ha, p, hp, rfl⟩) (le_sInf ?_)
  rintro e ⟨V, b, hb, q, hq, rfl⟩
  exact (hall V b hb q hq).ge

/-- The dimension of `F`: the supremum of the dimensions at its points. -/
@[stacks 04N6]
noncomputable abbrev dimension (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) : WithBot ℕ∞ :=
  ⨆ x : points B S hS F, dimensionAtPoint B S hS F hF x

end AlgebraicGeometry.Space

end
