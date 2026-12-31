/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Fibres/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance

/-!
# The dimension of a fibre

The dimension of the fibre of a morphism of algebraic spaces over a point `y` of the target is the
least `d` such that the morphism has relative dimension at most `d` at every point over `y`; it is
`⊥` if there is none.

## References

* [Stacks Project, Tag 0D4M](https://stacks.math.columbia.edu/tag/0D4M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The local dimension of a scheme over a field is the local dimension of the fibre of its
structure morphism. -/
theorem topologicalKrullDimAt_fiber_eq_of_field {k : Type u} [Field k]
    {U : Scheme.{u}} (f : U ⟶ Spec (.of k)) (x : U) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = topologicalKrullDimAt U x := by
  have hs : f ⁻¹' {f x} = Set.univ := Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  let e : f.fiber (f x) ≃ₜ U :=
    (f.fiberHomeo (f x)).trans ((Homeomorph.setCongr hs).trans (Homeomorph.Set.univ U))
  have hp : e (f.asFiber x) = x := Scheme.Hom.fiberι_asFiber f x
  exact (topologicalKrullDimAt_eq_of_homeomorph e (f.asFiber x)).trans
    (congrArg (topologicalKrullDimAt U) hp)

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An isomorphism of presheaves on the big fppf site is étale. -/
theorem isEtale_of_iso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    IsEtale B S hS e.hom := by
  intro U φ hφ
  have : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.RespectsIso.inverseImage _ _
  exact ((MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))).arrow_mk_iso_iff
      (Arrow.isoMk (Iso.refl (yoneda.obj U)) e
        (Category.id_comp (φ ≫ e.hom)))).mp hφ

/-- Isomorphic algebraic spaces have the same dimension. -/
theorem dimension_eq_of_iso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) (e : F ≅ G) :
    dimension B S hS F hF = dimension B S hS G hG := by
  classical
  unfold dimension
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun y ↦ ?_)
  · rw [dimensionAtPoint_eq_of_isEtale B S hS hF hG e.hom (isEtale_of_iso B S hS e) x]
    exact le_iSup_of_le (pointsMap B S hS F e.hom x) le_rfl
  · rw [dimensionAtPoint_eq_of_isEtale B S hS hG hF e.inv (isEtale_of_iso B S hS e.symm) y]
    exact le_iSup_of_le (pointsMap B S hS G e.inv y) le_rfl

/-- The field-valued point of the spectrum of its field that a field-valued point `p` gives, with
the identity as its value. -/
noncomputable def fieldPointOfYoneda {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (p : FieldValuedPoint B S hS F) :
    FieldValuedPoint B S hS (yoneda.obj (p.siteObject B S hS F)) where
  carrier := p.carrier
  field := p.field
  contained := p.contained
  toBase := p.toBase
  value := 𝟙 (p.siteObject B S hS F)

/-- Let `f` be a morphism from an algebraic space `F` to the spectrum of a field. It has relative
dimension `d` at `x` if and only if `F` has dimension `d` at `x`. -/
theorem relativeDimensionAt_fieldTarget_iff_dimensionAtPoint
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : FieldValuedPoint B S hS G)
    (f : F ⟶ yoneda.obj (p.siteObject B S hS G))
    (x : points B S hS F) (d : ℕ∞) :
    HasRelativeDimensionAt d B S hS f x ↔
      dimensionAtPoint B S hS F hF x = (d : WithBot ℕ∞) := by
  let T := p.siteObject B S hS G
  have hiff := holdsOnEveryEtaleChartAtPoint_iff_some B S hS
    (@AlgebraicGeometry.HasFiberDimensionAt.{u} d)
    (AlgebraicGeometry.fiberDimensionAt_isEtaleLocalOnSourceAndTarget d) hF
    (isAlgebraicSpace_yoneda B S hS T) f x
  obtain ⟨U, a, ha, q, hq⟩ := exists_etale_chart_at_point B S hS F hF x
  let c : EtaleChartAtPoint B S hS f x :=
    { U := U
      V := T
      a := a
      b := 𝟙 (yoneda.obj T)
      h := yoneda.preimage (a ≫ f)
      a_etale := ha
      b_etale := presheaf_etale_id B S hS T
      comm := by simp
      representative := q
      point := IsLocalRing.closedPoint q.carrier
      maps_to := hq }
  have hdimOfChart :
      AlgebraicGeometry.HasFiberDimensionAt d
        (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h)
          (c.sourcePoint B S hS)) ↔
      dimensionAtPoint B S hS F hF x = (d : WithBot ℕ∞) := by
    rw [AlgebraicGeometry.hasFiberDimensionAt_ofSchemeHom_iff,
      AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_field]
    exact (dimensionAtPoint_eq_of_etale_chart B S hS F hF x c.U c.a c.a_etale
      c.representative c.maps_to).symm ▸ Iff.rfl
  exact ⟨fun hall ↦ hdimOfChart.mp (hall c), fun hdim ↦ hiff.mpr ⟨c, hdimOfChart.mpr hdim⟩⟩

/-- The dimension of an algebraic space at a point is not `⊥`. -/
theorem dimensionAtPoint_ne_bot (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) :
    dimensionAtPoint B S hS F hF x ≠ ⊥ := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS F hF x
  rw [dimensionAtPoint_eq_of_etale_chart B S hS F hF x U a ha p hp]
  exact topologicalKrullDimAt_ne_bot
    (X := ↥((BigFppfOver.toScheme B S hS).obj U)) (schemePoint B S hS U p)

/-- The dimension of the fibre of a morphism `f` of presheaves over a point `y`: the least `d` such
that `f` has relative dimension at most `d` at every point over `y`. -/
noncomputable def fiberDimension {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (y : points B S hS Y) : WithBot ℕ∞ :=
  sInf {d : WithBot ℕ∞ | ∀ x : points B S hS X, pointsMap B S hS X f x = y →
    ∃ e : ℕ∞, HasRelativeDimensionAt e B S hS f x ∧ (e : WithBot ℕ∞) ≤ d}

end Space

end AlgebraicGeometry

end
