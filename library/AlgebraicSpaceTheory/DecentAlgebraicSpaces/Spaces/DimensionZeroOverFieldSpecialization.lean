/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionZeroOverFieldSpecialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartGeneralizations
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverField
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpecializationTranscendenceDegree
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.MorphismsOfSchemes.FiniteType.UniversallyCatenary

/-!
# Algebraic spaces over a field without specializations

Let `X` be an algebraic space locally of finite type over a field.  If `|X|` has no nontrivial
specializations, for instance if it is discrete, then `dim X ≤ 0`.

## Main results

* `topologicalKrullDim_le_zero_of_specializes_imp_eq`: a sober space without nontrivial
  specializations has Krull dimension at most `0`.
* `AlgebraicGeometry.eq_of_specializes_of_trdeg_eq`: a specialization in a scheme locally of
  finite type over a field is trivial if the residue fields have the same transcendence degree.
* `AlgebraicGeometry.Space.dimension_le_zero_of_specializes_imp_eq`: the statement above.
* `AlgebraicGeometry.Space.dimension_le_zero_of_discreteTopology_points`: the discrete case
  (Stacks 0ACA, (2) implies (4)).

## References

* [Stacks Project, Tag 04NM](https://stacks.math.columbia.edu/tag/04NM)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 0ACA](https://stacks.math.columbia.edu/tag/0ACA)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-- A sober space without nontrivial specializations has Krull dimension at most `0`. -/
theorem topologicalKrullDim_le_zero_of_specializes_imp_eq {T : Type*} [TopologicalSpace T]
    [QuasiSober T] (h : ∀ a b : T, a ⤳ b → a = b) : topologicalKrullDim T ≤ 0 := by
  rw [topologicalKrullDim, Order.krullDim_nonpos_iff_forall_isMax]
  intro Z Y hZY
  have hz : IsGenericPoint Z.2.genericPoint Z.1 := Z.2.isGenericPoint_genericPoint Z.3
  have hy : IsGenericPoint Y.2.genericPoint Y.1 := Y.2.isGenericPoint_genericPoint Y.3
  have hcar : Y.carrier = Z.carrier := by
    rw [← hy.def, ← hz.def, h _ _ (hy.specializes (hZY hz.mem))]
  exact (IrreducibleCloseds.ext hcar).le

namespace AlgebraicGeometry

/-- Let `W` be a scheme locally of finite type over a field and `u ⤳ u'` a specialization in
`W`.  If the residue fields of `u` and `u'` have the same transcendence degree, then `u = u'`. -/
theorem eq_of_specializes_of_trdeg_eq {κ : Type u} [Field κ] {W : Scheme.{u}}
    (q : W ⟶ Spec (CommRingCat.of κ)) (hq : LocallyOfFiniteType q) {u u' : W} (huu : u ⤳ u')
    (hdeg :
      letI := (q.residueFieldMap u).hom.toAlgebra
      letI := (q.residueFieldMap u').hom.toAlgebra
      Cardinal.toENat (Algebra.trdeg ((Spec (CommRingCat.of κ)).residueField (q u))
          (W.residueField u)) =
        Cardinal.toENat (Algebra.trdeg ((Spec (CommRingCat.of κ)).residueField (q u'))
          (W.residueField u'))) :
    u = u' := by
  by_contra hne
  have := hq
  exact absurd hdeg (ne_of_gt (lt_trdeg_of_specialization_of_ne q huu hne _ _
    (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom q u)
    (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom q u')))

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {k : BigFppfOver B S hS} {κ : Type u} [Field κ]

/-- Let `X` be an algebraic space locally of finite type over a field.  If `|X|` has no nontrivial
specializations, then no scheme étale over `X` has one: the transcendence degree of the residue
field of a point of the chart depends only on its image in `|X|` (Stacks 04NM). -/
private theorem eq_of_specializes_chart
    (hκ : B.Contains (Spec (CommRingCat.of κ))) (σ : Spec (CommRingCat.of κ) ⟶ S)
    (g : X ⟶ yoneda.obj (siteObject B S hS hκ σ)) (hg : IsLocallyOfFiniteType B S hS g)
    (hsp : ∀ x y : points B S hS X, x ⤳ y → x = y) (U : BigFppfOver B S hS)
    (a : yoneda.obj U ⟶ X)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    {u u' : (BigFppfOver.toScheme B S hS).obj U} (huu : u ⤳ u') : u = u' := by
  have := isMultiplicative_presheaf_etale B S hS
  have hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
        (𝟙 (yoneda.obj (siteObject B S hS hκ σ))) :=
    MorphismProperty.id_mem _ _
  have hcomm : yoneda.map (yoneda.preimage (a ≫ g)) ≫
      𝟙 (yoneda.obj (siteObject B S hS hκ σ)) = a ≫ g := by
    rw [Category.comp_id, yoneda.map_preimage]
  have hlft : LocallyOfFiniteType
      ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (a ≫ g))) :=
    hg U (siteObject B S hS hκ σ) a (𝟙 _) (yoneda.preimage (a ≫ g)) ha hb hcomm
  have key : ∀ (w : (BigFppfOver.toScheme B S hS).obj U) (r : ℕ∞),
      HasTranscendenceDegreeAt B S hS g
          (pointsMap B S hS (yoneda.obj U) a ((pointsEquivScheme B S hS U).symm w)) r ↔
        let _ := (((BigFppfOver.toScheme B S hS).map
          (yoneda.preimage (a ≫ g))).residueFieldMap w).hom.toAlgebra
        Cardinal.toENat (Algebra.trdeg
            (((BigFppfOver.toScheme B S hS).obj (siteObject B S hS hκ σ)).residueField
              ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (a ≫ g)) w))
            (((BigFppfOver.toScheme B S hS).obj U).residueField w)) = r :=
    fun w r ↦ hasTranscendenceDegreeAt_pointsMap_iff B S hS r g U
      (siteObject B S hS hκ σ) a (𝟙 _) (yoneda.preimage (a ≫ g)) ha hb hcomm w
  have hcont : Continuous (fun w : (BigFppfOver.toScheme B S hS).obj U ↦
      pointsMap B S hS (yoneda.obj U) a ((pointsEquivScheme B S hS U).symm w)) :=
    (continuous_pointsMap B S hS a).comp (schemePointsHomeomorph B S hS U).symm.continuous
  have himg := hsp _ _ (huu.map hcont)
  exact eq_of_specializes_of_trdeg_eq
    ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (a ≫ g))) hlft huu
    ((key u _).mp (himg ▸ (key u' _).mpr rfl))

/-- Let `X` be an algebraic space locally of finite type over a field.  If `|X|` has no nontrivial
specializations, then `dim X ≤ 0`. -/
theorem dimension_le_zero_of_specializes_imp_eq (hX : IsAlgebraicSpace B S hS X)
    (hκ : B.Contains (Spec (CommRingCat.of κ))) (σ : Spec (CommRingCat.of κ) ⟶ S)
    (hk : k = siteObject B S hS hκ σ) (g : X ⟶ yoneda.obj k)
    (hg : IsLocallyOfFiniteType B S hS g)
    (hsp : ∀ x y : points B S hS X, x ⤳ y → x = y) :
    dimension B S hS X hX ≤ 0 := by
  subst hk
  refine iSup_le fun x ↦ ?_
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X hX x
  rw [dimensionAtPoint_eq_of_etale_chart B S hS X hX x U a ha p hp]
  refine le_trans ((topologicalKrullDimAt_isLeast _ _).2
    ⟨Set.univ, Set.mem_univ _, isOpen_univ, rfl⟩) (le_trans
      (topologicalKrullDim_subspace_le _ Set.univ) ?_)
  exact topologicalKrullDim_le_zero_of_specializes_imp_eq
    fun _ _ huu ↦ eq_of_specializes_chart B S hS hκ σ g hg hsp U a ha huu

/-- **Stacks 0ACA**, (2) implies (4).  Let `X` be an algebraic space locally of finite type over a
field.  If `|X|` is discrete, then `dim X ≤ 0`. -/
@[stacks 0ACA "(2) implies (4)"]
theorem dimension_le_zero_of_discreteTopology_points (hX : IsAlgebraicSpace B S hS X)
    (hκ : B.Contains (Spec (CommRingCat.of κ))) (σ : Spec (CommRingCat.of κ) ⟶ S)
    (hk : k = siteObject B S hS hκ σ) (g : X ⟶ yoneda.obj k)
    (hg : IsLocallyOfFiniteType B S hS g)
    (hdisc : DiscreteTopology (points B S hS X)) :
    dimension B S hS X hX ≤ 0 :=
  have := hdisc
  dimension_le_zero_of_specializes_imp_eq B S hS hX hκ σ hk g hg
    fun _ _ huu ↦ huu.eq

end Space

end AlgebraicGeometry

end
