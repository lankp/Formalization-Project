/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactFieldRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.ConnectedNeighborhoods
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category

/-!
# Quasi-compact field-valued points

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_fieldMorphism_of_isFinite_pullback`: `Spec k ⟶ F` is
  quasi-compact if `V ×_F Spec k` is finite over `k` for every affine étale chart `V` of `F`.

## References

* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03KG](https://stacks.math.columbia.edu/tag/03KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A scheme which is finite and étale over a scheme with at most one point is a finite set. -/
private theorem finite_of_isFinite_of_etale_over_subsingleton {T T' : Scheme.{u}}
    (f : T ⟶ T') (hfin : _root_.AlgebraicGeometry.IsFinite f)
    (hetale : Etale f) (hsub : Subsingleton T') : Finite T := by
  have := (AlgebraicGeometry.locallyQuasiFinite_of_etale f).2
  rcases isEmpty_or_nonempty T with hE | hT
  · infer_instance
  · obtain ⟨t⟩ := hT
    have hfib := f.finite_preimage_singleton (f.base t)
    refine Set.finite_univ_iff.mp (hfib.subset fun z _ ↦ ?_)
    exact Subsingleton.elim (α := T') _ _

/-- **Stacks 03FX.** An algebraic space has an étale covering by affine schemes. -/
private theorem exists_isEtaleCovering_isAffine (hF : IsAlgebraicSpace B S hS F) :
    ∃ (J : Type u) (V : J → BigFppfOver B S hS) (ψ : ∀ j, yoneda.obj (V j) ⟶ F),
      (∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V j))) ∧
      (∀ j, (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (ψ j)) ∧
      IsEtaleCovering B S hS (fun j ↦ yoneda.obj (V j)) ψ := by
  obtain ⟨U, φ, J, V, j, e, hφ, -, haff, he, -, hj, -⟩ := hF.exists_affine_coproduct_atlas
  refine ⟨J, V, fun i ↦ yoneda.map (j i) ≫ φ, haff, hj, hF,
    fun i ↦ isAlgebraicSpace_yoneda B S hS (V i),
    fun i ↦ isEtale_of_presheaf_etale B S hS (hj i),
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_⟩
  obtain ⟨u, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF U φ).mp hφ x
  obtain ⟨i, y, rfl⟩ := exists_pointsMap_yonedaMap_eq_of_jointly_surjective B S hS j
    (isOpenImmersion_cover_disjoint_of_iso_sigma e he).2.1 u
  exact ⟨i, y, by rw [pointsMap_comp, Function.comp_apply]⟩

/-- A field-valued point `Spec k ⟶ F` of an algebraic space is quasi-compact if `V ×_F Spec k ⟶ Spec
k` is finite for every affine étale chart `V` of `F`. -/
theorem isQuasiCompact_fieldMorphism_of_isFinite_pullback
    (hF : IsAlgebraicSpace B S hS F) (p : FieldValuedPoint B S hS F)
    (hfin : ∀ (V : BigFppfOver B S hS), IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∀ (ψ : yoneda.obj V ⟶ F), (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf ψ →
        ∀ {W : BigFppfOver B S hS} (a : W ⟶ V) (g : W ⟶ p.siteObject),
          IsPullback (yoneda.map a) (yoneda.map g) ψ (fieldMorphism B S hS F p) →
          _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map g)) :
    IsQuasiCompact B S hS (fieldMorphism B S hS F p) := by
  obtain ⟨J, V, ψ, hV, hψ, hcov⟩ := exists_isEtaleCovering_isAffine B S hS hF
  refine isQuasiCompact_of_isEtaleCovering B S hS
    (isAlgebraicSpace_yoneda B S hS p.siteObject) hF _ hcov fun j ↦ ?_
  have sq := (hψ j).rep.isPullback' (fieldMorphism B S hS F p)
  have := finite_of_isFinite_of_etale_over_subsingleton _ (hfin (V j) (hV j) (ψ j) (hψ j) _ _ sq)
    ((hψ j).property_snd _) (subsingleton_toScheme_siteObject B S hS F p)
  have hqc : QuasiCompact ((BigFppfOver.toScheme B S hS).map
      ((hψ j).rep.fst' (fieldMorphism B S hS F p))) := by
    rw [quasiCompact_iff_forall_isAffineOpen]
    exact fun _ _ ↦ (Set.toFinite _).isCompact
  have : HasPullback (ψ j) (fieldMorphism B S hS F p) := sq.hasPullback
  refine isQuasiCompact_of_isIso_comp B S hS sq.isoPullback.hom ?_
  rw [sq.isoPullback_hom_fst]
  exact quasiCompact_schemeMap_isQuasiCompact B S hS _ hqc

end AlgebraicGeometry.Space

end
