/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/StrictHenselizationImpurity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationBoundedIndex

/-!
# The strict henselization of a scheme of the site lies in the site

Let `V` be a scheme in a big fppf site and `v` a geometric point of `V` whose residue field is small
for the site.  The strict henselization of `V` at `v` lies in the site, and a cofinal family of
affine étale neighbourhoods of `v` has fewer members than the cutoff of the site.

## Main results

* `AlgebraicGeometry.Space.mk_etaleNeighborhoodBounded_lt`: the family has fewer members than the
  cutoff.
* `AlgebraicGeometry.Space.contains_strictHenselization`: the strict henselization lies in the site.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04HX, 0CVB
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section System

variable (V : BigFppfOver B S hS) (E : BigEtaleSite.{u})
  (hV : E.Contains ((BigFppfOver.toScheme B S hS).obj V))
  (v : _root_.AlgebraicGeometry.GeometricPoint ((BigFppfOver.toScheme B S hS).obj V))
  {R : CommRingCat.{u}} (ι₀ : Spec R ⟶ (BigFppfOver.toScheme B S hS).obj V)
  [_root_.AlgebraicGeometry.IsOpenImmersion ι₀]

/-- The affine étale neighbourhoods of `v` in the bounded family, as a diagram of schemes. -/
abbrev boundedEtaleNeighborhoodDiagram : EtaleNeighborhoodBounded E hV v ι₀ ⥤ Scheme.{u} :=
  etaleNeighborhoodBoundedFunctor E hV v ι₀ ⋙ etaleNeighborhoodDiagram E _ hV v

end System

/-- A geometric point of a scheme factors through an affine open. -/
theorem _root_.AlgebraicGeometry.GeometricPoint.exists_isOpenImmersion_Spec_comp_eq {X : Scheme.{u}}
    (v : _root_.AlgebraicGeometry.GeometricPoint X) :
    ∃ (R : CommRingCat.{u}) (ι₀ : Spec R ⟶ X) (_ : _root_.AlgebraicGeometry.IsOpenImmersion ι₀)
      (s₀ : v.source ⟶ Spec R), s₀ ≫ ι₀ = v.hom := by
  obtain ⟨R, ι₀, hι₀, hmem, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := v.hom (default : v.source)) (U := ⊤) trivial
  have hrange : Set.range v.hom ⊆ Set.range ι₀ := by
    rintro _ ⟨b, rfl⟩
    rwa [Subsingleton.elim b default]
  exact ⟨R, ι₀, hι₀, IsOpenImmersion.lift ι₀ v.hom hrange, IsOpenImmersion.lift_fac _ _ _⟩

/-- For an affine open `Spec R` of a scheme of the site, both `ℵ₀` and the cardinality of `R` are
smaller than the cutoff. -/
private theorem max_aleph0_mk_lt_cutoff (V : BigFppfOver B S hS) {R : CommRingCat.{u}}
    (ι₀ : Spec R ⟶ (BigFppfOver.toScheme B S hS).obj V)
    [_root_.AlgebraicGeometry.IsOpenImmersion ι₀] : max ℵ₀ #R < B.cutoff := by
  have hRle : max ℵ₀ #R ≤ ((BigFppfOver.toScheme B S hS).obj V).size := by
    rw [← Scheme.size_Spec]
    exact Scheme.size_le_of_isOpenImmersion ι₀
  exact hRle.trans_lt V.left.property

/-- Let `v` be a geometric point of a scheme `V` of the site whose residue field is small for the
site.  The bounded family of affine étale neighbourhoods of `v` has fewer members than the
cutoff. -/
theorem mk_etaleNeighborhoodBounded_lt (V : BigFppfOver B S hS) (E : BigEtaleSite.{u})
    (hV : E.Contains ((BigFppfOver.toScheme B S hS).obj V))
    (v : _root_.AlgebraicGeometry.GeometricPoint ((BigFppfOver.toScheme B S hS).obj V))
    (hv : B.Contains (Spec (.of v.residueField))) {R : CommRingCat.{u}}
    (ι₀ : Spec R ⟶ (BigFppfOver.toScheme B S hS).obj V)
    [_root_.AlgebraicGeometry.IsOpenImmersion ι₀] :
    #(EtaleNeighborhoodBounded E hV v ι₀) < B.cutoff := by
  have hm := max_aleph0_mk_lt_cutoff V ι₀
  have hk : #v.residueField < B.cutoff :=
    ((le_max_right _ _).trans (Scheme.size_Spec (.of v.residueField)).ge).trans_lt hv
  exact (mk_etaleNeighborhoodBoundedIndex_le v ι₀).trans_lt
    (Cardinal.mul_lt_of_lt B.aleph0_lt_cutoff.le (B.cutoff_isStrongPrelimit hm)
      (Cardinal.power_lt_of_isStrongPrelimit B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit hk hm))

/-- Let `v` be a geometric point of a scheme `V` of the site whose residue field is small for the
site.  The strict henselization of `V` at `v` lies in the site. -/
theorem contains_strictHenselization (V : BigFppfOver B S hS) (E : BigEtaleSite.{u})
    (hV : E.Contains ((BigFppfOver.toScheme B S hS).obj V))
    (v : _root_.AlgebraicGeometry.GeometricPoint ((BigFppfOver.toScheme B S hS).obj V))
    (hv : B.Contains (Spec (.of v.residueField))) :
    B.Contains (_root_.AlgebraicGeometry.strictHenselization E _ hV v) := by
  obtain ⟨R, ι₀, hι₀, s₀, hs₀⟩ := v.exists_isOpenImmersion_Spec_comp_eq
  have := isCofiltered_etaleNeighborhoodBounded E hV s₀ hs₀
  change (strictHenselizationBoundedCone E hV v ι₀).pt.size < B.cutoff
  exact Scheme.size_lt_of_isLimit_of_isAffine_of_le B.aleph0_lt_cutoff
    (boundedEtaleNeighborhoodDiagram V E hV v ι₀)
    (fun j ↦ inferInstanceAs (IsAffine (Spec (boundedPresRing j.1.1))))
    (mk_etaleNeighborhoodBounded_lt V E hV v hv ι₀) V.left.property
    (fun j ↦ size_spec_boundedPresRing_le ι₀ j.1.1)
    (strictHenselizationBoundedConeIsLimit E hV s₀ hs₀)

end AlgebraicGeometry.Space

end
