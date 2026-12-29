/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/StrictHenselizationImpurity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.RelativelyPureModules
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.SpecStalkAffineNhdsSystem
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationBoundedIndex
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationConeBase

/-!
# An impurity over the strict henselization descends to an étale neighbourhood

In Situation 0CV6, let `a : V ⟶ Y` be an étale chart of the target, `v̄` a geometric point of `V`
and `Y^{sh} = Spec 𝒪_{V, v̄}^{sh}` the strict henselization, realized as a test scheme `T` of the
site together with its canonical morphism to `V`. An impurity of `F` above `y` with test scheme
`T` over `Y` gives an impurity whose structure morphism is étale, and hence one whose structure
morphism is quasi-finite at its specialized point. This is the implication (1) ⟹ (3) of
Stacks 0CVB, and with (3) ⟹ (4) its implication (1) ⟹ (4).

## Implementation notes

The source writes `Y^{sh} = lim V` over the affine étale neighbourhoods of `ȳ` and applies
Stacks 0CV9. Inside the size-bounded site the limit-descent route needs a cardinality clause,
`AlgebraicGeometry.Space.SiteLimitBound`. The source's own bookkeeping, by the cofinality of the
cutoff, is not available for this system, and its transition morphisms are not monomorphisms.
What it does satisfy is the third package of that clause: the bounded family
`AlgebraicGeometry.EtaleNeighborhoodBounded` of the module
`SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationBoundedIndex`
has fewer members than the cutoff, its morphism types and its stages are bounded by one cardinal
below the cutoff, and it is initial among the étale neighbourhoods, so the strict henselization
is still its limit.

The realization of `Y^{sh}` is given as in the statement of Stacks 0CVB: a test scheme `T`,
a morphism `ψ : T ⟶ V` of the site, and an isomorphism of the scheme underlying `T` with
`AlgebraicGeometry.strictHenselization` under which `ψ` is
`AlgebraicGeometry.strictHenselizationToBase`. The field of the geometric point is asked to be
small for the site, as it is for the geometric point a geometric point of `Y` induces on a chart.

## References

* [Stacks Project, Tag 0CVB](https://stacks.math.columbia.edu/tag/0CVB)
* [Stacks Project, Tag 0CV9](https://stacks.math.columbia.edu/tag/0CV9)
* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For a strong prelimit cardinal `κ > ℵ₀`, a power of two cardinals below `κ` is below `κ`. -/
theorem power_lt_of_isStrongPrelimit {κ a b : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hsl : κ.IsStrongPrelimit) (ha : a < κ) (hb : b < κ) : a ^ b < κ :=
  calc a ^ b ≤ (2 ^ a) ^ b := Cardinal.power_le_power_right (Cardinal.cantor a).le
    _ = 2 ^ (a * b) := Cardinal.power_mul.symm
    _ < κ := hsl (Cardinal.mul_lt_of_lt hκ.le ha hb)

section System

variable (V : BigFppfOver B S hS) (E : BigEtaleSite.{u})
  (hV : E.Contains ((BigFppfOver.toScheme B S hS).obj V))
  (v : _root_.AlgebraicGeometry.GeometricPoint ((BigFppfOver.toScheme B S hS).obj V))
  {R : CommRingCat.{u}} (ι₀ : Spec R ⟶ (BigFppfOver.toScheme B S hS).obj V)
  [_root_.AlgebraicGeometry.IsOpenImmersion ι₀]

/-- The diagram of schemes of the bounded family of affine étale neighbourhoods of `v`. -/
abbrev shSchemeDiagram : EtaleNeighborhoodBounded E hV v ι₀ ⥤ Scheme.{u} :=
  etaleNeighborhoodBoundedFunctor E hV v ι₀ ⋙ etaleNeighborhoodDiagram E _ hV v

end System

/-- Every geometric point of a scheme factors through an affine open. -/
theorem exists_affine_open_geometricPoint {X : Scheme.{u}}
    (v : _root_.AlgebraicGeometry.GeometricPoint X) :
    ∃ (R : CommRingCat.{u}) (ι₀ : Spec R ⟶ X) (_ : _root_.AlgebraicGeometry.IsOpenImmersion ι₀)
      (s₀ : v.source ⟶ Spec R), s₀ ≫ ι₀ = v.hom := by
  obtain ⟨R, ι₀, hι₀, hmem, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := v.hom (default : v.source)) (U := ⊤) trivial
  have hrange : Set.range v.hom ⊆ Set.range ι₀ := by
    rintro _ ⟨b, rfl⟩
    rwa [Subsingleton.elim b default]
  exact ⟨R, ι₀, hι₀, IsOpenImmersion.lift ι₀ v.hom hrange, IsOpenImmersion.lift_fac _ _ _⟩

/-- The ring of an affine open of an object of the site is below the cutoff. -/
private theorem max_aleph0_mk_lt_cutoff (V : BigFppfOver B S hS) {R : CommRingCat.{u}}
    (ι₀ : Spec R ⟶ (BigFppfOver.toScheme B S hS).obj V)
    [_root_.AlgebraicGeometry.IsOpenImmersion ι₀] : max ℵ₀ #R < B.cutoff := by
  have hRle : max ℵ₀ #R ≤ ((BigFppfOver.toScheme B S hS).obj V).size := by
    rw [← Scheme.size_Spec]
    exact Scheme.size_le_of_isOpenImmersion ι₀
  exact hRle.trans_lt V.left.property

/-- **The bounded family of affine étale neighbourhoods of a geometric point of an object of the
site has fewer members than the cutoff**, provided the field of the point is small for the
site. -/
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
      (power_lt_of_isStrongPrelimit B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit hk hm))

/-- **The strict henselization of an object of the site at a geometric point lies in the site**,
provided the field of the point does: it is the limit of the bounded family of affine étale
neighbourhoods, which has fewer members than the cutoff, all of size at most that of the
object. -/
theorem contains_strictHenselization (V : BigFppfOver B S hS) (E : BigEtaleSite.{u})
    (hV : E.Contains ((BigFppfOver.toScheme B S hS).obj V))
    (v : _root_.AlgebraicGeometry.GeometricPoint ((BigFppfOver.toScheme B S hS).obj V))
    (hv : B.Contains (Spec (.of v.residueField))) :
    B.Contains (_root_.AlgebraicGeometry.strictHenselization E _ hV v) := by
  obtain ⟨R, ι₀, hι₀, s₀, hs₀⟩ := exists_affine_open_geometricPoint v
  have := isCofiltered_etaleNeighborhoodBounded E hV s₀ hs₀
  have hpt : (strictHenselizationBoundedCone E hV v ι₀).pt =
      _root_.AlgebraicGeometry.strictHenselization E _ hV v := rfl
  rw [BigFppfSite.Contains, ← hpt]
  exact Scheme.size_lt_of_isLimit_of_isAffine_of_size_le B.aleph0_lt_cutoff
    (shSchemeDiagram V E hV v ι₀)
    (fun j ↦ inferInstanceAs (IsAffine (Spec (boundedPresRing j.1.1))))
    (mk_etaleNeighborhoodBounded_lt V E hV v hv ι₀) V.left.property
    (fun j ↦ size_spec_boundedPresRing_le ι₀ j.1.1)
    (strictHenselizationBoundedConeIsLimit E hV s₀ hs₀)

end AlgebraicGeometry.Space

end
