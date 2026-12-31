/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RefinedValuativeCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements, proofs and
docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RefinedValuativeCriterion.SiteObjectSpecMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageValuativePoint

/-!
# Valuation rings at the points of a flat chart

Let `h : U ⟶ X` be a quasi-compact morphism of algebraic spaces with dense image, and `c` a flat
morphism from the spectrum of a ring `P₀` to `X`.  Every point of `Spec P₀` is the image of the
closed point of a valuation ring whose generic point maps to `U` over `Spec P₀`.

## Main results

* `AlgebraicGeometry.Space.exists_lift_schemeTheoreticImage_of_denseRange`: a morphism from the
  spectrum of a field to `X` factors through the scheme-theoretic image of `h`.
* `AlgebraicGeometry.Space.exists_valuationRing_of_flat_chart_point`: the valuation ring.

## References

* [Stacks Project, Tag 089G](https://stacks.math.columbia.edu/tag/089G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {U X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {h : U ⟶ X}

/-- If the image of a quasi-compact morphism `h` is dense, then every morphism from the spectrum
of a field to the target factors through the scheme-theoretic image of `h`. -/
theorem exists_lift_schemeTheoreticImage_of_denseRange (hU : IsAlgebraicSpace B S hS U)
    (hX : IsAlgebraicSpace B S hS X) (hh : IsQuasiCompact B S hS h)
    (hdense : letI := pointTopology B S hS X; DenseRange (pointsMap B S hS U h))
    {K : Type u} [Field K] {hK : B.Contains (Spec (.of K))} {b : Spec (.of K) ⟶ S}
    (x : yoneda.obj (siteObject B S hS hK b) ⟶ X) :
    ∃ y, y ≫ (schemeTheoreticImageSubfunctor B S hS h).ι = x := by
  refine (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS hX
    (isAlgebraicSpace_yoneda B S hS _) _
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS h hX) ?_ x).2 ?_
  · refine (exists_atlas_iff_of_representable B S hS _ (fun T : Scheme.{u} ↦ IsReduced T) _
      (Iso.refl _)).2 ?_
    exact inferInstanceAs (IsReduced (Spec (.of K)))
  · rw [range_pointsMap_ι_schemeTheoreticImage_eq_closure_of_isQuasiCompact B S hS h hU hX hh]
    let := pointTopology B S hS X
    exact hdense.closure_range ▸ Set.subset_univ _

/-- A surjective homomorphism `ev` from a ring `P` to a field, and a homomorphism `s` from `P` to a
local ring `V` whose closed point has the same image as that of `ev`, induce a homomorphism from the
field to the residue field of `V`. -/
theorem exists_ringHom_residueField_of_closedPoint_eq {P V K : Type u} [CommRing P] [CommRing V]
    [IsLocalRing V] [Field K] {ev : P →+* K} (hev : Function.Surjective ev) {s : P →+* V}
    (h : PrimeSpectrum.comap s (closedPoint V) = PrimeSpectrum.comap ev (closedPoint K)) :
    ∃ φ : K →+* ResidueField V, φ.comp ev = (residue V).comp s := by
  have hker : RingHom.ker ev ≤ RingHom.ker ((residue V).comp s) := fun x hx ↦ by
    have hx' : x ∈ (PrimeSpectrum.comap ev (closedPoint K)).asIdeal := by
      change ev x ∈ maximalIdeal K
      rw [maximalIdeal_eq_bot]
      exact hx
    rw [← h] at hx'
    exact (residue_eq_zero_iff _).2 hx'
  exact ⟨ev.liftOfSurjective hev ⟨_, hker⟩, RingHom.liftOfSurjective_comp _ _ _⟩

variable {P₀ K₀ : Type u} [CommRing P₀] [Field K₀] {hP₀ : B.Contains (Spec (.of P₀))}
  {hK₀ : B.Contains (Spec (.of K₀))} {bP : Spec (.of P₀) ⟶ S} {bK : Spec (.of K₀) ⟶ S}

/-- Let `g` be a quasi-compact morphism from an algebraic space `F` to the spectrum of a ring
`P₀`, and `ev` a surjective homomorphism from `P₀` to a field `K₀`, whose point lies in the
scheme-theoretic image of `g`.  There is a valuation ring `V` with fraction field `L` which
receives `P₀`, whose closed point maps to the point given by `K₀`, and whose generic point maps to
`F` over `Spec P₀`. -/
theorem exists_valuationRing_of_mem_schemeTheoreticImage {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {g : F ⟶ yoneda.obj (siteObject B S hS hP₀ bP)}
    (hg : IsQuasiCompact B S hS g) {ev : P₀ →+* K₀} (hsurj : Function.Surjective ev)
    (hev : bK = Spec.map (CommRingCat.ofHom ev) ≫ bP)
    (hmem : siteObjectSpecMap ev hev ∈ (schemeTheoreticImageSubfunctor B S hS g).obj
      (op (siteObject B S hS hK₀ bK))) :
    ∃ (V L : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (_ : Field L)
      (_ : Algebra V L) (_ : IsFractionRing V L) (hL : B.Contains (Spec (.of L)))
      (bL : Spec (.of L) ⟶ S) (s : P₀ →+* V)
      (hs : bL = Spec.map (CommRingCat.ofHom ((algebraMap V L).comp s)) ≫ bP)
      (x : yoneda.obj (siteObject B S hS hL bL) ⟶ F) (φ : K₀ →+* ResidueField V),
      x ≫ g = yoneda.map (siteObjectSpecMap ((algebraMap V L).comp s) hs) ∧
      φ.comp ev = (residue V).comp s := by
  let J := schemeTheoreticImageSubfunctor B S hS g
  let p : FieldValuedPoint B S hS J.toFunctor :=
    { carrier := K₀, contained := hK₀, toBase := bK, value := ⟨siteObjectSpecMap ev hev, hmem⟩ }
  obtain ⟨q, w, hw, hwp⟩ := exists_valuativeSquare_toSchemeTheoreticImage B S hS g hF
    (isAlgebraicSpace_yoneda B S hS _) hg (p.class B S hS _)
  obtain ⟨m, hm⟩ := yoneda.map_surjective (q.special ≫ J.ι)
  obtain ⟨s, hs, rfl⟩ := exists_eq_siteObjectSpecMap m
  have hpt : Spec.map (CommRingCat.ofHom s) (closedPoint q.R) =
      Spec.map (CommRingCat.ofHom ev) (closedPoint K₀) := by
    have h₁ := pointsToScheme_pointsMap_yoneda B S hS (siteObjectSpecMap (hA := hP₀) s hs) w
    rw [hw, hm, pointsMap_comp, Function.comp_apply, hwp] at h₁
    exact h₁.symm
  obtain ⟨φ, hφ⟩ := exists_ringHom_residueField_of_closedPoint_eq hsurj hpt
  refine ⟨q.R, q.K, _, inferInstance, inferInstance, _, _, inferInstance, q.field_mem, _, s,
    eq_specMap_comp rfl hs rfl, q.generic, φ, ?_, hφ⟩
  have hcomm : q.generic ≫ g = yoneda.map q.fracHom ≫ q.special ≫ J.ι :=
    (congrArg (q.generic ≫ ·) (toSchemeTheoreticImage_ι B S hS g).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ J.ι) q.comm').trans (Category.assoc _ _ _)))
  rw [hcomm, ← hm, ← yoneda.map_comp, q.fracHom_eq_siteObjectSpecMap, siteObjectSpecMap_comp]

/-- **A valuation ring at a point of a flat chart.**  Let `c : Spec P₀ ⟶ X` be flat, and let `ev`
be a surjective homomorphism from `P₀` to a field `K₀` such that the point of `X` given by `K₀`
lies in the scheme-theoretic image of the quasi-compact morphism `h`.  There is a valuation ring
`V` with fraction field `L` which receives `P₀`, whose closed point maps to the point of `Spec P₀`
given by `K₀`, and whose generic point maps to `U` over `Spec P₀`. -/
theorem exists_valuationRing_of_flat_chart_point (hU : IsAlgebraicSpace B S hS U)
    (hX : IsAlgebraicSpace B S hS X) (hh : IsQuasiCompact B S hS h)
    {c : yoneda.obj (siteObject B S hS hP₀ bP) ⟶ X} (hc : IsFlat B S hS c) {ev : P₀ →+* K₀}
    (hsurj : Function.Surjective ev) (hev : bK = Spec.map (CommRingCat.ofHom ev) ≫ bP)
    {y : yoneda.obj (siteObject B S hS hK₀ bK) ⟶
      (schemeTheoreticImageSubfunctor B S hS h).toFunctor}
    (hy : y ≫ (schemeTheoreticImageSubfunctor B S hS h).ι =
      yoneda.map (siteObjectSpecMap ev hev) ≫ c) :
    ∃ (V L : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (_ : Field L)
      (_ : Algebra V L) (_ : IsFractionRing V L) (hL : B.Contains (Spec (.of L)))
      (bL : Spec (.of L) ⟶ S) (s : P₀ →+* V)
      (hs : bL = Spec.map (CommRingCat.ofHom ((algebraMap V L).comp s)) ≫ bP)
      (g : yoneda.obj (siteObject B S hS hL bL) ⟶ U) (φ : K₀ →+* ResidueField V),
      g ≫ h = yoneda.map (siteObjectSpecMap ((algebraMap V L).comp s) hs) ≫ c ∧
      φ.comp ev = (residue V).comp s := by
  have hT := isAlgebraicSpace_yoneda B S hS (siteObject B S hS hP₀ bP)
  let t := siteObjectSpecMap (hS := hS) (hA := hP₀) (hA' := hK₀) ev hev
  have hyt : c.app _ t = (y.app _ (𝟙 _)).1 :=
    ((congrArg (fun k ↦ k.app _ (𝟙 _)) hy).trans (congrArg (c.app _) (Category.id_comp t))).symm
  obtain ⟨V, L, _, _, _, _, _, _, hL, bL, s, hs, x, φ, hx, hφ⟩ :=
    exists_valuationRing_of_mem_schemeTheoreticImage (isAlgebraicSpace_pullback B S hS h c hU hT hX)
      (isQuasiCompact_of_isPullback B S hS (IsPullback.of_hasPullback h c) hh) hsurj hev (by
        rw [schemeTheoreticImageSubfunctor_pullback_snd_of_isFlat_of_isQuasiCompact' B S hS c h
          hT hX hU hc hh]
        exact (congrArg (· ∈ (schemeTheoreticImageSubfunctor B S hS h).obj _) hyt).mpr
          (y.app _ (𝟙 _)).2)
  refine ⟨V, L, _, inferInstance, inferInstance, _, _, inferInstance, hL, bL, s, hs,
    x ≫ pullback.fst h c, φ, ?_, hφ⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hx]

end AlgebraicGeometry.Space

end
