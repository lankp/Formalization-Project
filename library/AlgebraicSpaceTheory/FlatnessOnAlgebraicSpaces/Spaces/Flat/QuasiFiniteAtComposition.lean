/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/RelativelyPureModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono

/-!
# Composition of morphisms that are quasi-finite at a point

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms, where `Y` and `Z` are algebraic spaces.  If `f` is
quasi-finite at `x` and `g` is quasi-finite at the image of `x`, then `f ≫ g` is quasi-finite at
`x`.

## Main results

* `AlgebraicGeometry.Space.isQuasiFiniteAt_comp`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03XK, 03XN
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Let `k : U ⟶ Y` be locally quasi-finite and `V` an open subspace of `Y` on which `g : Y ⟶ Z` is
locally quasi-finite.  Then `k ≫ g` is locally quasi-finite on the inverse image of `V`. -/
private theorem isLocallyQuasiFinite_preimage_ι_comp (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) (k : U ⟶ Y) (g : Y ⟶ Z)
    {V : Subfunctor Y} (hV : IsOpenSubspace B S hS V) (hk : IsLocallyQuasiFinite B S hS k)
    (hg : IsLocallyQuasiFinite B S hS (V.ι ≫ g)) :
    IsLocallyQuasiFinite B S hS ((V.preimage k).ι ≫ k ≫ g) := by
  have hL := isOpenSubspace_preimage B S hS k V hY hU hV
  have hw : V.fromPreimage k ≫ V.ι = (V.preimage k).ι ≫ k := (Subfunctor.isPullback_preimage k V).w
  have hι : IsLocallyQuasiFinite B S hS (V.preimage k).ι :=
    isLocallyQuasiFinite_of_isImmersion B S hS _ (isImmersion_of_isOpenImmersion B S hS hL.2)
  have hp : IsLocallyQuasiFinite B S hS (V.fromPreimage k) := by
    refine isLocallyQuasiFinite_of_comp B S hS hL.1 hV.1 hY _ V.ι ?_
    rw [hw]
    exact isLocallyQuasiFinite_comp B S hS hL.1 hU hY _ k hι hk
  rw [← Category.assoc, ← hw, Category.assoc]
  exact isLocallyQuasiFinite_comp B S hS hL.1 hV.1 hZ _ _ hp hg

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms, where `Y` and `Z` are algebraic spaces.  If `f` is
quasi-finite at `x` and `g` is quasi-finite at the image of `x`, then `f ≫ g` is quasi-finite at
`x`. -/
theorem isQuasiFiniteAt_comp (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : points B S hS X)
    (hf : IsQuasiFiniteAt B S hS f x)
    (hg : IsQuasiFiniteAt B S hS g (pointsMap B S hS X f x)) :
    IsQuasiFiniteAt B S hS (f ≫ g) x := by
  obtain ⟨U, hU, x', hx', hUf⟩ := hf
  obtain ⟨V, hV, y', hy', hVg⟩ := hg
  let L : Subfunctor U.toFunctor := V.preimage (U.ι ≫ f)
  have hL : IsOpenSubspace B S hS L := isOpenSubspace_preimage B S hS (U.ι ≫ f) V hY hU.1 hV
  obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS
    (Subfunctor.isPullback_preimage (U.ι ≫ f) V)
    y' x' (by rw [hy', pointsMap_comp, Function.comp_apply, hx'])
  let W : Subfunctor X := Subfunctor.range (L.ι ≫ U.ι)
  have hW : IsOpenSubspace B S hS W :=
    isOpenSubspace_subfunctorRange B S hS hL.1 (isOpenImmersion_comp B S hS L.ι U.ι hL.2 hU.2)
  obtain ⟨z, hz⟩ : x ∈ Set.range (pointsMap B S hS W.toFunctor W.ι) := by
    rw [range_pointsMap_ι_range]
    exact ⟨w, by rw [pointsMap_comp, Function.comp_apply, hw, hx']⟩
  have : Mono (L.ι ≫ U.ι) := mono_comp _ _
  let e : L.toFunctor ≅ W.toFunctor := asIso (Subfunctor.toRange (L.ι ≫ U.ι))
  have he : e.hom ≫ W.ι = L.ι ≫ U.ι := Subfunctor.toRange_ι (L.ι ≫ U.ι)
  refine ⟨W, hW, z, hz, ?_⟩
  have hι : W.ι ≫ f ≫ g = e.inv ≫ L.ι ≫ (U.ι ≫ f) ≫ g := by
    rw [Iso.eq_inv_comp, ← Category.assoc, he]
    simp only [Category.assoc]
  rw [hι]
  exact isLocallyQuasiFinite_comp B S hS hW.1 hL.1 hZ _ _
    (isLocallyQuasiFinite_of_isEtale' B S hS (isEtale_of_isIso B S hS e.inv))
    (isLocallyQuasiFinite_preimage_ι_comp B S hS hU.1 hY hZ (U.ι ≫ f) g hV hUf hVg)

end AlgebraicGeometry.Space

end
