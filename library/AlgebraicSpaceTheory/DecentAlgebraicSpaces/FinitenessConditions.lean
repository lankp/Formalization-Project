/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FinitenessConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Finiteness of the fibres of an étale chart above a point

Fix a scheme `S` and an algebraic space `X` over `S`, and let `x` be a point of `X`. The
fibre of an étale chart `φ : h_U ⟶ X` above `x` is the preimage of `x` under the induced
map on points. This file proves that finiteness of these fibres is detected by any one
jointly surjective family of étale charts: if some family of étale charts whose coproduct
map is locally surjective has finite fibres above `x`, then *every* étale chart from an
affine scheme has a finite fibre above `x`.

## Main results

The three facts about coverings that the proof turns on are stated separately, because the
same manoeuvre — pass to a cover, then pick the member through a given point — is wanted
wherever a condition at points of an algebraic space is checked on a chart:

* `AlgebraicGeometry.Space.exists_point_lift_of_sieve_mem`: a covering sieve has a member
  through which a given point of the underlying scheme factors.
* `AlgebraicGeometry.Space.exists_point_factor_of_cover`: the same for a covering family.
* `AlgebraicGeometry.Space.pullback_family_sieve_cover`: base changing a jointly locally
  surjective family along a representable map gives a covering family of the source.

## Implementation notes

An indexed family of charts is jointly surjective when the coproduct map of the represented
presheaves is locally surjective for the big fppf topology, which is how surjectivity of a
map onto an algebraic space is expressed throughout this development.

The implication from one family to all affine charts is local on the chart: an affine chart
is covered by the images of the fibre products of the chart with the members of the family,
each of which is covered by affine opens, and quasi-compactness of the affine chart cuts
the resulting cover down to a finite subfamily. The fibre over `x` of each piece is finite
because the piece maps to a member of the family with finite relative fibres, by
quasi-compactness and local quasi-finiteness of an étale morphism between affine schemes.

## References

* [Stacks Project, Tag 03JS](https://stacks.math.columbia.edu/tag/03JS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Set-level and site-level auxiliaries -/

section Site

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A covering sieve of an object of the big fppf category over `S` has a member through
which any given point of the underlying scheme factors. -/
theorem exists_point_lift_of_sieve_mem {T : BigFppfOver B S hS} {R : Sieve T}
    (hR : R ∈ BigFppfOver.topology B S hS T)
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    ∃ (V : BigFppfOver B S hS) (g : V ⟶ T) (z : (BigFppfOver.toScheme B S hS).obj V),
      R g ∧ (BigFppfOver.toScheme B S hS).map g z = y := by
  have hR' : Sieve.overEquiv T R ∈ B.topology T.left :=
    (GrothendieckTopology.mem_over_iff (J := B.topology) R).mp hR
  obtain ⟨E, hE, hER⟩ := exists_covering_refining_sieve B hR'
  let T₀ := (BigFppfOver.toScheme B S hS).obj T
  let C : Scheme.Cover Scheme.fppfPrecoverage T₀ := by
    have hfp : (E.map B.inclusion).presieve₀ ∈ Scheme.fppfPrecoverage T₀ := by
      have hEfp := B.isFppfCovering_of_isCovering hE
      simpa [IsFppfCovering, Scheme.fppfPrecoverage, PreZeroHypercover.presieve₀_map, T₀]
        using hEfp
    exact ⟨E.map B.inclusion, hfp⟩
  have hcover := (Scheme.presieve₀_mem_precoverage_iff C.toPreZeroHypercover).mp C.mem₀
  obtain ⟨i, z, hz⟩ := hcover.1 y
  let V : BigFppfOver B S hS := Over.mk (E.f i ≫ T.hom)
  let g : V ⟶ T := Over.homMk (E.f i) (by simp [V])
  have hg : R g := (Sieve.overEquiv_iff R (E.f i)).mp (hER _ _ ⟨i⟩)
  exact ⟨V, g, z, hg, hz⟩

/-- A covering family of an object of the big fppf category over `S` has a member through
which any given point of the underlying scheme factors. -/
theorem exists_point_factor_of_cover {T : BigFppfOver B S hS} {I : Type u}
    (V : I → BigFppfOver B S hS) (f : ∀ i, V i ⟶ T)
    (hcover : Sieve.ofArrows V f ∈ BigFppfOver.topology B S hS T)
    (y : (BigFppfOver.toScheme B S hS).obj T) :
    ∃ i z, (BigFppfOver.toScheme B S hS).map (f i) z = y := by
  obtain ⟨W, g, z, hg, hz⟩ := exists_point_lift_of_sieve_mem B S hS hcover y
  obtain ⟨i, k, hk⟩ := (Sieve.mem_ofArrows_iff V f g).mp hg
  refine ⟨i, (BigFppfOver.toScheme B S hS).map k z, ?_⟩
  change ((BigFppfOver.toScheme B S hS).map k ≫ (BigFppfOver.toScheme B S hS).map (f i)) z = y
  rw [← Functor.map_comp, hk.symm]
  exact hz

end Site

section Sieves

variable {C : Type (u + 1)} [Category.{u} C]

/-- A section of a coproduct of presheaves of types comes from one of the summands. -/
private theorem exists_summand_of_presheaf_sigma_section {I : Type u} [Small.{u} I]
    {F : I → Cᵒᵖ ⥤ Type u} (W : C) (s : (∐ F).obj (Opposite.op W)) :
    ∃ i t, (Sigma.ι F i).app (Opposite.op W) t = s := by
  classical
  let e := sigmaObjIso F (Opposite.op W) ≪≫
    CategoryTheory.Limits.Types.coproductIso (fun i => (F i).obj (Opposite.op W))
  let i := (e.hom s).1
  let t := (e.hom s).2
  have hz : e.hom s = ⟨i, t⟩ := Sigma.eta (e.hom s)
  refine ⟨i, t, ?_⟩
  have hι : e.hom ((Sigma.ι F i).app (Opposite.op W) t) = ⟨i, t⟩ := by
    change (((Sigma.ι F i).app (Opposite.op W) ≫ (sigmaObjIso F _).hom) ≫
      (CategoryTheory.Limits.Types.coproductIso _).hom) t = ⟨i, t⟩
    rw [ι_comp_sigmaObjIso_hom, CategoryTheory.Limits.Types.coproductIso_ι_comp_hom]
    rfl
  simpa using congrArg (fun z => e.inv z) (hι.trans hz.symm)

end Sieves

section Pullbacks

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Base changing a jointly locally surjective family of maps into `X` along a
representable map `a : h_U ⟶ X` gives a covering family of `U`. -/
theorem pullback_family_sieve_cover {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ X) {I : Type u} [Small.{u} I]
    (V : I → BigFppfOver B S hS) (b : ∀ i, yoneda.obj (V i) ⟶ X)
    (hlocal : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc b))
    (hrep : yoneda.relativelyRepresentable a) :
    Sieve.ofArrows (fun i => hrep.pullback (b i)) (fun i => hrep.fst' (b i)) ∈
      BigFppfOver.topology B S hS U := by
  classical
  let C := BigFppfOver B S hS
  let J := BigFppfOver.topology B S hS
  let F : I → Cᵒᵖ ⥤ Type u := fun i => yoneda.obj (V i)
  let f : (∐ F) ⟶ X := Sigma.desc b
  let s : X.obj (Opposite.op U) := a.app (Opposite.op U) (𝟙 U)
  have himage : Presheaf.imageSieve f s ∈ J U := by
    let := hlocal
    exact Presheaf.imageSieve_mem J f s
  apply J.superset_covering ?_ himage
  intro W g hg
  rw [Sieve.mem_ofArrows_iff]
  obtain ⟨t, ht⟩ := hg
  obtain ⟨i, ti, hti⟩ := exists_summand_of_presheaf_sigma_section (F := F) W t
  let m : W ⟶ V i := yoneda.preimage (yonedaEquiv.symm ti)
  have hvalue : (b i).app (Opposite.op W) ti = (a.app (Opposite.op W)) g := by
    rw [← hti] at ht
    change ((Sigma.ι F i ≫ f).app (Opposite.op W) ti) = _ at ht
    rw [Sigma.ι_comp_desc] at ht
    simpa [s] using ht.trans (NatTrans.naturality_apply a g.op (𝟙 U)).symm
  have hcompat : yoneda.map g ≫ a = yoneda.map m ≫ b i := by
    apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, m, yoneda.map_preimage,
      Equiv.apply_symm_apply] using hvalue.symm
  exact ⟨i, hrep.lift' g m hcompat, (hrep.lift'_fst g m hcompat).symm⟩

end Pullbacks

/-! ### Étale charts -/

/-- The class of morphisms of `BigFppfOver B S hS` whose underlying morphism of schemes is
étale is stable under base change. -/
instance etale_inverseImage_isStableUnderBaseChange (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  ⟨fun sq hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale.{u})
    (sq.map (BigFppfOver.toScheme B S hS)) hg⟩

end AlgebraicGeometry.Space

end
