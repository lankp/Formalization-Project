/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/OpenSubspaceCoveringLimit.lean
StacksFrontier/AlgebraicGeometry/Spaces/Limits/OpenSubspaceCoveringLimitSiteSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; merged from the files above and
reduced to the declarations that this library needs; names, documentation, imports and proofs
revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendCoverings
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint

/-!
# A monotone family of open subspaces covering a limit is everything at one stage

Let `X` be the limit of a cofiltered system `D` of quasi-compact algebraic spaces over `S` with
affine transition morphisms. Let `K i ⊆ D i` be open subspaces such that the inverse image of `K i`
in `D j` is contained in `K j` whenever `j` maps to `i`. If every point of `X` lies in the inverse
image of some `K i`, then `K i` is the whole of `D i` for some `i`.

## Main results

* `AlgebraicGeometry.Space.exists_eq_top_of_covering_limit_of_siteContainsBaseChangeLimits`: let
  `X = limit D` be the limit of a cofiltered inverse system of quasi-compact algebraic spaces over
  `S` with affine transition morphisms, which satisfies the site convention, and suppose that `X` is
  an algebraic space. Let `K i` be open subspaces of the stages such that the inverse image of `K i`
  in `D j` lies in `K j` for every `f : j ⟶ i`. If every point of `X` lies in the inverse image of
  some `K i`, then `K i = ⊤` for some `i`.
* `AlgebraicGeometry.Space.eq_top_of_range_pointsMap_eq_univ`: an open subspace whose points are all
  the points of the ambient algebraic space is the whole space.

## References

* [Stacks Project, Tag 01Z4](https://stacks.math.columbia.edu/tag/01Z4)
* [Stacks Project, Tag 03IE](https://stacks.math.columbia.edu/tag/03IE)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of a subfunctor -/

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The points of a subfunctor are among the points of any larger subfunctor. -/
private theorem range_pointsMap_ι_subset {A₁ A₂ : Subfunctor F} (h : A₁ ≤ A₂) :
    Set.range (pointsMap B S hS A₁.toFunctor A₁.ι) ⊆
      Set.range (pointsMap B S hS A₂.toFunctor A₂.ι) := by
  rw [← Subfunctor.homOfLe_ι h, pointsMap_comp, Set.range_comp]
  exact Set.image_subset_range _ _

/-- An open subspace whose points are all the points of the ambient algebraic space is the whole
space. -/
theorem eq_top_of_range_pointsMap_eq_univ (hF : IsAlgebraicSpace B S hS F)
    (U : Subfunctor F) (hU : IsOpenSubspace B S hS U)
    (hpts : Set.range (pointsMap B S hS U.toFunctor U.ι) = Set.univ) : U = ⊤ := by
  obtain ⟨g, hg⟩ :=
    (factorsThrough_openSubspace_iff_points B S hS hF hF U hU (𝟙 F)).mpr (by
      rw [hpts]; exact Set.subset_univ _)
  refine top_unique fun T x _ ↦ ?_
  have hx : (g.app T x).val = x := congrArg (fun k ↦ k.app T x) hg
  rw [← hx]
  exact (g.app T x).property

/-! ### The covering statement -/

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Under the site convention, the limit of a cofiltered inverse system of quasi-compact algebraic
spaces over `S` with affine transition morphisms is quasi-compact if it is an algebraic space. -/
theorem isQuasiCompactSpace_limit_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hlim : IsAlgebraicSpace B S hS (limit D))
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hCompact : ∀ i, IsQuasiCompactSpace B S hS (D.obj i)) :
    IsQuasiCompactSpace B S hS (limit D) := by
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  have hqc : IsQuasiCompact B S hS (limit.π D i₀) :=
    isQuasiCompact_of_isAffineHom B S hS (limit.π D i₀) hlim (hD i₀)
      (isAffineHom_limitπ_of_siteContainsBaseChangeLimits B S hS D hconv hAffine i₀)
  exact isQuasiCompactSpace_of_iso B S hS
    (asIso (pullback.snd (𝟙 (D.obj i₀)) (limit.π D i₀)))
    (hqc (D.obj i₀) (hD i₀) (hCompact i₀) (𝟙 (D.obj i₀)))

/-- Let `X = limit D` be the limit of a cofiltered inverse system of quasi-compact algebraic spaces
over `S` with affine transition morphisms, which satisfies the site convention, and suppose that `X`
is an algebraic space. Let `K i` be open subspaces of the stages such that the inverse image of
`K i` in `D j` lies in `K j` for every `f : j ⟶ i`. If every point of `X` lies in the inverse image
of some `K i`, then `K i = ⊤` for some `i`. -/
theorem exists_eq_top_of_covering_limit_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hlim : IsAlgebraicSpace B S hS (limit D))
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hCompact : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
    (K : ∀ i, Subfunctor (D.obj i)) (hK : ∀ i, IsOpenSubspace B S hS (K i))
    (hmon : ∀ {i j : I} (f : j ⟶ i), (K i).preimage (D.map f) ≤ K j)
    (hpoint : ∀ x : points B S hS (limit D), ∃ i,
      pointsMap B S hS (limit D) (limit.π D i) x ∈
        Set.range (pointsMap B S hS (K i).toFunctor (K i).ι)) :
    ∃ i, K i = ⊤ := by
  classical
  have _ : Nonempty I := IsCofiltered.nonempty
  let R (i : I) : Set (points B S hS (D.obj i)) :=
    Set.range (pointsMap B S hS (K i).toFunctor (K i).ι)
  have hRopen (i : I) : IsOpen (R i) :=
    isOpen_range_pointsMap_of_isOpenImmersion B S hS (K i).ι (hK i).2
  have hpre {i j : I} (f : j ⟶ i) : pointsMap B S hS (D.obj j) (D.map f) ⁻¹' R i ⊆ R j := by
    rw [← range_pointsMap_preimage_ι]
    exact range_pointsMap_ι_subset_of_le B S hS (hmon f)
  let W (i : I) : Set (points B S hS (limit D)) :=
    pointsMap B S hS (limit D) (limit.π D i) ⁻¹' R i
  have hWopen (i : I) : IsOpen (W i) :=
    (hRopen i).preimage (continuous_pointsMap B S hS (limit.π D i))
  have hstep {i j : I} (f : j ⟶ i) : W i ⊆ W j := fun x hx ↦ hpre f (by
    rw [Set.mem_preimage, ← Function.comp_apply (f := pointsMap B S hS (D.obj j) (D.map f)),
      ← pointsMap_comp, limit.w]
    exact hx)
  have hdir : Directed (· ⊆ ·) W := fun i i' ↦
    ⟨IsCofiltered.min i i', hstep (IsCofiltered.minToLeft i i'),
      hstep (IsCofiltered.minToRight i i')⟩
  have _ : CompactSpace (points B S hS (limit D)) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS (limit D) hlim).mp
      (isQuasiCompactSpace_limit_of_siteContainsBaseChangeLimits B S hS D hconv hlim hD hAffine
        hCompact)
  obtain ⟨j, hj⟩ := isCompact_univ.elim_directed_cover W hWopen
    (fun x _ ↦ Set.mem_iUnion.mpr (hpoint x)) hdir
  obtain ⟨k, g, hk⟩ := exists_stage_preimage_eq_univ_of_siteContainsBaseChangeLimits B S hS D
    hconv hD hAffine hCompact j (V := R j) (hRopen j) (Set.univ_subset_iff.mp hj)
  exact ⟨k, eq_top_of_range_pointsMap_eq_univ B S hS (hD k) (K k) (hK k)
    (Set.univ_subset_iff.mp (hk ▸ hpre g))⟩

end AlgebraicGeometry.Space

end
