/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeDimensionZeroLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionOpenness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionQuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# The locus of relative dimension zero

## Main definitions

* `AlgebraicGeometry.Space.relativeDimensionZeroLocus`: the locus in the source where the relative
  dimension is zero.

## Main results

* `AlgebraicGeometry.Space.isOpenSubspace_relativeDimensionZeroLocus`: the locus is an open
  subspace.
* `AlgebraicGeometry.Space.range_pointsMap_relativeDimensionZeroLocus`: its points.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_relativeDimensionZeroLocus`: the restriction to the
  locus is locally quasi-finite.

## References

* [Stacks Project, Tag 04NT](https://stacks.math.columbia.edu/tag/04NT)
* [Stacks Project, Tag 04NV](https://stacks.math.columbia.edu/tag/04NV)
* [Stacks Project, Tag 04NW](https://stacks.math.columbia.edu/tag/04NW)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {E F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `g` be étale. If `P` holds on every étale chart of `f`, then it holds on every étale chart
of `g ≫ f`. -/
theorem holdsOnEveryEtaleChart_etale_comp {P : MorphismProperty Scheme.{u}} (g : E ⟶ F)
    (f : F ⟶ G)
    (hg : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (hf : HoldsOnEveryEtaleChart B S hS P f) :
    HoldsOnEveryEtaleChart B S hS P (g ≫ f) := by
  intro U V a b h ha hb hcomm
  refine hf U V (a ≫ g) b h (MorphismProperty.comp_mem _ a g ha hg) hb ?_
  rw [hcomm, Category.assoc]

/-- Let `g` be étale. If `f` has relative dimension `d` at the image of `x`, then `g ≫ f` has
relative dimension `d` at `x`. -/
theorem hasRelativeDimensionAt_comp (d : ℕ∞) (g : E ⟶ F) (f : F ⟶ G)
    (hg : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    (x : points B S hS E)
    (hd : HasRelativeDimensionAt d B S hS f (pointsMap B S hS E g x)) :
    HasRelativeDimensionAt d B S hS (g ≫ f) x := by
  intro c
  refine hd { c with
    a := c.a ≫ g
    a_etale := MorphismProperty.comp_mem _ c.a g c.a_etale hg
    comm := by rw [c.comm, Category.assoc]
    maps_to := ?_ }
  rw [pointsMap_comp_apply, c.maps_to]

/-- The subfunctor of the source of `f` given by the points at which `f` has relative dimension
zero. -/
def relativeDimensionZeroLocus (f : F ⟶ G) : Subfunctor F :=
  openSubspaceOfPoints B S hS F {x | HasRelativeDimensionAt 0 B S hS f x}

/-- The relative dimension is zero if and only if it is at most zero. -/
private theorem setOf_hasRelativeDimensionAt_zero_eq (f : F ⟶ G) :
    {x : points B S hS F | HasRelativeDimensionAt 0 B S hS f x} =
      {x : points B S hS F |
        ∃ d : ℕ∞, d ≤ ((0 : ℕ) : ℕ∞) ∧ HasRelativeDimensionAt d B S hS f x} := by
  ext x
  simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero]
  exact ⟨fun hx ↦ ⟨0, rfl, hx⟩, fun ⟨d, hd, hx⟩ ↦ hd ▸ hx⟩

/-- **Stacks 04NW.** For a morphism locally of finite type the locus of relative dimension zero is
an open subspace of the source. -/
@[stacks 04NW "the canonical open subspace"]
theorem isOpenSubspace_relativeDimensionZeroLocus (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f) :
    IsOpenSubspace B S hS (relativeDimensionZeroLocus B S hS f) :=
  isOpenSubspace_openSubspaceOfPoints B S hS hF _ <| by
    rw [setOf_hasRelativeDimensionAt_zero_eq]
    exact isOpen_setOf_hasRelativeDimensionAt_le B S hS hF hG f hf 0

/-- The points of the locus are the points at which the relative dimension is zero. -/
theorem range_pointsMap_relativeDimensionZeroLocus (f : F ⟶ G) :
    Set.range (pointsMap B S hS (relativeDimensionZeroLocus B S hS f).toFunctor
        (relativeDimensionZeroLocus B S hS f).ι) =
      {x : points B S hS F | HasRelativeDimensionAt 0 B S hS f x} :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS _

/-- **Stacks 04NW.** A morphism locally of finite type is locally quasi-finite on the locus of
relative dimension zero. -/
@[stacks 04NW "local quasi-finiteness of the restriction"]
theorem isLocallyQuasiFinite_relativeDimensionZeroLocus (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyQuasiFinite B S hS ((relativeDimensionZeroLocus B S hS f).ι ≫ f) := by
  have hι : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (relativeDimensionZeroLocus B S hS f).ι :=
    presheaf_etale_of_isOpenImmersion B S hS
      (isOpenSubspace_relativeDimensionZeroLocus B S hS hF hG f hf).2
  refine (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS _
    (holdsOnEveryEtaleChart_etale_comp B S hS _ f hι hf)).mpr fun x ↦ ?_
  exact hasRelativeDimensionAt_comp B S hS 0 _ f hι x
    ((range_pointsMap_relativeDimensionZeroLocus B S hS f).subset (Set.mem_range_self x))

end AlgebraicGeometry.Space

end
