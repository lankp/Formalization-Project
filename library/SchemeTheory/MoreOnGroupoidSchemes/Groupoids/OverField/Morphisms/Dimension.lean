/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/OverField/Morphisms/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.MoreOnGroupoidSchemes.Groupoids.FieldExtensionFiber
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.Components

/-!
# The dimension of a groupoid scheme over a field

Let `(U, R, s, t, c)` be a groupoid scheme with `U = Spec k` for a field `k`, and `s` and `t`
locally of finite type.

## Main results

* `AlgebraicGeometry.GroupoidScheme.topologicalKrullDim_arrows_eq_topologicalKrullDimAt`: `dim(R)`
  is the local dimension of `R` at every point.
* `AlgebraicGeometry.GroupoidScheme.equidimensional_arrows`: `R` is equidimensional.

## References

* [Stacks Project, Tag 04LU](https://stacks.math.columbia.edu/tag/04LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- Over a scheme with one point, the local dimension of `X` at `x` is that of the fibre. -/
theorem topologicalKrullDimAt_eq_fiber_of_subsingleton {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Subsingleton Y] (x : X) :
    topologicalKrullDimAt X x =
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) := by
  have h : (f : X → Y) ⁻¹' {f x} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  let e := (f.fiberHomeo (f x)).trans ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ X))
  have he : e (f.asFiber x) = x := f.fiberι_asFiber x
  refine ((topologicalKrullDimAt_eq_of_homeomorph e (f.asFiber x)).trans ?_).symm
  exact congrArg (fun z ↦ topologicalKrullDimAt X z) he

/-- Base change along a morphism of schemes with one point preserves local dimensions. -/
theorem topologicalKrullDimAt_eq_of_isPullback_of_subsingleton {X' X S' S : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S} (hsq : IsPullback g' f' f g)
    [LocallyOfFiniteType f] [Subsingleton S] [Subsingleton S'] (x' : X') :
    topologicalKrullDimAt X (g' x') = topologicalKrullDimAt X' x' :=
  (topologicalKrullDimAt_eq_fiber_of_subsingleton f (g' x')).trans
    ((topologicalKrullDimAt_fiber_eq_of_isPullback hsq x').symm.trans
      (topologicalKrullDimAt_eq_fiber_of_subsingleton f' x').symm)

namespace GroupoidScheme

/-- Let `(U, R, s, t, c)` be a groupoid scheme with `U = Spec k` and `s` locally of finite type.
Then the local dimension of `R` is the same at all points. -/
private theorem topologicalKrullDimAt_arrows_eq {S : Scheme.{u}} (G : GroupoidScheme S) {k : Type u}
    [Field k] (e : G.objects.left ≅ Spec (.of k)) [LocallyOfFiniteType G.source.left]
    (r r' : G.arrows.left) :
    topologicalKrullDimAt G.arrows.left r = topologicalKrullDimAt G.arrows.left r' := by
  have hex := G.exists_fieldExtension_sourceFiber_iso_mapping_points k e r r'
  dsimp only at hex
  obtain ⟨k', _, α, β, r₁, r₂, φ, hφ, hr₁, hr₂⟩ := hex
  have h₁ := topologicalKrullDimAt_eq_of_isPullback_of_subsingleton
    (IsPullback.of_hasPullback (G.source.left ≫ e.hom)
      (Spec.map (CommRingCat.ofHom (@algebraMap k k' _ _ α)))) r₁
  have h₂ := topologicalKrullDimAt_eq_of_isPullback_of_subsingleton
    (IsPullback.of_hasPullback (G.source.left ≫ e.hom)
      (Spec.map (CommRingCat.ofHom (@algebraMap k k' _ _ β)))) r₂
  rw [← hr₁, ← hr₂, h₁, h₂]
  refine (topologicalKrullDimAt_eq_of_homeomorph
    (Scheme.homeoOfIso ((Over.forget (Spec (.of k'))).mapIso φ)) r₁).trans ?_
  exact congrArg (fun z ↦ topologicalKrullDimAt _ z) hφ

/-- Let `(U, R, s, t, c)` be a groupoid scheme with `U = Spec k` and `s` locally of finite
type. Then `dim(R)` is the local dimension of `R` at every point. -/
@[stacks 04LU "the dimension at every point"]
theorem topologicalKrullDim_arrows_eq_topologicalKrullDimAt {S : Scheme.{u}}
    (G : GroupoidScheme S) {k : Type u} [Field k] (e : G.objects.left ≅ Spec (.of k))
    [LocallyOfFiniteType G.source.left] (r : G.arrows.left) :
    topologicalKrullDim G.arrows.left = topologicalKrullDimAt G.arrows.left r := by
  have : Nonempty G.arrows.left := ⟨r⟩
  simp_rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt,
    topologicalKrullDimAt_arrows_eq G e _ r,
    iSup_const]

/-- Let `(U, R, s, t, c)` be a groupoid scheme with `U = Spec k` and `s` locally of finite
type. Then `R` is equidimensional. -/
@[stacks 04LU "equidimensional"]
theorem equidimensional_arrows {S : Scheme.{u}} (G : GroupoidScheme S) {k : Type u} [Field k]
    (e : G.objects.left ≅ Spec (.of k)) [LocallyOfFiniteType G.source.left] :
    Equidimensional G.arrows.left := by
  have dim (Z : Set G.arrows.left) (hZ : Z ∈ irreducibleComponents G.arrows.left) :
      topologicalKrullDim Z = topologicalKrullDimAt G.arrows.left hZ.1.genericPoint := by
    obtain ⟨C, hC, hmem, hdim⟩ :=
      exists_mem_irreducibleComponents_topologicalKrullDim_eq_topologicalKrullDimAt k
        G.arrows.left (G.source.left ≫ e.hom) hZ.1.genericPoint
    have hsub : Z ⊆ C :=
      ((hZ.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents Z hZ)).mem_closed_set_iff
          (isClosed_of_mem_irreducibleComponents C hC)).mp hmem
    exact (Set.Subset.antisymm hsub (hZ.2 hC.1 hsub)) ▸ hdim
  intro Z hZ W hW
  simpa only [dim Z hZ, dim W hW] using topologicalKrullDimAt_arrows_eq G e _ _

end GroupoidScheme

end AlgebraicGeometry
