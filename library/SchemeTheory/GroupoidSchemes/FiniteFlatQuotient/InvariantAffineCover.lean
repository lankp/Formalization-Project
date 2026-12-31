/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatQuotient/InvariantAffineCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantAffineOpen

/-!
# Invariant affine coverings of a finite locally free groupoid scheme

Let a groupoid scheme have finite locally free source and target maps.  Say that a point of its
object scheme *has affine orbit* when its orbit under the arrows is contained in an affine open.
Such a point has an invariant affine open neighborhood (Stacks 03JE), so the invariant affine
opens cover the locus of points with affine orbit.  They cover the whole object scheme as soon
as every nonempty closed subset contains a point with affine orbit.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.HasAffineOrbit`: the orbit of the point is contained in an
  affine open.
* `AlgebraicGeometry.GroupoidScheme.HasAffineOrbitInEveryClosed`: every nonempty closed subset
  of the object scheme contains a point with affine orbit.

## Main results

* `AlgebraicGeometry.GroupoidScheme.exists_invariantAffineOpen_iSup_eq_top`: under
  `HasAffineOrbitInEveryClosed` the object scheme is covered by invariant affine opens, one for
  each point with affine orbit.
* `AlgebraicGeometry.GroupoidScheme.hasAffineOrbitInEveryClosed_of_forall`: the condition holds
  when every point has affine orbit.

## References

* [Stacks Project, Tag 03JE](https://stacks.math.columbia.edu/tag/03JE)
* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}}

/-- A point of the object scheme of a groupoid scheme *has affine orbit* when the orbit of the
point under the arrows of the groupoid is contained in an affine open of the object scheme. -/
@[sga "3 V 4.1"]
def HasAffineOrbit (G : GroupoidScheme S) (x : G.objects.left) : Prop :=
  ∃ W : G.objects.left.Opens, IsAffineOpen W ∧
    ∀ r : G.arrows.left, G.source.left.base r = x → G.target.left.base r ∈ W

/-- The locus of points with affine orbit meets every nonempty closed subset of the object scheme.
It is the condition under which a finite locally free groupoid has a quotient scheme
([Stacks, Tag 07S6], (3)). -/
def HasAffineOrbitInEveryClosed (G : GroupoidScheme S) : Prop :=
  ∀ Z : Set G.objects.left, IsClosed Z → Z.Nonempty → ∃ x ∈ Z, HasAffineOrbit G x

/-- If every point of the object scheme has affine orbit, then every nonempty closed subset
contains such a point. -/
theorem hasAffineOrbitInEveryClosed_of_forall {G : GroupoidScheme S}
    (h : ∀ x : G.objects.left, HasAffineOrbit G x) : HasAffineOrbitInEveryClosed G :=
  fun _ _ ⟨x, hx⟩ ↦ ⟨x, hx, h x⟩

/-- **The covering by invariant affine opens.** Let a groupoid scheme have finite locally free
source and target maps and assume every nonempty closed subset of the object scheme contains a point
whose orbit lies in an affine open. Then the object scheme is covered by invariant affine opens, one
containing each point with affine orbit ([Stacks, Tag 07S6]). -/
@[sga "1 V 1.8" "partial"]
theorem exists_invariantAffineOpen_iSup_eq_top (G : GroupoidScheme S)
    [DCAG.Morphisms.IsFiniteLocallyFree G.source.left]
    [DCAG.Morphisms.IsFiniteLocallyFree G.target.left]
    (h3 : HasAffineOrbitInEveryClosed G) :
    ∃ V : {x : G.objects.left // HasAffineOrbit G x} → G.objects.left.Opens,
      (∀ i, IsAffineOpen (V i)) ∧ (∀ i, IsInvariantOpen G (V i)) ∧
        (∀ i, (i : G.objects.left) ∈ V i) ∧ ⨆ i, V i = ⊤ := by
  classical
  choose V hVinv hVaff hVmem using fun i : {x : G.objects.left // HasAffineOrbit G x} ↦
    exists_isInvariantOpen_isAffineOpen_mem G i.1 (i.2.imp fun _ hW ↦
      ⟨hW.1, Set.image_subset_iff.2 hW.2⟩)
  refine ⟨V, hVaff, hVinv, hVmem, ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ : ((⨆ i, V i : G.objects.left.Opens) : Set G.objects.left)ᶜ.Nonempty := by
    rwa [Set.nonempty_compl, ne_eq, Opens.coe_eq_univ]
  obtain ⟨y, hyZ, hy⟩ := h3 _ (isClosed_compl_iff.2 (⨆ i, V i).2) ⟨x, hx⟩
  exact hyZ (Opens.mem_iSup.2 ⟨⟨y, hy⟩, hVmem ⟨y, hy⟩⟩)

end AlgebraicGeometry.GroupoidScheme

end
