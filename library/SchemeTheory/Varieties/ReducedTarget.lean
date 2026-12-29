/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LiftInvertible/ReducedTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.ClosedCoverGlue.Basic
public import SchemeTheory.Varieties.ClosedUnion
public import SchemeTheory.Varieties.ClosedLift.Basic

/-!
# Tag 09NY for a reduced ambient scheme

[Stacks, Tag 09NY](https://stacks.math.columbia.edu/tag/09NY) is proved here under the single
extra hypothesis that `X` is **reduced**, with no condition whatever on the closed subscheme
`Z`; in particular `Z` may contain some irreducible components of `X` and not others.

## The proof is a two-member closed cover

`DCAG.LiftInvertible.complementaryComponents` gives the union `Y` of the irreducible
components of `X` not contained in the image of `Z`, and
`DCAG.LiftInvertible.union_complementaryComponents` says `Z` and `Y` cover `X`
set-theoretically. So `X` is covered by **two** closed subschemes — `Z`, and the reduced
induced subscheme on `Y`, namely the subscheme of
`AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Y` — whose intersection is
`DCAG.LiftInvertible.discreteTopology_range_inter_complementaryClosed`, a finite discrete set
of closed points.

That is exactly the hypothesis of [Stacks, Tag 09NE], stated as
`DCAG.ClosedCoverGlue.exists_invertible_of_closed_cover_discrete_intersections`: invertible modules
on
the members of a finite closed cover of a **reduced** scheme, meeting pairwise in discrete
spaces, glue to an invertible module restricting to each. Feed it `L` on `Z` and the structure
sheaf on the reduced complement — the latter is invertible — and the member at `Z` of the
conclusion is Tag 09NY's conclusion, already in Tag 09NY's own
`RingedSpaceModuleAdjunction.modulePullback` spelling.

Reducedness of `X` is used by Tag 09NE and nowhere here. It is what makes the two-member cover
a cover *scheme*-theoretically and not merely set-theoretically; for a general `X` the
corresponding statement is about the scheme-theoretic union
`DCAG.LiftInvertible.closedUnionIdeal`, and
`DCAG.LiftInvertible.picPullbackSurjective_of_closedUnionLift` reduces Tag 09NY to it.

## References

* [Stacks Project, Tag 09NY](https://stacks.math.columbia.edu/tag/09NY)
* [Stacks Project, Tag 09NE](https://stacks.math.columbia.edu/tag/09NE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology
open CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

open DCAG.AlgebraicGeometry.InvertibleClosedLift (LiftsInvertibleModules)

namespace DCAG.LiftInvertible

variable {X Z : Scheme.{u}}

/-- **The two-member closed cover of `X` attached to a closed subscheme `Z`**: `Z` itself at
`true`, and the reduced induced subscheme on the irreducible components `Z` misses at `false`. -/
noncomputable def coverScheme (i : Z ⟶ X) [NoetherianSpace X] : Bool → Scheme.{u}
  | true => Z
  | false => (vanishingIdeal (complementaryClosed i)).subscheme

/-- The two closed immersions of `DCAG.LiftInvertible.coverScheme` into `X`. -/
noncomputable def coverMap (i : Z ⟶ X) [NoetherianSpace X] : ∀ b, coverScheme i b ⟶ X
  | true => i
  | false => (vanishingIdeal (complementaryClosed i)).subschemeι

/-- Each member `DCAG.LiftInvertible.coverMap i b` of the cover is a closed immersion. -/
instance isClosedImmersion_coverMap (i : Z ⟶ X) [IsClosedImmersion i] [NoetherianSpace X]
    (b : Bool) : IsClosedImmersion (coverMap i b) := by
  cases b with
  | true => exact ‹IsClosedImmersion i›
  | false => exact inferInstanceAs (IsClosedImmersion (vanishingIdeal _).subschemeι)

/-- The `true` member of the cover has the image of `Z` as its image. -/
@[simp]
theorem range_coverMap_true (i : Z ⟶ X) [NoetherianSpace X] :
    Set.range (coverMap i true).base = Set.range i.base := rfl

/-- The `false` member of the cover has the complementary components as its image: it is the
reduced induced subscheme on them, and `AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal`
of a closed set has that set as its support. -/
@[simp]
theorem range_coverMap_false (i : Z ⟶ X) [NoetherianSpace X] :
    Set.range (coverMap i false).base = (complementaryClosed i : Set (X : Type u)) := by
  change Set.range (vanishingIdeal (complementaryClosed i)).subschemeι = _
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact coe_support_vanishingIdeal _

/-- **The two members cover `X`**, with no hypothesis beyond `i` being a closed immersion: a
point lies in some irreducible component of `X`, and that component is either inside the image
of `Z` or is one of the components making up the complement. -/
theorem exists_coverMap_eq (i : Z ⟶ X) [IsClosedImmersion i] [NoetherianSpace X] (x : X) :
    ∃ (b : Bool) (z : coverScheme i b), (coverMap i b) z = x := by
  have hx : x ∈ Set.range i.base ∪ complementaryComponents (X : Type u) (Set.range i.base) := by
    rw [union_complementaryComponents]; exact mem_univ x
  rcases hx with hx | hx
  · obtain ⟨z, hz⟩ := hx
    exact ⟨true, z, hz⟩
  · obtain ⟨z, hz⟩ : x ∈ Set.range (coverMap i false).base := by
      rw [range_coverMap_false]; exact hx
    exact ⟨false, z, hz⟩

/-- The two members of the cover meet in a discrete space: their intersection is the overlap of
the image of `Z` with the components it misses, which is
`DCAG.LiftInvertible.discreteTopology_range_inter_complementaryClosed`. -/
theorem discreteTopology_range_coverMap_inter (i : Z ⟶ X) [IsClosedImmersion i]
    [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1) (b b' : Bool) (hbb' : b ≠ b') :
    DiscreteTopology
      ((Set.range (coverMap i b).base ∩ Set.range (coverMap i b').base : Set (X : Type u))) := by
  have hdisc := discreteTopology_range_inter_complementaryClosed i hdim
  cases b <;> cases b' <;> try exact absurd rfl hbb'
  · rw [range_coverMap_true, range_coverMap_false, Set.inter_comm]; exact hdisc
  · rw [range_coverMap_true, range_coverMap_false]; exact hdisc

/-- The family of modules on the members of `DCAG.LiftInvertible.coverScheme`: the given `L`
on `Z`, and the structure sheaf on the reduced complement. -/
noncomputable def coverModule (i : Z ⟶ X) [NoetherianSpace X]
    (L : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) : ∀ b, (coverScheme i b).Modules
  | true => L
  | false => SheafOfModules.unit (structureSheafRing (coverScheme i false).toRingedSpace)

end DCAG.LiftInvertible

end
