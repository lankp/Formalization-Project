/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/RelativelyPure/ProperSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.MoreOnFlatness.RelativelyPure.BaseChange
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import Preliminaries.SheavesOfModules.FiniteType

/-!
# Properness of the support gives universal purity

A finite type quasi-coherent module whose support is proper over the base is universally pure
relative to that base; in particular this holds for every such module on a scheme which is itself
proper over the base, and so a proper scheme is universally pure over its base.

All three statements come from one observation. An impurity requires the closure of its chosen
point to miss the fibre over the specialized point; but the specialized point lies in the image
of that closure, and if that image is closed then it also contains the point it specializes to,
which produces a point of the closure in the forbidden fibre. The image is closed in both cases:
for a proper morphism because the base change of the structure morphism is closed, and for a
module with proper support because the closure of the chosen point is contained in the support of
the pulled-back module, which is the base change of a closed subscheme proper over the base.

## Main results

* `AlgebraicGeometry.isUniversallyPureRelative_of_support_isProperOver`,
  `AlgebraicGeometry.isUniversallyPureRelative_of_isProper` and
  `AlgebraicGeometry.isSchemeUniversallyPureRelative_of_isProper` are the three parts of the
  source.

## Implementation notes

Properness is Mathlib's `AlgebraicGeometry.IsProper`, which supplies both finiteness conditions
on the morphism: local finite type is one of its parents, and quasi-compactness follows from
universal closedness.

Properness of a closed subset over the base is `AlgebraicGeometry.IsProperOver`, which is
properness of the structure morphism of the reduced induced closed subscheme. Since the argument
below only uses the underlying closed set of that subscheme, no closed subscheme structure
adapted to the module — such as the one cut out by its annihilator — is needed.

## References

* [Stacks Project, Tag 05K3](https://stacks.math.columbia.edu/tag/05K3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An impurity diagram whose chosen point has a closure with closed image in the test scheme is
not an impurity: the image then contains the specialized point of the test scheme, so the closure
of the chosen point meets the fibre over it. -/
private lemma not_isImpurity_of_isClosed_image_closure (P : PrePureSituation.{u})
    (D : ImpurityDiagram P) (h : IsClosed (D.toT.base '' closure {D.xi})) : ¬ IsImpurity P D := by
  rintro ⟨-, hDisjoint⟩
  obtain ⟨y, hyclose, hybase⟩ :=
    D.specializes.mem_closed h ⟨D.xi, subset_closure rfl, D.xi_liesOver⟩
  have hmeet : y ∈ closure {D.xi} ∩ Set.range (D.toT.fiberι D.t) := by
    refine ⟨hyclose, ?_⟩
    rw [D.toT.range_fiberι]
    exact hybase
  rwa [hDisjoint] at hmeet

/-- **Stacks Project, Tag 05K3, part (2).** A finite type quasi-coherent module on a scheme which
is proper over the base is universally pure relative to that base. -/
@[stacks 05K3 "part (2)"]
theorem isUniversallyPureRelative_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] :
    IsUniversallyPureRelative f F := by
  intro s D
  refine not_isImpurity_of_isClosed_image_closure _ D ?_
  have : UniversallyClosed D.toT := MorphismProperty.of_isPullback D.isPullback inferInstance
  exact D.toT.isClosedMap _ isClosed_closure

/-- **Stacks Project, Tag 05K3, part (3).** A proper scheme is universally pure over its base. -/
@[stacks 05K3 "part (3)"]
theorem isSchemeUniversallyPureRelative_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    @IsUniversallyPureRelative.{u} X S f _ _ (SheafOfModules.unit.{u} X.ringCatSheaf)
      (structureSheaf_isFiniteType X)
      (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X) :=
  have : (SheafOfModules.unit.{u} X.ringCatSheaf).IsFiniteType := structureSheaf_isFiniteType X
  isUniversallyPureRelative_of_isProper f (SheafOfModules.unit.{u} X.ringCatSheaf)

end AlgebraicGeometry

end
