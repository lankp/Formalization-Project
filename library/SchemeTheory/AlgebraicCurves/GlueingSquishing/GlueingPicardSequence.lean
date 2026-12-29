/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GlueingSquishing/GlueingPicardSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Local
public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Sections
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Preliminaries.CohomologyOfSheaves.AbelianFilteredColimits.NativeCohomologyAndColimits
public import Preliminaries.ModulesOnSites.Sheaf.Picard
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.TensorOfGeneratorTorsors
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The exact sequence of Picard groups of a glueing of two rational points

Let `k` be an algebraically closed field and let `f : X' ⟶ X` glue the two distinct rational
points `a` and `b` of an algebraic `k`-scheme `X'` to the point `x` of `X`, in the sense of
[Stacks, Tag 0C1J]. [Stacks, Tag 0C1M] records the exact sequence

`k^* ⟶ Pic(X) ⟶ Pic(X') ⟶ 0`,

whose second map is pullback along `f` and whose first map sends a scalar to the invertible
`𝒪_X`-module obtained by glueing the fibres of `𝒪_{X'}` at `a` and `b` with that ratio. This
file constructs the first map, identifies its kernel, and proves it injective when `X'` is
proper and the two points lie on the same connected component.

The first map is the connecting homomorphism of the short exact sequence of sheaves of units

`1 ⟶ 𝒪_X^* ⟶ f_*𝒪_{X'}^* ⟶ (k^*)_x ⟶ 1`

of [Stacks, Tag 0C1J], read through the five-term low-degree cohomology sequence over the whole
space and through the identification of `H¹(X, 𝒪_X^*)` with the Picard group of
[Stacks, Tag 09NU]. Surjectivity of pullback — the other end of the sequence, which is
[Stacks, Tag 0C0T] — is
`DCAG.GluePicard.surjective_schemePullbackClassHom`.

## Main definitions

* `DCAG.GluePicard.picardModelAddEquiv` — the translation between the two models of the
  Picard group of a ringed space.

## Implementation notes

The Picard group is `DCAG.Picard.ofScheme`, the units of the skeleton of the category of
invertible sheaves of modules on a scheme. The identification of `H¹` of the sheaf of units
with the Picard group, `DCAG.Cohomology.Generators.h1UnitsAddEquivPicardGroup`, is stated over
the *small* model of Tag 01CX — the skeleton shrunk into the universe of the sections, which is
the model in which the comparison with first cohomology is statable at all. The two models are
translated by `picardModelAddEquiv`: both are the image of one and the same skeleton under a
chosen bijection, so the translation is the composite of the two bijections, and it sends the
class of an invertible module to the class of the same module.

The low-degree cohomology sequence is
`DCAG.Cohomology.AbelianColimit.H'longExactSequence_exact` and its pieces, instantiated at
the open `⊤` and the degrees `0` and `1`. It is applied with a bare type carrying a topology
rather than with a `TopCat`, since the `HasExt` instance it needs is not found at the
`TopCat.Sheaf` spelling; `(X : Type u)` for a scheme `X` is that bare type, and the sheaves and
opens need no translation. Degree-zero native cohomology
is identified with sections through `Functor.rightDerivedZeroIsoSelf`, legitimate because
sections over an open are left exact, and degree-one native cohomology with right-derived
sections, which is the spelling `h1UnitsAddEquivPicardGroup` is in.

Every spelling of an object is kept fixed across the file, and the maps are composed in the
category rather than applied to elements wherever possible. The reason is that
`(abSections ⊤).obj S.complex.X₃` and the sections of the skyscraper sheaf over `⊤` are the
same type only after unfolding, so an element whose type carries the second spelling is
invisible to the rewriting that the first spelling needs; `sequenceTopIso` exists to name the
comparison once, with its source in the first spelling, and `UnitsSequence.sequenceTopIso_map_g`
restates the description of the quotient map on sections there.

Injectivity is read off the kernel description. What it needs is that a function on a connected
component of a scheme proper over `k` cannot separate two rational points, and that is proved
here without reducedness and without algebraic closedness: the component is open — the space of
a scheme of finite type over a field is locally Noetherian, hence locally connected — and
closed, so its inclusion is a closed immersion and the component is again proper over `k`;
its ring of functions is therefore integral over `k`, has no idempotents besides `0` and `1`
because the component is connected, and is consequently a local ring. Evaluation at a rational
point is a surjective ring homomorphism onto `k`, since the value of a constant is that
constant, so its kernel is maximal, hence *the* maximal ideal; a section therefore differs from
the constant given by its value at one point by an element killed by the evaluation at the
other.

The short exact sequence of units is produced by Tag 0C1J as an existential statement, so it is
chosen once by `unitsSequence` and carried as a bundle; both of its maps are pinned down on
sections, which is what makes the connecting map the map of the tag rather than the connecting
map of some exact sequence with the same terms.

## References

* [Stacks Project, Tag 0C1M](https://stacks.math.columbia.edu/tag/0C1M)
* [Stacks Project, Tag 0C1J](https://stacks.math.columbia.edu/tag/0C1J)
* [Stacks Project, Tag 0C0T](https://stacks.math.columbia.edu/tag/0C0T)
* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.GluePicard

open DCAG.Cohomology.AbelianColimit (abSections H'functor nonempty_H'functor_iso_rightDerived)

open DCAG.RingedSpace (structureIsSheaf)
open DCAG.SheafOfModules (IsInvertible isInvertible_tensorSheaf)
open DCAG.SheafOfModules.TensorSheafification (structureSheaf)

/-! ### The two models of the Picard group -/

/-- The small model of the Picard group of a ringed space. -/
abbrev smallPicard (R : RingedSpace.{u, u}) : Type u :=
  DCAG.SheafOfModules.Picard.PicardGroup R.presheaf (structureIsSheaf R)

/-- Translation between the two models. -/
def picardModelEquiv (R : RingedSpace.{u, u}) :
    DCAG.Picard.ofRingedSpace R ≃ smallPicard R :=
  ((DCAG.Picard.picardGroupData R.presheaf (structureIsSheaf R)).classEquiv).symm.trans
    (DCAG.SheafOfModules.Picard.picardGroupData R.presheaf (structureIsSheaf R)).classEquiv

/-- The translation sends a class to the class of the same module. -/
theorem picardModelEquiv_classOf (R : RingedSpace.{u, u})
    (L : SheafOfModules.{u} (structureSheaf R.presheaf (structureIsSheaf R)))
    (hL : IsInvertible R.presheaf (structureIsSheaf R) L) :
    picardModelEquiv R (DCAG.SheafOfModules.picardClass R.presheaf (structureIsSheaf R) L hL) =
      DCAG.SheafOfModules.Picard.classOf R.presheaf (structureIsSheaf R) L hL := by
  change (DCAG.SheafOfModules.Picard.picardGroupData R.presheaf
      (structureIsSheaf R)).classEquiv
      ((DCAG.Picard.picardGroupData R.presheaf (structureIsSheaf R)).classEquiv.symm
        ((DCAG.Picard.picardGroupData R.presheaf (structureIsSheaf R)).classEquiv
          (toSkeleton (C := DCAG.SheafOfModules.InvertibleModules R.presheaf (structureIsSheaf R))
            ⟨L, hL⟩))) = _
  rw [Equiv.symm_apply_apply]

/-- Every Picard class is the class of an invertible module. -/
theorem exists_classOf (R : RingedSpace.{u, u}) (x : DCAG.Picard.ofRingedSpace R) :
    ∃ (L : SheafOfModules.{u} (structureSheaf R.presheaf (structureIsSheaf R)))
      (hL : IsInvertible R.presheaf (structureIsSheaf R) L),
      DCAG.SheafOfModules.picardClass R.presheaf (structureIsSheaf R) L hL = x :=
  ⟨_, _, DCAG.Picard.classOf_picardRepresentative R x⟩

/-- Translation between the two models, as an isomorphism of abelian groups. -/
def picardModelAddEquiv (R : RingedSpace.{u, u}) :
    DCAG.Picard.ofRingedSpace R ≃+ smallPicard R :=
  { picardModelEquiv R with
    map_add' := by
      intro x y
      obtain ⟨L, hL, rfl⟩ := exists_classOf R x
      obtain ⟨N, hN, rfl⟩ := exists_classOf R y
      have hLN := @isInvertible_tensorSheaf _ _ _ R.presheaf (structureIsSheaf R) _ _ _ _ hL hN
      change picardModelEquiv R _ = picardModelEquiv R _ + picardModelEquiv R _
      -- Only the two classes of `L` and `N` are reachable by rewriting. The class of the tensor
      -- product sheaf is not: its argument is seated at `DCAG.SheafOfModules.Tensor.ringSheaf`
      -- while `L` and `N` are seated at `TensorSheafification.structureSheaf`, so the motive a
      -- rewrite would abstract is not type-correct at reducible transparency. The remaining step
      -- is therefore taken in term mode, as in `DCAG.SheafOfModules.picardGroupShrinkAddEquiv`.
      rw [DCAG.SheafOfModules.picardClass_tensorSheaf _ _ L N hL hN hLN,
        picardModelEquiv_classOf, picardModelEquiv_classOf]
      exact (picardModelEquiv_classOf R _ hLN).trans
        (DCAG.SheafOfModules.Picard.classOf_tensor _ _ L N hL hN hLN).symm }

/-- The translation of abelian groups sends a class to the class of the same module. -/
theorem picardModelAddEquiv_classOf (R : RingedSpace.{u, u})
    (L : SheafOfModules.{u} (structureSheaf R.presheaf (structureIsSheaf R)))
    (hL : IsInvertible R.presheaf (structureIsSheaf R) L) :
    picardModelAddEquiv R (DCAG.SheafOfModules.picardClass R.presheaf (structureIsSheaf R) L hL) =
      DCAG.SheafOfModules.Picard.classOf R.presheaf (structureIsSheaf R) L hL :=
  picardModelEquiv_classOf R L hL

end DCAG.GluePicard

end
