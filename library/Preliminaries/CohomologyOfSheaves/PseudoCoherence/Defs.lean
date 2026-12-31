/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/Defs.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/SheafLevel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands

/-!
# Pseudo-coherent complexes of modules on a ringed space

Let `X` be a ringed space. A complex of `O_X`-modules is `m`-pseudo-coherent if locally it receives
a map from a strictly perfect complex which is an isomorphism on cohomology in degrees above `m`
and an epimorphism in degree `m`. It is pseudo-coherent if it is `m`-pseudo-coherent for all `m`.
An object of the derived category has one of these properties if it is represented by a complex
which has it.

## Main definitions

* `AlgebraicGeometry.RingedSpace.restrictModules` and
  `AlgebraicGeometry.RingedSpace.restrictComplex`: restriction of modules and of complexes of
  modules to an open subspace.
* `AlgebraicGeometry.RingedSpace.sheafOfModulesEquivRestrict`: modules over `O_X` on the slice over
  `U` are the modules on the ringed space `U`.
* `AlgebraicGeometry.RingedSpace.IsPseudoCoherentComplexFrom` and
  `AlgebraicGeometry.RingedSpace.IsPseudoCoherentComplex`: (`m`-)pseudo-coherence of a complex.
* `AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom` and
  `AlgebraicGeometry.RingedSpace.IsPseudoCoherent`: (`m`-)pseudo-coherence of an object of the
  derived category.

## References

* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe u v w d

/-- Restriction of modules to an open subspace of a ringed space. It is reducible for instances, so
that the restricted modules are seen to be sections over the opens of `X`. -/
@[implicit_reducible]
def restrictModules (X : RingedSpace.{u, v}) (U : Opens X.carrier) :
    OXMod.{u, w} X ⥤ OXMod.{u, w} (X.restrict U.isOpenEmbedding) :=
  letI : (U.isOpenEmbedding.functor).IsContinuous
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology X.carrier) :=
    U.isOpenEmbedding.functor_isContinuous
  SheafOfModules.pushforward (F := U.isOpenEmbedding.functor)
    (𝟙 (structureSheafOfRings (X.restrict U.isOpenEmbedding)))

/-- Restriction to an open subspace is additive. -/
instance restrictModules_additive (X : RingedSpace.{u, v}) (U : Opens X.carrier) :
    (restrictModules.{u, v, w} X U).Additive where
  map_add := by intros; ext; rfl

/-- Restriction of a complex of `O_X`-modules to an open subspace. It is an abbreviation, so that
the lemmas on functors applied to complexes apply. -/
abbrev restrictComplex {X : RingedSpace.{u, v}} (E : CochainComplex (OXMod.{u, w} X) ℤ)
    (U : Opens X.carrier) : CochainComplex (OXMod.{u, w} (X.restrict U.isOpenEmbedding)) ℤ :=
  ((restrictModules X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E

/-- Modules over the restriction of `O_X` to the slice over `U` are the modules on the open
subspace `U`. -/
def sheafOfModulesEquivRestrict (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    SheafOfModules.{u} ((structureSheafOfRings X).over U) ≌
      OXMod.{u, u} (X.restrict U.isOpenEmbedding) :=
  Opens.sheafOfModulesEquivOver U (structureSheafOfRings X)

variable {X : RingedSpace.{u, u}}

/-- A complex of `O_X`-modules is `m`-pseudo-coherent if every point has an open neighbourhood on
which the complex receives a map from a strictly perfect complex which is an isomorphism on
cohomology in degrees above `m` and an epimorphism in degree `m`. This and the three notions below
are abbreviations, so that a proof reads them as the conditions they are. -/
@[stacks 08CB "part (1)"]
abbrev IsPseudoCoherentComplexFrom (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ) : Prop :=
  ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
    ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
      IsStrictlyPerfect P ∧
      ∃ α : P ⟶ restrictComplex E U,
        (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
        Epi (HomologicalComplex.homologyMap α m)

/-- A complex of `O_X`-modules is pseudo-coherent if it is `m`-pseudo-coherent for every `m`. -/
@[stacks 08CB "part (2)"]
abbrev IsPseudoCoherentComplex (E : CochainComplex (OXMod.{u, u} X) ℤ) : Prop :=
  ∀ m : ℤ, IsPseudoCoherentComplexFrom E m

/-- An object of the derived category of `O_X`-modules is `m`-pseudo-coherent if it is represented
by an `m`-pseudo-coherent complex. -/
@[stacks 08CB "part (3), m-pseudo-coherent"]
abbrev IsPseudoCoherentFrom [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ) : Prop :=
  ∃ K : CochainComplex (OXMod.{u, u} X) ℤ,
    IsPseudoCoherentComplexFrom K m ∧ Nonempty (DerivedCategory.Q.obj K ≅ E)

/-- An object of the derived category of `O_X`-modules is pseudo-coherent if it is represented by a
pseudo-coherent complex. -/
@[stacks 08CB "part (3), pseudo-coherent"]
abbrev IsPseudoCoherent [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (E : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∃ K : CochainComplex (OXMod.{u, u} X) ℤ,
    IsPseudoCoherentComplex K ∧ Nonempty (DerivedCategory.Q.obj K ≅ E)

end AlgebraicGeometry.RingedSpace

end
