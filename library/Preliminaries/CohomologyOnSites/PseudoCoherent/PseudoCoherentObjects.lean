/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/PseudoCoherentObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherent complexes on a ringed site

Let `(C, O)` be a ringed site and `m` an integer. This file defines the `m`-pseudo-coherent
complexes of `O`-modules and the `m`-pseudo-coherent objects of `D(O)`, and the pseudo-coherent
ones, which are those for all `m`.

## Main definitions

* `AlgebraicGeometry.RingedSite.IsPseudoCoherentComplexFrom`,
  `AlgebraicGeometry.RingedSite.IsPseudoCoherentComplex`: for complexes.
* `AlgebraicGeometry.RingedSite.IsPseudoCoherentFrom`,
  `AlgebraicGeometry.RingedSite.IsPseudoCoherent`: for objects of `D(O)`.

## Implementation notes

A covering is a presieve that generates a covering sieve. The universe of the modules is independent
of that of the rings.

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w m d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{m}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]

/-- **Tag 08FT, part (1).** A complex `E` of `O`-modules is `m`-*pseudo-coherent* if every object
`U` has a covering by objects `V` with a strictly perfect complex `P` of `O|_V`-modules and a
morphism `P ⟶ E|_V` that is an isomorphism on cohomology in the degrees `> m` and an epimorphism in
the degree `m`. -/
@[stacks 08FT "part (1)"]
noncomputable def IsPseudoCoherentComplexFrom
    (E : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ)
    (m : ℤ) : Prop :=
  ∀ U : X.C, ∃ S : Presieve U, (Sieve.generate S ∈ X.J U) ∧
    ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
      ∃ P : CochainComplex
          (SheafOfModules.{m} ((ringSheaf X.O).over V)) ℤ,
        IsStrictlyPerfect ((ringSheaf X.O).over V) P ∧
        ∃ α : P ⟶ X.restrictComplex E V,
          (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
          Epi (HomologicalComplex.homologyMap α m)

/-- **Tag 08FT, part (2).** A complex is *pseudo-coherent* if it is `m`-pseudo-coherent for every
`m`. -/
@[stacks 08FT "part (2)"]
noncomputable def IsPseudoCoherentComplex
    (E : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) :
    Prop :=
  ∀ m : ℤ, X.IsPseudoCoherentComplexFrom E m

variable [HasSheafify X.J AddCommGrpCat.{m}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- **Tag 08FT, part (3).** An object of `D(O)` is `m`-*pseudo-coherent* if an `m`-pseudo-coherent
complex represents it. -/
@[stacks 08FT "part (3), m-pseudo-coherent"]
noncomputable def IsPseudoCoherentFrom
    [HasDerivedCategory.{d} (SheafOfModules.{m} (ringSheaf X.O))]
    (E : DerivedCategory (SheafOfModules.{m} (ringSheaf X.O)))
    (m : ℤ) : Prop :=
  ∃ K : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ,
    X.IsPseudoCoherentComplexFrom K m ∧ Nonempty (DerivedCategory.Q.obj K ≅ E)

/-- **Tag 08FT, part (3).** An object of `D(O)` is *pseudo-coherent* if a pseudo-coherent complex
represents it. -/
@[stacks 08FT "part (3), pseudo-coherent"]
noncomputable def IsPseudoCoherent
    [HasDerivedCategory.{d} (SheafOfModules.{m} (ringSheaf X.O))]
    (E : DerivedCategory (SheafOfModules.{m} (ringSheaf X.O))) :
    Prop :=
  ∃ K : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ,
    X.IsPseudoCoherentComplex K ∧ Nonempty (DerivedCategory.Q.obj K ≅ E)

end AlgebraicGeometry.RingedSite

end
