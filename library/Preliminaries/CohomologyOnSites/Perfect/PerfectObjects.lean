/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/PerfectObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
import Preliminaries.Tags.StacksAttribute

/-!
# Perfect complexes on a ringed site

Let `(C, O)` be a ringed site. A complex `E` of `O`-modules is *perfect* when every object `U`
of `C` admits a covering `{V → U}` such that over each `V` there is a strictly perfect complex
`P` of `O|_V`-modules and a quasi-isomorphism `P ⟶ E|_V`. An object of `D(O)` is *perfect*
when it is represented by a perfect complex.

For a pseudo-coherent complex (`AlgebraicGeometry.RingedSite.IsPseudoCoherentComplex`) the local
models only approximate the complex above a given degree. Here they compute the whole cohomology of
the restriction.

## Main definitions

* `AlgebraicGeometry.RingedSite.IsPerfectComplex`: perfectness of a complex of `O`-modules.
* `AlgebraicGeometry.RingedSite.IsPerfect`: perfectness of an object of `D(O)`.

## Main results

* `AlgebraicGeometry.RingedSite.exists_coversTop_isStrictlyPerfect_of_isPerfectComplex`: a perfect
  complex has strictly perfect models on the members of one family of objects covering the final
  object.

## Implementation notes

A covering family `{V → U}` is a presieve on `U` whose generated sieve is covering, strict
perfectness is `IsStrictlyPerfect`, and restriction of complexes is
`AlgebraicGeometry.RingedSite.restrictComplex`.

The universes of the sections of the structure sheaf and of the modules are independent.

## References

* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w m d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{m}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]

/-- **Perfect complexes.** A complex `E` of `O`-modules is *perfect* if every object `U` of the site
admits a covering `{V → U}` over each member of which there are a strictly perfect complex `P` of
`O|_V`-modules and a quasi-isomorphism `P ⟶ E|_V`. -/
@[stacks 08G5 "perfect complexes"]
noncomputable def IsPerfectComplex
    (E : CochainComplex (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    Prop :=
  ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧
    ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
      ∃ P : CochainComplex
          (SheafOfModules.{m} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V)) ℤ,
        IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V) P ∧
          ∃ q : P ⟶ X.restrictComplex E V, QuasiIso q

omit [∀ U : X.C, (X.J.over U).HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})] in
/-- **A perfect complex has strictly perfect models on one family of objects covering the final
object.** In the definition of perfectness each object has its own covering.

The family consists of the sources of the arrows in the chosen coverings of all objects. It covers
the final object, since the chosen covering of an object consists of arrows whose sources are
members of the family. -/
theorem exists_coversTop_isStrictlyPerfect_of_isPerfectComplex
    (E : CochainComplex (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hE : X.IsPerfectComplex E) :
    ∃ (K : Type (max u v)) (V : K → X.C), X.J.CoversTop V ∧
      ∀ k, ∃ P : CochainComplex
          (SheafOfModules.{m} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (V k))) ℤ,
        IsStrictlyPerfect ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (V k)) P ∧
          ∃ q : P ⟶ X.restrictComplex E (V k), QuasiIso q := by
  classical
  choose S hS hP using hE
  refine ⟨Σ U : X.C, Σ V : X.C, { f : V ⟶ U // S U f }, fun k => k.2.1, ?_, ?_⟩
  · intro W
    refine X.J.superset_covering ?_ (hS W)
    rintro Z g ⟨V, a, f, hf, rfl⟩
    exact ⟨⟨W, V, f, hf⟩, ⟨a⟩⟩
  · intro k
    exact hP k.1 k.2.2.1 k.2.2.2

variable [HasSheafify X.J AddCommGrpCat.{m}]
variable [X.J.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- **Perfect objects of the derived category.** An object of `D(O)` is *perfect*
if it is isomorphic to the image of a perfect complex. -/
@[stacks 08G5 "perfect derived-category objects"]
noncomputable def IsPerfect
    [HasDerivedCategory.{d} (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
    (K : DerivedCategory (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    Prop :=
  ∃ E : CochainComplex (SheafOfModules.{m} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ,
    X.IsPerfectComplex E ∧ Nonempty (DerivedCategory.Q.obj E ≅ K)

end AlgebraicGeometry.RingedSite

end
