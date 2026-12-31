/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StrictlyPerfectHomRepresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex

/-!
# The derived internal Hom out of a strictly perfect complex

Let `E` and `F` be complexes of modules on a ringed space `(X, O_X)` with `E` strictly perfect. Then
`RSheafHom(E, F)` is represented by the internal Hom complex `SheafHom(E, F)`.

## Main definitions

* `DCAG.SheafOfModules.strictlyPerfectHomComparison`: the comparison
  `SheafHom(E, F) ⟶ RSheafHom(E, F)`.

## Main results

* `DCAG.SheafOfModules.strictlyPerfectHomComparison_isIso`: the comparison is an isomorphism.

## References

* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

universe u

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (E F : CochainComplex (StructureSheafModules Rc) ℤ)

/-- The canonical morphism from the internal Hom complex `SheafHom(E, F)` to `RSheafHom(E, F)`. It
is reducible since it only abbreviates the one of the ringed site. -/
abbrev strictlyPerfectHomComparison :
    DerivedCategory.Q.obj (RingedSite.sheafHomComplex (ringedSite Rc) E F).obj ⟶
      ((derivedSheafHom Rc).obj (op (DerivedCategory.Q.obj E))).obj
        (DerivedCategory.Q.obj F) :=
  RingedSite.strictlyPerfectHomComparison (ringedSite Rc) (derivedInternalHom Rc) E F

/-- If `E` has finitely many nonzero terms, all direct summands of finite free modules, then the
canonical morphism from `SheafHom(E, F)` to `RSheafHom(E, F)` is an isomorphism. -/
@[stacks 08DM "representation by the finite direct-sum Hom complex"]
theorem strictlyPerfectHomComparison_isIso
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hterm : ∀ i : ℤ, RingedSite.IsFiniteFreeSummand (ringedSite Rc) (E.X i)) :
    IsIso (strictlyPerfectHomComparison Rc E F) :=
  RingedSite.strictlyPerfectHomComparison_isIso (ringedSite Rc) (derivedInternalHom Rc) E F
    hE hterm

end DCAG.SheafOfModules

end
