/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/StrictlyPerfectHomQuasiIsoGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso

public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
import all Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
import all Preliminaries.CohomologyOnSites.StrictlyPerfect.InternalHomUnitSource

/-!
# The internal Hom complex out of a strictly perfect source, at unequal universes

Let `(C, O)` be a ringed site whose objects, morphisms and structure sheaf live in independent
universes, let `E` be a complex of `O`-modules with finitely many nonzero terms, each a direct
summand of a finite free `O`-module, and let `f : F ⟶ G` be a quasi-isomorphism of complexes of
`O`-modules.  Then the induced morphism `SheafHom(E, F) ⟶ SheafHom(E, G)` of internal Hom
complexes (Stacks 0A8Z) is a quasi-isomorphism (Stacks 08JH).

`AlgebraicGeometry.RingedSite.homMap_quasiIso_of_isFiniteFreeSummand` states this for a
`AlgebraicGeometry.RingedSite.{u, u, u}`.  The argument — the stupid filtration of `E`, down to
a single term `O` — uses the coincidence of the universes in one place only: for a source
concentrated in one degree with term `O`, the internal Hom complex is identified with the target.
At unequal universes the internal Hom complex lives in the universe `max u v w` of its sections
while the target lives in `w`, and the identification is with the universe lift of the target
(`AlgebraicGeometry.RingedSite.General.homUnitEvaluationG`).  The universe lift is exact, so it
preserves quasi-isomorphisms, and the rest of the argument goes through unchanged.  This covers
the small étale site of an algebraic space, a `AlgebraicGeometry.RingedSite.{u + 1, u, u}`.

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex ZeroObject

universe u v w

end

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex ZeroObject

universe u v w

namespace AlgebraicGeometry.RingedSite.General

open AlgebraicGeometry.RingedSite

section InternalHomUnitSource

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{max u v w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]

variable {E F : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

/-- The universe lift of sheaves of `O`-modules into the universe of the internal Hom complex. -/
abbrev homULift :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  DCAG.SheafOfModules.moduleULift.{max u v w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)

/-- The universe lift `homULift` is an additive functor. -/
instance homULift_additive : (homULift X).Additive where
  map_add := by intros; rfl

end InternalHomUnitSource

section StrictlyPerfectHomQuasiIso

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{max u v w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {F G : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

section FiniteFree

/-- Sheaves of modules on a ringed site have finite biproducts, being abelian. -/
local instance hasFiniteBiproducts_sheafOfModules :
    HasFiniteBiproducts (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end FiniteFree

end StrictlyPerfectHomQuasiIso

section Terms

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{max u v w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] hasFiniteBiproducts_sheafOfModules

/-- Sheaves of modules in the universe of the internal Hom complex have finite biproducts. -/
local instance hasFiniteBiproducts_sheafOfModulesMax :
    HasFiniteBiproducts (SheafOfModules.{max u v w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end Terms

end AlgebraicGeometry.RingedSite.General

end
