/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/InvertibleOfLocalShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Perfect.InvertibleObjectsTFAE
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.InvertibleDerivedSheafHomCounitOnASite
public import Preliminaries.Categories.Monoidal.InvertibleTransport

/-!
# Derived internal Hom between two objects which are locally shifts of each other

Let `(C, O)` be a locally ringed site and `K`, `K'` objects of `D(O)` such that
`RSheafHom(K, K) ≅ O` and such that every object of `C` has a covering on whose members `K'` is a
shift of `K`. Then `RSheafHom(K', K)` is an invertible object of `D(O)`: on such a member `V`,
`RSheafHom(K', K)|_V ≅ RSheafHom(K|_V[n], K|_V) ≅ RSheafHom(K, K)|_V[-n] ≅ O_V[-n]`, so clause (3)
of Stacks 0FPY holds, and clause (3) implies clause (1) on a locally ringed site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.RingedSite.InvertibleDerived

variable (X : RingedSite.{u, u, u}) [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ W : X.C, HasSheafify (X.J.over W) AddCommGrpCat.{u}]
  [∀ W : X.C, (X.J.over W).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction functor `D(O) ⥤ D(O|_V)`, at the standard models. -/
abbrev restrictDer (V : X.C) :
    @DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) _ _
        (HasDerivedCategory.standard _) ⥤
      @DerivedCategory (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V))
        _ _ (HasDerivedCategory.standard _) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over V))
  (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V).mapDerivedCategory

end AlgebraicGeometry.RingedSite.InvertibleDerived
