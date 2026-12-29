/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
import Preliminaries.Tags.StacksAttribute

/-!
# The derived dual and the map `M ⊗^L L^∨ ⟶ RSheafHom(L, M)` on a ringed space

Let `(X, O_X)` be a ringed space and let `L` be an object of the derived category `D(O_X)` of
sheaves of `O_X`-modules. The **dual** of `L` is `L^∨ = RSheafHom(L, O_X)`, the derived internal
Hom into the structure sheaf. **Stacks 08I1** asserts, for every object `M` of `D(O_X)`, a
canonical map

`M ⊗^L_{O_X} L^∨ ⟶ RSheafHom(L, M)`

in `D(O_X)`, together with the map of abelian groups

`H⁰(X, M ⊗^L_{O_X} L^∨) ⟶ Hom_{D(O_X)}(L, M)`

that it induces on degree-zero global hypercohomology, both functorial in `M`.

The canonical map is the derived composition morphism of Stacks 0A8V taken at intermediate
object the structure sheaf: its source there is `RSheafHom(O_X, M) ⊗^L_{O_X} RSheafHom(L, O_X)`,
whose left factor is `M` because the derived internal Hom out of the structure sheaf is the
identity functor. Functoriality in `M` is the covariant naturality of Stacks 0A8V in its target,
transported along that identification. The induced map is the degree-zero global
hypercohomology of the canonical map followed by the identification
`H⁰(X, RSheafHom(L, M)) ≅ Hom_{D(O_X)}(L, M)` of Stacks 08DK.

A topological space with a sheaf of commutative rings *is* a ringed site, namely the site of its
opens with the open-cover topology, so the ringed-site statement of Stacks 08JD applies
verbatim. The declarations below read it off along `DCAG.SheafOfModules.ringedSite`, for the
derived tensor product of `DCAG.SheafOfModules.canonicalDerivedTensorProduct`, exactly as the
derived composition morphism of Stacks 0A8V is read off there.

## Main definitions

* `DCAG.SheafOfModules.derivedDual`: the dual `L^∨ = RSheafHom(L, O_X)`.
* `DCAG.SheafOfModules.derivedTensorDualToSheafHom` (Stacks 08I1): the canonical map
  `M ⊗^L_{O_X} L^∨ ⟶ RSheafHom(L, M)`.

## Main results

* `DCAG.SheafOfModules.derivedTensorDualToSheafHom_eq_composition`: the canonical map is the
  derived composition morphism at intermediate object the structure sheaf, precomposed with the
  identification of `M` with `RSheafHom(O_X, M)`. This is what makes the map content rather
  than an unconstrained morphism of its type.

## What this file does not contain, and what it used to report absent

Stacks 08I1 asserts that the **induced** map `H⁰(X, M ⊗^L_{O_X} L^∨) ⟶ Hom_{D(O_X)}(L, M)` is
functorial in `M`. That clause is not stated below, but it is **proved**, in
`Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality`, as
`DCAG.SheafOfModules.derivedTensorDualGlobalSectionsMap_naturality`, which carries the
tag 08I1 for it. It lives in a separate module only because it needs the naturality of
Stacks 08JA, which is not in the import closure of this one.

This section used to report that clause missing from the library. Both of its factors are
proved. Functoriality of the canonical map itself is available in
both of its forms — in `D(O_X)` as `derivedTensorDualToSheafHom_naturality` and on degree-zero
global hypercohomology as `derivedTensorDualSections_naturality`. The other factor, the
compatibility of the identification `H⁰(X, RSheafHom(L, M)) ≅ Hom_{D(O_X)}(L, M)` of
Stacks 08DK with postcomposition in `M`, is
`AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality_target` (Tag 08JA)
in `Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsTargetNaturality` —
which is exactly the covariant companion of
`AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv_naturality_source` that this
section used to record as owed. The two are already assembled, in the same module, as
`AlgebraicGeometry.RingedSite.derivedTensorDualGlobalSectionsMap_naturality`, and since
`derivedTensorDualGlobalSectionsMap Rc` is by definition the ringed-site map at `ringedSite Rc`
that statement applies to the map of this file directly.

For the record of how the obstruction fell: it reduced to the naturality of Stacks 0A94 with
respect to `AlgebraicGeometry.RingedSite.homMap`, proved in both variables as
`AlgebraicGeometry.RingedSite.sheafHomGlobalHomologyEquivDerivedCategoryHom_naturality` in
`Preliminaries.CohomologyOnSites.InternalHom.GlobalHomNaturality`,
off `AlgebraicGeometry.RingedSite.globalSectionsIso_homMap`. The characterising structure indeed
records no compatibility of its `globalSectionsIso` field with `homMap`, but one is not needed:
`AlgebraicGeometry.RingedSite.globalSectionsIso_homMap_v` computes the global description on the
cochain determined by a global section, which is enough.

## References

* [Stacks Project, Tag 08I1](https://stacks.math.columbia.edu/tag/08I1)
* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology.ModuleSections

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

-- `AlgebraicGeometry.RingedSite.ringSheaf (ringedSite Rc)` is
-- `DCAG.SheafOfModules.Tensor.ringSheaf Rc`, which pairs `Rc.obj ⋙ forget₂ CommRingCat RingCat`
-- with the sheaf condition directly, while the objects below live over
-- `SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc) = SheafOfModules (structureSheaf Rc)`,
-- i.e. over `(sheafCompose _ (forget₂ CommRingCat RingCat)).obj Rc`. The two sheaves of rings
-- are the same sheaf, but seeing it needs `CategoryTheory.sheafCompose` unfolded, which instance
-- search and the keyed matching of `rw`/`simp` do not do at reducible transparency: without this
-- attribute the derived category of one spelling has no `Category` instance at the other. Same
-- attribute, on the same declaration, for the same reason as in the neighbour that defines
-- `ringedSite`, `DCAG.Topology.Sheaves.Cohomology.HomComplexAndStrictPerfection`
-- `.InternalHomComplexQuasiIso`.
attribute [local implicit_reducible] CategoryTheory.sheafCompose

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **The derived dual on a ringed space.** For an object `L` of `D(O_X)` the dual is
`L^∨ = RSheafHom(L, O_X)`, the derived internal Hom from `L` into the structure sheaf placed in
degree zero. -/
abbrev derivedDual (L : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) :=
  RingedSite.derivedDual (ringedSite Rc) L

variable
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor.{u, u, u, u, u} Rc)
      (ComplexShape.up ℤ)]

/-- **Stacks 08I1: the canonical map `M ⊗^L_{O_X} L^∨ ⟶ RSheafHom(L, M)`.** It is the derived
composition morphism of Stacks 0A8V, taken at intermediate object the structure sheaf, after the
left tensor factor `M` has been identified with `RSheafHom(O_X, M)`. -/
@[stacks 08I1 "the canonical map"]
def derivedTensorDualToSheafHom
    (L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    ((derivedTensor Rc).obj M).obj (derivedDual Rc L) ⟶
      ((derivedSheafHom Rc).obj (op L)).obj M :=
  RingedSite.derivedTensorDualToSheafHom (ringedSite Rc)
    (canonicalDerivedTensorProduct (ringedSite Rc)) L M

/-- The canonical map of Stacks 08I1 is the derived composition morphism at intermediate object
the structure sheaf, precomposed in the left tensor factor with the identification of `M` with
`RSheafHom(O_X, M)`. -/
theorem derivedTensorDualToSheafHom_eq_composition
    (L M : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))) :
    derivedTensorDualToSheafHom Rc L M =
      ((derivedTensor Rc).map
            (RingedSite.derivedStructureSheafHomIso (ringedSite Rc) M).inv).app
          (derivedDual Rc L) ≫
        RingedSite.derivedSheafHomComposition (ringedSite Rc)
          (canonicalDerivedTensorProduct (ringedSite Rc))
          (RingedSite.derivedInternalHomOfBifunctor (ringedSite Rc)) L
          (RingedSite.derivedStructureSheaf (ringedSite Rc)) M :=
  rfl

end DCAG.SheafOfModules

end
