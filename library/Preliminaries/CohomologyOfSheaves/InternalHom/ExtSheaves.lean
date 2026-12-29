/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/ExtSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.HypercohomologySpectralSequence
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
public import Preliminaries.Tags.StacksAttribute

/-!
# Ext sheaves on a ringed space

Let `(X, O_X)` be a ringed space and let `K`, `L` be objects of the derived category `D(O_X)`.
The *Ext sheaves* of `K` and `L` are the cohomology sheaves of the derived internal Hom,

`SheafExt^n(K, L) = H^n(RSheafHom(K, L))`,

a family of `O_X`-modules indexed by `n : ℤ` and functorial in both variables. Two descriptions
of them are recorded here.

First, `SheafExt^n(K, L)` is the sheafification of a presheaf of Ext groups. The degree-`n`
hypercohomology of `RSheafHom(K, L)` over the opens of `X`, taken on all opens at once, is a
presheaf of `O_X`-modules whose sheafification is `SheafExt^n(K, L)`; its value over an open `U`
is `H^n(U, RSheafHom(K, L))`, which is the Ext group `Ext^n_{D(O_U)}(K|_U, L|_U)` by
[Stacks, Tag 08DK]. The unit of sheafification, read on sections over `U`, is the canonical
comparison `H^n(U, RSheafHom(K, L)) ⟶ Γ(U, SheafExt^n(K, L))`.

Second, the Ext sheaves are the second page of the local-to-global spectral sequence. The
hypercohomology spectral sequence of [Stacks, Tag 0BKM] applied to `RSheafHom(K, L)` has

`E_2^{p, q} = H^p(X, SheafExt^q(K, L))`,

and converges, when `RSheafHom(K, L)` is bounded below, to the hypercohomology
`H^{p + q}(X, RSheafHom(K, L))`, which is `Ext^{p + q}_{D(O_X)}(K, L)` by [Stacks, Tag 08DK].

## Main definitions

* `DCAG.SheafOfModules.derivedSheafExt`: the Ext sheaf `SheafExt^n(K, L)`, the degree-`n`
  cohomology sheaf of the derived internal Hom.
* `DCAG.SheafOfModules.derivedSheafExtFunctor`: the same as a bifunctor on `D(O_X)`,
  contravariant in the first variable.
* `DCAG.SheafOfModules.derivedSheafExtPresheaf`: the presheaf of degree-`n` hypercohomology of
  `RSheafHom(K, L)`, whose sheafification is the Ext sheaf.
* `DCAG.SheafOfModules.derivedSheafExtEdge`: the canonical comparison
  `H^n(U, RSheafHom(K, L)) ⟶ Γ(U, SheafExt^n(K, L))`.

## Main results

* `DCAG.SheafOfModules.derivedSheafExtIsoSheafifyPresheaf`: the Ext sheaf is the
  sheafification of that presheaf.
* `DCAG.SheafOfModules.derivedSheafExtPresheafEvaluationIso`: the value of that presheaf over
  an open `U` is the degree-`n` hypercohomology of `RSheafHom(K, L)` over `U`.

## Implementation notes

The Ext sheaves are the cohomology sheaves of the derived internal Hom, not the right derived
functors of the underived internal Hom: they are defined on objects of `D(O_X)` and in every
integer degree. `DCAG.RingedSpace.sheafExt` is the other object, the right derived functor of
`DCAG.SheafOfModules.InternalHom.internalHomSecondFunctor` evaluated at a single sheaf of
modules and indexed by a natural number; the two agree on modules, but that comparison is a
statement about a derived functor of a left exact functor and is not made here.

The identification of the presheaf's values with Ext groups is [Stacks, Tag 08DK] and is cited
rather than composed in. Derived sections appear here in the form
`DCAG.Cohomology.HypercohomologyEdge.derivedSections`, the right derived functor of evaluation
at an open with values in modules over the sections of `O_X` there, whereas
`DCAG.SheafOfModules.derivedSheafHomSectionsEquiv` of Tag 08DK is stated for
`DCAG.Cohomology.Localization.derivedSectionsOverObject`, the right derived functor of sections
on the slice site with values in abelian groups. The two are right derived functors of the same
underlying functor read in different target categories; no declaration below asserts the Ext
reading.

The spectral sequence statement is about the second page only. Convergence of the sequence of
[Stacks, Tag 0BKM] to `H^{p + q}(X, -)` needs a bounded below complex representing the object,
and is `DCAG.Cohomology.FilteredComplex.exists_boundedBelowHypercohomologySpectralSequence`;
it is stated there of an existentially produced spectral sequence rather than of the canonical
one carrying the second-page identification, so the two clauses are not available as a single
statement about one term, and the boundedness below of `RSheafHom(K, L)` is not deduced here
from boundedness of `K` and `L`.

The spectral sequence is stated for a `AlgebraicGeometry.RingedSpace`, since that is the setting
of Tag 0BKM, while the Ext sheaves themselves are stated for a sheaf of commutative rings on a
space, the setting of the derived internal Hom. The structure sheaf of a ringed space is
`structureSheaf` of its sheaf of rings by definition, so the two settings meet with no comparison
functor between them.

## References

* [Stacks Project, Tag 0BQP](https://stacks.math.columbia.edu/tag/0BQP)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 0BKM](https://stacks.math.columbia.edu/tag/0BKM)
* [Stacks Project, Tag 0BKJ](https://stacks.math.columbia.edu/tag/0BKJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.FilteredComplex
open DCAG.Cohomology.HypercohomologyEdge

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Sheaves of `O_X`-modules on a ringed space form a Grothendieck abelian category. -/
local instance isGrothendieckAbelian_structureSheafModules :
    IsGrothendieckAbelian.{u} (StructureSheafModules Rc) :=
  _root_.SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheaf Rc)

/-! ### The Ext sheaves -/

/-- **The Ext sheaves.** For objects `K`, `L` of `D(O_X)` and an integer `n`, the Ext sheaf
`SheafExt^n(K, L)` is the degree-`n` cohomology sheaf of the derived internal Hom
`RSheafHom(K, L)`, an `O_X`-module. -/
@[stacks 0BQP "the definition of the Ext sheaves: SheafExt^n(K, L) is the n-th cohomology sheaf \
of RSheafHom(K, L), for K and L objects of D(O_X) and n an integer",
  ega "0 12.3.1" "more general",
  sga "4 V 6.0" "special case"]
abbrev derivedSheafExt (K L : DerivedCategory (StructureSheafModules Rc)) (n : ℤ) :
    StructureSheafModules Rc :=
  (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).obj
    (((derivedSheafHom Rc).obj (op K)).obj L)

end DCAG.SheafOfModules

end
