/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtSheaves
import Preliminaries.Tags.StacksAttribute

/-!
# Functoriality and composition for the Ext sheaves of a ringed space

Let `(X, O_X)` be a ringed space and let `K`, `L` be objects of `D(O_X)`. The *Ext sheaves*

`Ext^n_{O_X}(K, L) = H^n(RSheafHom_{O_X}(K, L))`

are the cohomology sheaves of the derived internal Hom; they are
`DCAG.SheafOfModules.derivedSheafExt` of Stacks 0BQP. They are sheaves of `O_X`-modules, not
merely abelian groups: taking cohomology of an object of `D(O_X)` lands back in `Mod(O_X)`.

Composition of derived internal Homs induces, for every `n`, a map from the `n`-th cohomology
sheaf of `RSheafHom(L, M) ⊗^L_{O_X} RSheafHom(K, L)` to `Ext^n_{O_X}(K, M)`. Together with a
Künneth map out of `Ext^a(L, M) ⊗_{O_X} Ext^b(K, L)` this is what produces the multiplication
on Ext sheaves; the map recorded here is the second half of that composite, the half that comes
from derived composition.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafExtMap`: the map of Ext sheaves induced by a morphism of the
  source, contravariantly, and of the target, covariantly.

## Main results

* `DCAG.SheafOfModules.derivedSheafExtMap_id` and
  `DCAG.SheafOfModules.derivedSheafExtMap_comp`: the Ext sheaves are functorial,
  contravariantly in the source and covariantly in the target.

## Implementation notes

The cohomology functor is `DerivedCategory.homologyFunctor` at the standard model of the derived
category, the model fixed by `HasDerivedCategory.standard` throughout the derived internal Hom
development, and the indexing is cohomological: `Ext^n` is `H^n` and not `H^{-n}`.

The Ext sheaves themselves are not defined here: they are
`DCAG.SheafOfModules.derivedSheafExt`, which carries the tag 0BQP, and which takes the degree
as its last argument. Everything below is stated at that definition.

The name distinguishes these Ext sheaves from `DCAG.Duality.sheafExt`, which is the right
derived functor of the internal Hom in its second variable. The two agree on sheaves placed in
degree zero, but only `derivedSheafExt` accepts arbitrary objects of `D(O_X)`, and only it
receives the derived composition morphism of Stacks 0A8V; no comparison between them is
available here.

## References

* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The map of Ext sheaves `Ext^n_{O_X}(K, L) ⟶ Ext^n_{O_X}(K', L')` induced contravariantly by
`k : K' ⟶ K` and covariantly by `l : L ⟶ L'`. -/
def derivedSheafExtMap (n : ℤ) {K K' L L' : DerivedCategory (StructureSheafModules Rc)}
    (k : K' ⟶ K) (l : L ⟶ L') :
    derivedSheafExt Rc K L n ⟶ derivedSheafExt Rc K' L' n :=
  (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map
    (derivedSheafHomMap Rc k l)

/-- Two identities induce the identity on an Ext sheaf. -/
@[simp]
theorem derivedSheafExtMap_id (n : ℤ) (K L : DerivedCategory (StructureSheafModules Rc)) :
    derivedSheafExtMap Rc n (𝟙 K) (𝟙 L) = 𝟙 (derivedSheafExt Rc K L n) := by
  dsimp only [derivedSheafExtMap]
  refine Eq.trans (congrArg
    (fun f => (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map f)
    (RingedSite.derivedSheafHomMap_id (ringedSite Rc) (derivedInternalHom Rc) K L)) ?_
  exact CategoryTheory.Functor.map_id _ _

/-- The maps induced on Ext sheaves compose, contravariantly in the source and covariantly in
the target. -/
theorem derivedSheafExtMap_comp (n : ℤ)
    {K K' K'' L L' L'' : DerivedCategory (StructureSheafModules Rc)}
    (k : K' ⟶ K) (l : L ⟶ L') (k' : K'' ⟶ K') (l' : L' ⟶ L'') :
    derivedSheafExtMap Rc n k l ≫ derivedSheafExtMap Rc n k' l' =
      derivedSheafExtMap Rc n (k' ≫ k) (l ≫ l') := by
  dsimp only [derivedSheafExtMap]
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg
    (fun f => (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map f)
    (RingedSite.derivedSheafHomMap_comp (ringedSite Rc) (derivedInternalHom Rc) k l k' l')

end DCAG.SheafOfModules

end
