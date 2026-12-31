/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedSheafExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.ExtSheaves

/-!
# Functoriality and composition of Ext sheaves

Let `K`, `L`, `M` be objects of the derived category of a ringed space `(X, O_X)`. The Ext sheaves
are `Ext^n(K, L) = H^n(RSheafHom(K, L))`. They are functorial in both variables, and the composition
morphism gives morphisms `H^n(RSheafHom(L, M) ⊗^L RSheafHom(K, L)) ⟶ Ext^n(K, M)`.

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
    (fun f ↦ (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map f)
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
    (fun f ↦ (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).map f)
    (RingedSite.derivedSheafHomMap_comp (ringedSite Rc) (derivedInternalHom Rc) k l k' l')

end DCAG.SheafOfModules

end
