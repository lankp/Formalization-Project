/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Exactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
import Preliminaries.Tags.StacksAttribute

/-!
# Exact sequences of sheaves of modules

Let `𝒪` be a sheaf of rings on a topological space.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.stalkAddCommGroupFunctor`: the stalk of a sheaf of modules at a
  point, as an abelian group.
* `AlgebraicGeometry.SheafOfModules.stalkShortComplex`: the short complex of stalks of a short
  complex of sheaves of modules.

## Main results

* `AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact`: a short complex of sheaves
  of modules is exact if and only if its stalks are.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

add_to_stacks 01AG "the category of sheaves of modules is abelian"
  SheafOfModules.instAbelian

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The stalk of a sheaf of modules at `x`, as an abelian group. -/
noncomputable def stalkAddCommGroupFunctor (x : X) :
    _root_.SheafOfModules.{u} 𝒪 ⥤ AddCommGrpCat.{u} :=
  _root_.SheafOfModules.forget 𝒪 ⋙
    PresheafOfModules.toPresheaf 𝒪.obj ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x

/-- The stalk preserves zero morphisms. -/
instance stalkAddCommGroupFunctor_preservesZeroMorphisms (x : X) :
    (stalkAddCommGroupFunctor 𝒪 x).PreservesZeroMorphisms where
  map_zero Y Z := by
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf 𝒪.obj).map
        ((_root_.SheafOfModules.forget 𝒪).map (0 : Y ⟶ Z))) = 0
    simp only [Functor.map_zero]

/-- The short complex of stalks at `x` of a short complex of sheaves of modules. -/
noncomputable def stalkShortComplex
    (S : ShortComplex (_root_.SheafOfModules.{u} 𝒪)) (x : X) :
    ShortComplex AddCommGrpCat.{u} :=
  S.map (stalkAddCommGroupFunctor 𝒪 x)

/-- A short complex of sheaves of modules is exact if and only if its stalk at every point is. -/
@[stacks 01AG "exactness on stalks"]
theorem exact_iff_stalkShortComplex_exact
    (S : ShortComplex (_root_.SheafOfModules.{u} 𝒪)) :
    S.Exact ↔ ∀ x : X, (stalkShortComplex 𝒪 S x).Exact := by
  let F : _root_.SheafOfModules.{u} 𝒪 ⥤
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := _root_.SheafOfModules.toSheaf 𝒪
  exact (S.exact_map_iff_of_faithful F).symm.trans
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact
      (@ShortComplex.map _ _ _ _ _ _ S F (inferInstance : F.PreservesZeroMorphisms)))

end AlgebraicGeometry.SheafOfModules
