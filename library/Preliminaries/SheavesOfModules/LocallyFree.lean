/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/LocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Finite locally free sheaves of modules

## Main definitions

* `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`: a sheaf of modules is locally free on
  finite bases.
* `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank`: a sheaf of modules is locally free
  on bases of `r` elements.

## Main results

* `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree`: a sheaf of
  modules that is finite locally free of rank `r` is finite locally free.
* `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso`: a sheaf of modules isomorphic
  to a finite locally free one of rank `r` is finite locally free of rank `r`.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v u₁

namespace AlgebraicGeometry.SheafOfModules

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A sheaf of modules is finite locally free if it is free on a finite basis over every member of a
covering. -/
@[stacks 01C6 "(2)", ega "0 5.4.1" "finite rank"]
class IsFiniteLocallyFree (M : _root_.SheafOfModules.{u} R) : Prop where
  /-- There is a covering with finite bases. -/
  exists_isFiniteLocallyFreeData :
    ∃ q : _root_.SheafOfModules.LocalGeneratorsData.{u₁} M,
      q.IsLocallyFreeData ∧ q.IsFiniteType

/-- A sheaf of modules is finite locally free of rank `r` if it is free on a basis of `r` elements
over every member of a covering. -/
@[stacks 01C6 "(3)", ega "0 5.4.1" "rank n"]
class IsFiniteLocallyFreeOfRank (M : _root_.SheafOfModules.{u} R) (r : ℕ) : Prop where
  /-- There is a covering with bases of `r` elements. -/
  exists_isFiniteLocallyFreeOfRankData :
    ∃ q : _root_.SheafOfModules.LocalGeneratorsData.{u₁} M,
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r)

/-- A finite locally free sheaf of modules is locally free. -/
instance (M : _root_.SheafOfModules.{u} R) [hM : IsFiniteLocallyFree M] : M.IsLocallyFree :=
  hM.exists_isFiniteLocallyFreeData.elim fun q h ↦ ⟨q, h.1⟩

/-- A sheaf of modules that is finite locally free of rank `r` is finite locally free. -/
theorem IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
    (M : _root_.SheafOfModules.{u} R) (r : ℕ) [hM : IsFiniteLocallyFreeOfRank M r] :
    IsFiniteLocallyFree M :=
  hM.exists_isFiniteLocallyFreeOfRankData.elim fun q ⟨h, hr⟩ ↦
    ⟨q, h, ⟨fun i ↦ ⟨Finite.of_equiv (Fin r) (hr i).some.symm⟩⟩⟩

/-- A sheaf of modules isomorphic to a finite locally free one of rank `r` is finite locally free of
rank `r`. -/
theorem IsFiniteLocallyFreeOfRank.of_iso {M N : _root_.SheafOfModules.{u} R} {r : ℕ}
    (e : M ≅ N) (h : IsFiniteLocallyFreeOfRank.{u, v, u₁} M r) :
    IsFiniteLocallyFreeOfRank.{u, v, u₁} N r := by
  obtain ⟨q, hq, hr⟩ := h.exists_isFiniteLocallyFreeOfRankData
  let q' : _root_.SheafOfModules.LocalGeneratorsData.{u₁} N :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators i := (q.generators i).ofEpi
        ((_root_.SheafOfModules.overFunctor R (q.X i)).mapIso e).hom }
  refine ⟨q', ⟨fun i ↦ ?_⟩, hr⟩
  have h₀ : IsIso (q.generators i).π := hq.isIso i
  have h₁ : IsIso ((q.generators i).π ≫
      ((_root_.SheafOfModules.overFunctor R (q.X i)).mapIso e).hom) := inferInstance
  exact Eq.mpr (congrArg IsIso (_root_.SheafOfModules.GeneratingSections.ofEpi_π
    (q.generators i) ((_root_.SheafOfModules.overFunctor R (q.X i)).mapIso e).hom)) h₁

end AlgebraicGeometry.SheafOfModules
