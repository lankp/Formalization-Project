/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FiniteLocallyFreeOfRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# Finite locally free sheaves of modules of a fixed rank

## Main definitions

* `AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank`: every object has a covering family on
  whose members the sheaf of modules is a coproduct of `r` copies of the structure sheaf.

## Main results

* `AlgebraicGeometry.RingedSite.IsFiniteLocallyFreeOfRank.isFiniteLocallyFreeOnSite`: such a sheaf
  of modules is finite locally free.

## References

* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.RingedSite

universe u v w

/-- A sheaf of modules on a ringed site is finite locally free of rank `r` if every object has a
covering family on whose members it is a coproduct of `r` copies of the structure sheaf. -/
@[stacks 0409 "rank", ega "0 5.4.1" "rank n"]
abbrev IsFiniteLocallyFreeOfRank (X : RingedSite.{u, v, w})
    (F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (r : ℕ) : Prop :=
  ∀ U : X.C,
    ∃ (I : Type (max u v)) (V : I → X.C) (f : ∀ i, V i ⟶ U),
      (Sieve.ofArrows V f ∈ X.J U) ∧
        ∀ i : I,
          ∃ (ι : ∀ _ : Fin r,
              SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (V i)) ⟶
                F.over (V i)),
            Nonempty (IsColimit (Cofan.mk (F.over (V i)) ι))

/-- A sheaf of modules that is finite locally free of rank `r` is finite locally free. -/
theorem IsFiniteLocallyFreeOfRank.isFiniteLocallyFreeOnSite
    {X : RingedSite.{u, v, w}}
    {F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} {r : ℕ}
    (h : IsFiniteLocallyFreeOfRank X F r) :
    SheafOfModules.IsFiniteLocallyFreeOnSite F :=
  (SheafOfModules.isFiniteLocallyFreeOnSite_iff_exists_cover_isColimit F).mpr fun U => by
    obtain ⟨I, V, f, hf, hfree⟩ := h U
    exact ⟨I, V, f, hf, fun i => ⟨r, hfree i⟩⟩

end AlgebraicGeometry.RingedSite
