/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/UnitsSheafInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.LocallyRingedSites.InverseImageLocalUnit
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.SitesAndSheaves.QuasiCompact.LocallySurjectiveTransfer

/-!
# The unit section of the inverse image of a sheaf of rings

Let `Φ` be a functor between categories of sheaves of sets that preserves finite products. It sends
a sheaf of rings `R` to a sheaf of rings.

## Main results

* `DCAG.Sheaves.LocalRingedness.terminalFrom_comp_ringOneHom_pullback`: the unit section of `Φ(R)`
  is the image of the unit section of `R`.

## References

* [Stacks Project, Tag 04KR](https://stacks.math.columbia.edu/tag/04KR)
* [Stacks Project, Tag 04HA](https://stacks.math.columbia.edu/tag/04HA)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.LocalRingedness

attribute [-instance]
  CategoryTheory.Limits.instHasBinaryProductObjOfPreservesLimitDiscreteWalkingPairPair

namespace DCAG.Sheaves.LocalRingedness

universe w w' v u v' u'

section Pullback

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  (Φ : Sheaf K (Type w') ⥤ Sheaf J (Type w)) [PreservesFiniteProducts Φ]
  (R : Sheaf K RingCat.{w'})

/-- The unit section of `Φ(R)` is the image of the unit section of `R`, for the canonical morphism
to the terminal object. -/
theorem terminalFrom_comp_ringOneHom_pullback :
    terminal.from (Φ.obj (⊤_ (Sheaf K (Type w')))) ≫
        Sheaf.ringOneHom (pullbackRingSheaf J Φ R) =
      Φ.map (Sheaf.ringOneHom R) := by
  refine Sheaf.hom_ext_sections fun Z t ↦ ?_
  rw [Functor.map_comp_apply, Functor.map_terminalFrom_apply]
  refine (ringOneObj_pullback J Φ R Z).trans ?_
  exact congrArg ((Φ ⋙ Sheaf.sectionsFunctor J Z).map (Sheaf.ringOneHom R))
    (Subsingleton.elim (α := (Φ ⋙ Sheaf.sectionsFunctor J Z).obj
      (⊤_ (Sheaf K (Type w')))) default t)

end Pullback

end DCAG.Sheaves.LocalRingedness

end
