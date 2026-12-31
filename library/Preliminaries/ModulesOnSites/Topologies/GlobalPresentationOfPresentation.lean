/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/GlobalPresentationOfPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# A presentation of a sheaf of modules gives a global presentation

## Main results

* `SheafOfModules.HasGlobalPresentation.of_presentation_of_preservesColimits`: this statement, if
  the lift of sheaves of modules to a larger universe preserves the colimits of the presentation.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01BD](https://stacks.math.columbia.edu/tag/01BD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t r v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  [HasSheafify J AddCommGrpCat.{r}] [J.WEqualsLocallyBijective AddCommGrpCat.{r}]

/-- A coproduct of copies of an object indexed by `I` is a coproduct indexed by the lift of `I`. -/
private noncomputable def isColimitCofanULift {I : Type r} {D : Type*} [Category* D] {O T : D}
    {ι : I → (O ⟶ T)} (h : IsColimit (Cofan.mk T ι)) :
    IsColimit (Cofan.mk (f := fun _ : ULift.{t, r} I => O) T fun i => ι i.down) := by
  refine Cofan.IsColimit.mk _
    (fun s => Cofan.IsColimit.desc h fun i => s.inj (ULift.up i)) (fun s i => ?_)
    (fun s n hn => ?_)
  · exact Cofan.IsColimit.fac h (fun j => s.inj (ULift.up j)) i.down
  · refine Cofan.IsColimit.hom_ext h _ _ fun i => ?_
    exact (hn (ULift.up i)).trans (Cofan.IsColimit.fac h (fun j => s.inj (ULift.up j)) i).symm

/-- A sheaf of modules with a `SheafOfModules.Presentation` has a global presentation, if the lift
to a larger universe preserves the colimits of the presentation. -/
public theorem HasGlobalPresentation.of_presentation_of_preservesColimits
    {M : SheafOfModules.{r} R}
    (hU : PreservesColimitsOfSize.{r, r}
      (uliftForPresentationFunctor.{u, v, r, r, max u v r} (R := R)))
    (P : M.Presentation) : M.HasGlobalPresentation := by
  let U : SheafOfModules.{r} R ⥤ SheafOfModules.{max u v r} R :=
    uliftForPresentationFunctor.{u, v, r, r, max u v r} (R := R)
  let : PreservesColimitsOfSize.{r, r} U := hU
  let : PreservesColimitsOfSize.{0, 0} U := preservesColimitsOfSize_shrink U
  set g : free P.generators.I ⟶ M := P.generators.π with hg
  set f : free P.relations.I ⟶ free P.generators.I :=
    (freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π with hf
  have hfg : f ≫ g = 0 := by simp [hf, hg]
  have hcoker : IsColimit (CokernelCofork.ofπ (f := f) g hfg) := P.isColimit
  have hab : U.map f ≫ U.map g = 0 := by
    rw [← Functor.map_comp, hfg, Functor.map_zero]
  have hbcoker : IsColimit (CokernelCofork.ofπ (U.map g) hab) :=
    (CokernelCofork.ofπ (f := f) g hfg).mapIsColimit hcoker U
  have hfree (I : Type r) : IsColimit (Cofan.mk (f := fun _ : ULift.{max u v r, r} I => _)
      (U.obj (free I)) fun i => U.map (ιFree i.down)) :=
    isColimitCofanULift ((Cofan.isColimitMapCoconeEquiv U _ (Cofan.mk (free I) ιFree)).toFun
      (isColimitOfPreserves U (isColimitFreeCofan I)))
  exact ⟨ULift.{max u v r, r} P.generators.I, ULift.{max u v r, r} P.relations.I,
    U.obj (free P.generators.I), U.obj (free P.relations.I),
    (fun i => U.map (ιFree i.down)), (fun k => U.map (ιFree k.down)),
    ⟨hfree _⟩, ⟨hfree _⟩,
    U.map f, U.map g, hab, ⟨hbcoker⟩⟩

end SheafOfModules

end
