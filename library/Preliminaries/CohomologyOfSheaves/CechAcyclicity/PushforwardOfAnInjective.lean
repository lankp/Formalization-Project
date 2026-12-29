/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/PushforwardOfAnInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Functors.Module.EnoughInjectives

/-!
# Pushforwards of injective modules are acyclic for sections

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `I` be an injective `O_X`-module.
Then `f_* I` is right acyclic for sections over every open subset of `Y`, and its
positive-degree Čech cohomology vanishes for every open covering of `Y`.

## Main definitions

No new definitions are introduced.

## Main results

* `pushforward_injective_rightAcyclic` gives right acyclicity for sections over every open
  subset. This is part (2) of the tag and is proved unconditionally.

## Implementation notes

Pushforward is the existing `RingedSpaceModuleAdjunction.modulePushforward`, and sections
over an open are the existing `SheafOfModules.evaluation` functor. The category of sheaves
of modules is Grothendieck abelian, hence has enough injectives, so the right derived
functor exists without any additional hypothesis.

The common engine is `modulePushforward_underlying_isFlasque`: the underlying abelian sheaf
of `f_* I` is flasque, because restriction maps of `I` are surjective by
`injective_restriction_surjective` and pushforward is computed by taking preimages of
opens. Part (2) then follows from `rightAcyclic_evaluation_of_isFlasque`.

Part (1) is stated with the Čech acyclicity of flasque abelian sheaves — Stacks Tag 09SZ —
as an explicit hypothesis `hFlasqueCech`, rather than tagged as a formalization of the
tag. That input is not yet available in this development, so the unconditional form of
part (1) is not proved here; discharging `hFlasqueCech` with 09SZ turns this result into
part (1) verbatim.

## References

* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace DCAG.Cohomology.PushforwardAcyclic

attribute [local instance] HasDerivedCategory.standard

/-- Sheaves of modules on a ringed space form an abelian category. -/
local instance sheafOfModules_abelian (X : RingedSpace.{u, u}) :
    Abelian (SheafOfModules.{u} (structureSheafRing X)) := inferInstance

/-- The underlying abelian sheaf of the pushforward of an injective module is flasque. -/
@[ega "0 12.1.7" "partial", ega "0 12.2.4" "partial"]
theorem modulePushforward_underlying_isFlasque
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (I : SheafOfModules.{u} (structureSheafRing X)) [Injective I] :
    TopCat.Presheaf.IsFlasque (X := TopCat.of Y.carrier)
      ((SheafOfModules.toSheaf (structureSheafRing Y)).obj
        ((RingedSpaceModuleAdjunction.modulePushforward f).obj I)).obj := by
  refine ⟨fun {U V} i => (AddCommGrpCat.epi_iff_surjective _).2 fun s => ?_⟩
  have hY : V.unop ≤ U.unop := leOfHom i.unop
  have hX : ((RingedSpaceModuleAdjunction.opensMap f).obj V.unop) ≤
      ((RingedSpaceModuleAdjunction.opensMap f).obj U.unop) := fun _ hx => hY hx
  obtain ⟨t, ht⟩ := InjectiveRestriction.injective_restriction_surjective
    (structureSheafRing X) I hX s
  refine ⟨t, ?_⟩
  change (I.val.presheaf.map
    (((RingedSpaceModuleAdjunction.opensMap f).map (homOfLE hY)).op)) t = s
  simpa [RingedSpaceModuleAdjunction.modulePushforward,
    RingedSpaceModuleAdjunction.structureSheafHom] using ht

/-- **Stacks 01EX, part (2).** The pushforward of an injective module is right acyclic for
the sections functor on every open subset. -/
@[stacks 01EX "part (2)"]
public theorem pushforward_injective_rightAcyclic
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (I : SheafOfModules.{u} (structureSheafRing X)) [Injective I]
    (V : Opens Y.carrier) :
    (SheafOfModules.evaluation (structureSheafRing Y) (op V)).rightAcyclic
      ((RingedSpaceModuleAdjunction.modulePushforward f).obj I) := by
  let R := structureSheafRing Y
  let P := (RingedSpaceModuleAdjunction.modulePushforward f).obj I
  let ev := SheafOfModules.evaluation R (op V)
  let : ev.Additive := DCAG.Cohomology.FlasqueAcyclic.evaluation_additive R (op V)
  let : (ev.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (SheafOfModules R)) :=
    Functor.HasRightDerivedFunctor.mk' ev.rightDerivedFunctorPlus ev.rightDerivedFunctorPlusUnith
  exact DCAG.Cohomology.FlasqueAcyclic.rightAcyclic_evaluation_of_isFlasque R P V
    (modulePushforward_underlying_isFlasque f I)

end DCAG.Cohomology.PushforwardAcyclic

end

end
