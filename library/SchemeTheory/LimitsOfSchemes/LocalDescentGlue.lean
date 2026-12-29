/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescentGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic

/-!
# Local descent data: from the affine case, to the overlaps, and glued

This file carries out the three steps of the Zariski glueing argument for
[Stacks Project, Tag 01ZR] (2) at the level of the localized canonical equation
`DCAG.AlgebraicGeometry.ModuleLimits.LocalDescent` of
`StacksFrontier/AlgebraicGeometry/ModuleLimits/LocalDescent.lean`:

* the equation that the **affine case** of the tag produces over an affine open of the stage,
  phrased for the restricted morphisms `AlgebraicGeometry.Scheme.Hom.resLE` which are the
  transitions of `AlgebraicGeometry.EventualLimit.preimageDiagram`, implies the localized
  equation — `localDescent_of_resLE_canonical_eq`, which is the pentagon
  `DCAG.AlgebraicGeometry.ModuleLimits.restrictFunctor_map_canHom` read on sections;
* two local descent data over the same open have **equal pullbacks to the limit** —
  `map_resLE_eq_of_localDescent`, which is the hypothesis that part (3) of the tag consumes in
  order to make them equal at a later stage;
* local descent data over an open covering which agree on the overlaps **glue** —
  `exists_canonical_eq_of_cover`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.pullbackSection_target_le`: pulling a section back
  commutes with shrinking the open of the target, at an arbitrary open of the source.

## Implementation notes

The three primed lemmas exist because the existing comparison lemmas are stated at the open
`U.ι ⁻¹ᵁ U'` of `U`, which is *equal* to an arbitrary open `U''` of `U` only when `U'` is taken
to be `U.ι ''ᵁ U''` — and then not definitionally.  Rather than transport, the primed versions
are deduced from the unprimed ones by `pullbackSection_target_le`, which absorbs the difference
into a restriction map.

Every proof here works in the `· .val.app (op U)` spelling and instantiates its rewrite rules
completely; a rule with a metavariable in a section argument does not match, because the
composite of a morphism of restrictions with a section of the ambient module is type-correct
only up to an unfolding unavailable at reducible transparency.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

section Target

/-- Restriction in the pushforward of a pullback is restriction along the preimage. -/
theorem pullback_pushforward_val_map {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    {U V : X.Opens} (i : U ⟶ V)
    (x : ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pushforward f).obj M).val.obj (op V)) :
    ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pushforward f).obj M).val.map i.op x
      = ((Scheme.Modules.pullback f).obj M).val.map ((Opens.map f.base).map i).op x := rfl

/-- **Pulling back a section commutes with shrinking the open of the target**, at an arbitrary
open of the source.  `DCAG.Conormal.pullbackSection_restrict` is the case where the open of
the source is the whole preimage, and
`DCAG.AlgebraicGeometry.ModuleLimits.pullbackSection_shrink` shrinks the open of the source
instead. -/
theorem pullbackSection_target_le {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    {U U' : X.Opens} (hU : U' ≤ U) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (h' : W ≤ f ⁻¹ᵁ U')
    (a : M.val.obj (op U)) :
    Scheme.Modules.pullbackSection f M U' W h' (M.val.map (homOfLE hU).op a)
      = Scheme.Modules.pullbackSection f M U W h a := by
  have hnat := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val (homOfLE hU).op a
  dsimp only [Functor.id_obj] at hnat
  unfold Scheme.Modules.pullbackSection
  rw [hnat,
    pullback_pushforward_val_map f M (homOfLE hU),
    ← PresheafOfModules.map_comp_apply ((Scheme.Modules.pullback f).obj M).val
      ((Opens.map f.base).map (homOfLE hU)).op (homOfLE h').op
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) a),
    PresheafOfModules.congr_map_apply ((Scheme.Modules.pullback f).obj M).val
      (Subsingleton.elim (((Opens.map f.base).map (homOfLE hU)).op ≫ (homOfLE h').op)
        (homOfLE h).op)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op U) a)]

end Target

end DCAG.AlgebraicGeometry.ModuleLimits

end
