/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineClosedUnion/TwistedUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.AmpleReducedDimensionOne.ExtensionByZero
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# The twisted unit is the unit of `i^* ⊣ i_*`

`DCAG.AlgebraicGeometry.F3b.AffineClosedUnion.TwistedSections` builds, for a closed
immersion `i : Z ⟶ X` of schemes and a sheaf of `𝒪_X`-modules `L`, a canonical map

`DCAG.AffineClosedUnion.twistedUnit i L : L ⟶ i_*(i^*L)`

as the twist by `L` of the comparison `𝒪_X ⟶ i_*𝒪_Z`, conjugated by the left unit constraint of
the sheaf tensor product and by the projection formula at `i`.  It is the canonical map by
construction, but nothing there identifies it with
`(AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L`, and until that
identification is available a consumer cannot read its sections as restriction.  This file
proves it.

## The route

Transposing under `i^* ⊣ i_*` is what makes the computation finite.  Writing `η` for the unit of
that adjunction, `ε : i^*𝒪_X ⟶ 𝒪_Z` for Mathlib's `SheafOfModules.pullbackObjUnitToUnit`, `λ` for
the left unit constraint and `c` for the pullback tensor comparison of [Stacks, Tag 01CD]:

1. the comparison `𝒪_X ⟶ i_*𝒪_Z` is `η_{𝒪_X} ≫ i_*ε`
   (`DCAG.AffineProjectionFormula.unitToPushforwardStructure_eq`), because Mathlib defines `ε`
   as its adjoint transpose;
2. tensoring that factorisation with `L` and composing with the projection formula, naturality
   of the projection-formula map in its first argument
   (`DCAG.AffineProjectionFormula.projectionFormulaMap_natural`) moves `i_*ε` past it, and
   its compatibility with the tensorized unit
   (`DCAG.AffineProjectionFormula.projectionFormulaMap_natural_unit`) turns what is left into
   the adjoint transpose of `c`;
3. so the whole composite is the transpose of `c ≫ (ε ⊗ 𝟙) ≫ λ`, and the claim becomes the one
   piece of actual coherence: **the pullback tensor comparison is compatible with the left unit
   constraints and with `ε`.**  That is
   `DCAG.AffineProjectionFormula.comparisonTranspose_comp_structureUnitor`, and it is proved on
   sections: a morphism out of a sheaf tensor product is determined by its effect on the
   sheafification-unit images of pure tensors, and on `x ⊗ y` both sides are `i^♯x · η y`.

Step 3 is where the two inputs quoted in `TwistedSections` are used:
`DCAG.RingedSpace.comparisonTranspose_unit_tmul` for the left side and
`DCAG.RingedSpace.pullbackUnit_smul` for the right, with Mathlib's
`SheafOfModules.unitToPushforwardObjUnit_val_app_apply` identifying `ε` of a pulled-back section
with the image of the section under `i^♯`.

Steps 1-3 need no hypothesis on `i` at all and are stated here for an arbitrary morphism of
ringed spaces; only `DCAG.AffineClosedUnion.twistedUnit` itself, whose definition uses the
projection formula as an *isomorphism*, needs `i` to be a closed immersion.

## Implementation notes

**Instance search is not the obstacle here, and that is worth recording because it is where the
cost of the `TwistedSections` construction actually sat.**  There the right-adjointness of
`i_*` at the `AlgebraicGeometry.Scheme.Modules` spelling had to be supplied by hand; at the
`RingedSpaceModuleAdjunction.structureSheafHom` spelling it is found, through Mathlib's
`SheafOfModules.instIsRightAdjointPushforward`.  Concretely, with
`φ = AlgebraicGeometry.Scheme.Hom.toRingCatSheafHom i`,
`SheafOfModules.pullbackObjUnitToUnit φ` dies with `synthInstanceFailed` on
`(SheafOfModules.pushforward φ).IsRightAdjoint`; with `φ = structureSheafHom f` for a morphism
of ringed spaces it elaborates with nothing supplied.  So everything below is stated for a
morphism of ringed spaces, and no local instance is declared.

What *is* an obstacle is elaboration across two spellings of the structure sheaf of rings; the
crossing is free for conversion and not for elaboration.  `DCAG.RingedSpace.structureRingSheaf`
is a
reducible abbreviation, so `(structureRingSheaf W).obj.obj U` carries the `CommRing` instance the
`TensorProduct` lemmas need; `structureSheafRing` — the spelling
`RingedSpaceModuleAdjunction.structureSheafHom`, hence Mathlib's
`SheafOfModules.unitToPushforwardObjUnit`, is typed at — is a semireducible definition and does
not.  The instance is found for the first and not for the second, and a `rw` by a
product-category identity whose two sides were elaborated at the two spellings fails with
*"the target expression is not type-correct under the `implicit` transparency level"*.  The cure
is the usual one, a declared return type:
`DCAG.AffineProjectionFormula.unitToPushforwardStructure` is Mathlib's morphism with its
codomain declared at the `structureRingSheaf` spelling, after which the rewrites below match at
that crossing.
Likewise `DCAG.AffineProjectionFormula.structureUnitor` declares the left unit constraint at
that spelling, and `DCAG.SheafOfModules.Invertible.tensorProductLeftUnitor`, stated over
`DCAG.SheafOfModules.TensorSheafification.structureSheaf`, is applied to it directly — no
  bridging declaration is written and
none is needed.

**A third spelling of the sheaf of rings arrives with the tensor bifunctor, and it decides how
the coherence below is proved.**  `DCAG.SheafOfModules.Tensor.sheafTensor` is a bifunctor over
`DCAG.SheafOfModules.Tensor.ringSheaf`, so the product-category argument of its uncurrying is
typed there and not at `structureRingSheaf`.  The two are definitionally equal, and
`Tensor.ringSheaf` is a semireducible definition, so any goal applying the uncurried bifunctor to
a pair built from `structureModule` — which is what the statement of
`tensorSheaf_map_unitToPushforwardStructure_comp_projection` already is — is type-correct at
`default` and not at the `implicit` transparency level that `rw` matches and checks motives at.
No reducibility attribute is declared for it: the proof is written forward instead, out of
`CategoryTheory.Category.assoc`, `CategoryTheory.Functor.map_comp` and `congrArg`, composed with
`Eq.trans`, all of which are checked at `default` transparency, so the transparency question
never arises.  The two steps that a rewrite would have performed inside the product category are
stated over `Tensor.ringSheaf` from the start, as the local `hsplit` and `hnatural`: each has the
uncurried bifunctor already applied, so its own elaboration fixes the seating, and it is proved
from `unitToPushforwardStructure_eq` and `projectionFormulaMap_natural` by `congrArg`.  This also
disposes of the `@[reassoc]` question: the reassociated variant of
`DCAG.AffineProjectionFormula.projectionFormulaMap_natural` is not used at all, the
unreassociated lemma being applied as a term and the composite associated by hand.

The scalar of the left unit constraint is handled by
`DCAG.AffineProjectionFormula.structureUnitor_tensorSheafUnit_tmul`, which generalises
`DCAG.SheafOfModules.Invertible.toSheafify_tensorProductLeftUnitor` from the unit
section to an arbitrary scalar; the scalar is carried across by
`DCAG.SheafOfModules.toUnit_smul` and `TensorProduct.smul_tmul`.  Its first tensor factor is
taken as a free variable together with an equation naming it, so that the lemma applies to the
two different closed terms the computation produces there without a rewrite having to find them.

## Main definitions

* `DCAG.AffineProjectionFormula.structureModule`: the structure sheaf as a sheaf of modules
  over itself, and `DCAG.AffineProjectionFormula.structureUnitor` the left unit constraint
  `𝒪_W ⊗ M ≅ M`, both at the `DCAG.RingedSpace.structureRingSheaf` spelling.
* `DCAG.AffineProjectionFormula.pullbackStructureComparison`: the canonical `f^*𝒪_X ⟶ 𝒪_Z`.
* `DCAG.AffineProjectionFormula.unitToPushforwardStructure`: the canonical `𝒪_X ⟶ f_*𝒪_Z`.

## Main results

* `DCAG.AffineProjectionFormula.comparisonTranspose_comp_structureUnitor`: **the coherence** of
  the pullback tensor comparison with the left unit constraints.
* `DCAG.AffineProjectionFormula.tensorSheaf_map_unitToPushforwardStructure_comp_projection`:
  the twisted comparison, for an arbitrary morphism of ringed spaces, equals the left unit
  constraint followed by the unit of `f^* ⊣ f_*`.
* `DCAG.AffineClosedUnion.twistedUnit_eq_unit`: **the obligation `TwistedSections` recorded.**
  `twistedUnit i L` is `(Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L`.
* `DCAG.AffineClosedUnion.existsUnique_unit_app_eq_zero_of_inf_eq_bot`: the vanishing form of
  the twisted square with the unit of the adjunction in place of `twistedUnit`, which is the form
  a consumer of [Stacks, Tag 09NX] can use.

No `@[stacks]` attribute is attached to anything here, for the reason `TwistedSections` gives: the
twisted square is the statement of no tag, and this is a coherence internal to its construction.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

attribute [local implicit_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf TopCat.Presheaf.IsSheaf PresheafOfModules.tensorObj
  DCAG.SheafOfModules.Tensor.ringSheaf

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open PresheafOfModules (Hom)
open scoped TensorProduct
open scoped CategoryTheory.Prod

universe u

namespace DCAG.AffineProjectionFormula

/-- The structure sheaf of a ringed space as a sheaf of modules over itself. -/
abbrev structureModule (W : RingedSpace.{u, u}) : SheafOfModules.{u} (structureRingSheaf W) :=
  SheafOfModules.unit (structureRingSheaf W)

section RingedSpace

variable {X Z : RingedSpace.{u, u}} (f : Z ⟶ X)

/-- The canonical map `f^*𝒪_X ⟶ 𝒪_Z` for a morphism of ringed spaces: Mathlib's
`SheafOfModules.pullbackObjUnitToUnit`, which is the adjoint transpose of `𝒪_X ⟶ f_*𝒪_Z`. -/
def pullbackStructureComparison :
    (pullbackFunctor f).obj (structureModule X) ⟶ structureModule Z :=
  SheafOfModules.pullbackObjUnitToUnit.{u} (structureSheafHom f)

/-- The canonical map `𝒪_X ⟶ f_*𝒪_Z` for a morphism of ringed spaces: Mathlib's
`SheafOfModules.unitToPushforwardObjUnit`, with its type declared at the
`DCAG.RingedSpace.structureRingSheaf` spelling. -/
def unitToPushforwardStructure :
    structureModule X ⟶ (pushforwardFunctor f).obj (structureModule Z) :=
  SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f)

/-- The canonical `𝒪_X ⟶ f_*𝒪_Z` factors through the unit of `f^* ⊣ f_*`, because Mathlib
defines `f^*𝒪_X ⟶ 𝒪_Z` as its adjoint transpose. -/
theorem unitToPushforwardStructure_eq :
    unitToPushforwardStructure f = (pullbackAdjunction f).unit.app (structureModule X) ≫
        (pushforwardFunctor f).map (pullbackStructureComparison f) :=
  (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (structureSheafHom f)).symm.trans (Adjunction.homEquiv_unit ..)

/-- **`f^*𝒪_X ⟶ 𝒪_Z` carries a pulled-back section to the image of the section under `f^♯`.**
This is the section-level content of Mathlib's `unitToPushforwardObjUnit_val_app_apply`, read
through the factorisation above. -/
theorem pullbackStructureComparison_pullbackUnit (U : (Opens X.carrier)ᵒᵖ)
    (a : ToType ((structureModule X).val.obj U)) :
    Hom.app (pullbackStructureComparison f).val ((opensMap f).op.obj U)
        (pullbackUnit f (structureModule X) U a) =
      DCAG.SheafOfModules.toUnit _ (sharp f U a) :=
  (PresheafOfModules.hom_congr_apply
    (congrArg (fun g : _ ⟶ _ => SheafOfModules.Hom.val g)
      (unitToPushforwardStructure_eq f)) U a).symm.trans
    (SheafOfModules.unitToPushforwardObjUnit_val_app_apply (structureSheafHom f) a)

end RingedSpace

section Coherence

variable {X Z : RingedSpace.{u, u}} (f : Z ⟶ X)

end Coherence

end DCAG.AffineProjectionFormula

namespace DCAG.AffineClosedUnion

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (L : X.Modules)

variable (I₁ I₂ : X.IdealSheafData)

end DCAG.AffineClosedUnion

end
