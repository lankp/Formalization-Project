/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedPushforward/RestrictUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange

/-!
# Base change of the restriction `M ⟶ i_* i^* M` along an open immersion

Let `i : Z ⟶ X` be a morphism of schemes, `V` an open of `X` and `i ∣_ V : i ⁻¹ᵁ V ⟶ V` the
base change of `i` along the inclusion of `V`. For an `𝒪_X`-module `M` there are two
restrictions of `M` to the data over `V`: the unit `M ⟶ i_* i^* M` of `i^* ⊣ i_*`, read over
opens of `V`, and the unit `M|_V ⟶ (i ∣_ V)_* (i ∣_ V)^* (M|_V)` of the base-changed morphism.
This file proves that the two agree.

## Implementation notes

The two sides of `unit_pullbackRestrictIso` are the units of two adjunctions with the *same*
right adjoint `((i ⁻¹ᵁ V).ι ≫ i)_*`, and `pullbackRestrictIso` is by definition the comparison
`CategoryTheory.Adjunction.leftAdjointUniq` of their left adjoints, so the comparison is
`CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app` and costs nothing. All the work is in
reading it on sections.

Four factors separate the two units from the two statements about sections, and each is
invertible over an open `W ≤ V`:

* the unit of `AlgebraicGeometry.Scheme.Modules.restrictAdjunction` at an open immersion `f` is,
  on sections over `U`, the restriction map of the module along `f ''ᵁ f ⁻¹ᵁ U ≤ U`
  (`AlgebraicGeometry.Scheme.Modules.restrictAdjunction_unit_app_app`), and those two opens are
  *equal* when `U` lies inside the range of `f` — which is where the hypothesis `W ≤ V` is
  spent, through `i ⁻¹ᵁ W ≤ i ⁻¹ᵁ V`;
* `AlgebraicGeometry.Scheme.Modules.pushforwardComp`,
  `AlgebraicGeometry.Scheme.Modules.pushforwardCongr` and `pullbackRestrictIso` are
  isomorphisms, hence invertible on sections.

The opens of a scheme form a thin category, so a morphism between two opens that are equal is
invertible; that is `DCAG.AlgebraicGeometry.RestrictUnit.isIso_presheaf_map_of_eq` below, and
it is what turns the first item into an isomorphism on sections.

**Two elaboration frictions.**

First, sections of a sheaf of modules live in `AddCommGrp`, and the source of each composite
below has two spellings there — `Γ((i^* ⋙ i_*).obj M, W)` as the target of a morphism of
modules and `(i^* M).presheaf.obj (op (i ⁻¹ᵁ W))` as the source of the next factor. The two are
definitionally equal and not syntactically equal, so a composite written out by hand elaborates
but is *not* type-correct at `instance` transparency, and every later `rw` inside it fails with
`did not find an occurrence of the pattern`. So each decomposition is reached once, as a named
equation, and then used only through `ConcreteCategory.congr_hom` and
`CategoryTheory.ConcreteCategory.comp_apply` applied as *terms*.

Second, an `IsIso` hypothesis in the local context is not found by instance synthesis here, so
`CategoryTheory.ConcreteCategory.bijective_of_isIso` cannot be used directly. Everything goes
through `DCAG.AlgebraicGeometry.RestrictUnit.apply_eq_zero_iff_of_isIso`, which takes the
`IsIso` as an explicit argument.

No `@[stacks]` attribute is attached: this is a base-change compatibility of the adjunction
unit, not a numbered result of the Stacks project.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry DCAG.AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.RestrictUnit

/-! ### Invertibility helpers -/

/-- An invertible map of abelian groups kills only zero.  The invertibility is an explicit
argument: an `IsIso` hypothesis in the local context is not found by instance synthesis at the
spellings this file produces. -/
theorem apply_eq_zero_iff_of_isIso {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (hf : IsIso f) (x : A) :
    f x = 0 ↔ x = 0 := by
  have := hf
  exact ⟨fun h => (ConcreteCategory.bijective_of_isIso f).injective (h.trans (map_zero _).symm),
    fun h => by rw [h]; exact map_zero _⟩

/-- A morphism of sheaves of modules that is invertible is invertible on sections over every
open. -/
theorem isIso_iso_hom_app {Y : Scheme.{u}} {A B : Y.Modules} (e : A ≅ B) (W : Y.Opens) :
    IsIso (e.hom.app W) :=
  ⟨e.inv.app W, by rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app],
    by rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]⟩

/-- The restriction map of a sheaf of modules between two opens that are equal is invertible:
the opens of a scheme form a thin category, so that morphism is the transport along the
equality. -/
theorem isIso_presheaf_map_of_eq {Y : Scheme.{u}} (N : Y.Modules) {A B : (Y.Opens)ᵒᵖ}
    (f : A ⟶ B) (h : A = B) : IsIso (N.presheaf.map f) := by
  subst h
  rw [show f = 𝟙 A from Subsingleton.elim _ _, N.presheaf.map_id]
  infer_instance

/-- **The unit of `AlgebraicGeometry.Scheme.Modules.restrictAdjunction` is invertible on
sections over an open inside the range of the immersion.**  On sections it is the restriction
map along `f ''ᵁ f ⁻¹ᵁ U ≤ U`, and the two opens are equal there. -/
theorem isIso_restrictAdjunction_unit_app_app {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] (N : B.Modules) {U : B.Opens} (hU : U ≤ f.opensRange) :
    IsIso (((Scheme.Modules.restrictAdjunction f).unit.app N).app U) := by
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  refine isIso_presheaf_map_of_eq _ _ (congrArg op ?_)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hU]

end DCAG.AlgebraicGeometry.RestrictUnit

end
