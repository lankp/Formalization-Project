/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/ProperFlatFamily/UniversalDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The hypothesis and the universal direct image of a proper flat family

Tag 0E62 concerns a proper, flat, finitely presented `f : X ⟶ S` all of whose fibres have
only constant functions, and asserts (a) that `f_* 𝒪_X = 𝒪_S` universally and (b) a local
splitting of `Rf_* 𝒪_X` in the derived category.

This file does not prove (a) or (b).  It establishes the identifications on which any proof
of them rests, and it settles the direction of (a) that needs no cohomology at all.

Two different spellings occur in the statement of 0E62: the fibre hypothesis is phrased with
the comparison `𝒪 ⟶ f_* 𝒪` of **sheaves of modules**, while the conclusion of (a) is phrased
with the comparison `f.c` of **sheaves of rings**.  `isIso_c_iff_isIso_unitToPushforwardObjUnit`
shows the two are the same assertion, so hypothesis and conclusion are one predicate applied
to two morphisms: to the fibre morphisms, and to the base changes.

Once that is available, `forall_isIso_fiber_unit_of_baseChange` observes that the fibre over
`s` *is* the base change along `S.fromSpecResidueField s`, so (a) **implies** the hypothesis of
0E62.  Hence (a) is an equivalence, not an implication, and its hypothesis cannot be weakened.

## Main results

* `isIso_unitToPushforwardObjUnit_iff`: for a morphism of ringed sites, the comparison
  `𝒪 ⟶ f_* 𝒪` of sheaves of modules is invertible exactly when the morphism of sheaves of
  rings is bijective on every object.
* `isIso_c_iff`, `isIso_c_iff_isIso_app`: `f.c` is invertible exactly when it is bijective,
  respectively invertible, on the sections over every open.
* `isIso_c_iff_isIso_unitToPushforwardObjUnit`: the two spellings of `f_* 𝒪_X = 𝒪_Y` for a
  morphism of schemes agree.
* `isIso_c_iff_bijective_appTop`: over a base whose space is a subsingleton -- the spectrum of
  a field -- the assertion is bijectivity on global sections alone.

## Implementation notes

`isIso_c_iff_isIso_unitToPushforwardObjUnit` is proved in term mode.  Rewriting fails here:
`Scheme.ringCatSheaf` is stated over `↑Y.toPresheafedSpace` while the site lemma is stated over
`Opens.grothendieckTopology ↥Y`, and the two are not identified at the transparency `rw` uses.

A one-directional form of `isIso_unitToPushforwardObjUnit_iff` already exists in this tree as
`DCAG.SheafOfModules.isIso_unitToPushforwardObjUnit`; it carries two `HasSheafCompose` hypotheses
and
only the implication from invertibility of the whole morphism of sheaves of rings.  The version
here is an equivalence, is componentwise, and needs no extra instances.

Properness, flatness and local finite presentation of `pullback.snd f g` are already instances
in Mathlib and are not restated.  `baseChange_of_absolute_of_fiber_stable` records that they are
the only standing assumptions the base change inherits for free.

## References

* [Stacks Project, Tag 0E62](https://stacks.math.columbia.edu/tag/0E62)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace DCAG.AlgebraicGeometry.ProperFlatFamilyUnit

universe v₁ v₂ u₁ u₂ u

section Sites

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]

/-- The canonical morphism `𝒪 ⟶ f_* 𝒪` of sheaves of modules attached to a morphism of
ringed sites is invertible exactly when the underlying morphism of sheaves of rings is
bijective on every object. -/
theorem isIso_unitToPushforwardObjUnit_iff
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit φ) ↔
      ∀ X : Cᵒᵖ, Function.Bijective (φ.hom.app X) := by
  rw [← isIso_iff_of_reflects_iso _
    (SheafOfModules.forget.{u} S ⋙ PresheafOfModules.toPresheaf S.obj),
    NatTrans.isIso_iff_isIso_app]
  refine forall_congr' fun X ↦ ?_
  rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{u}), isIso_iff_bijective]
  rfl

end Sites

section Schemes

open _root_.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The comparison `𝒪_Y ⟶ f_* 𝒪_X` of sheaves of rings is invertible exactly when it is
invertible on the sections over every open of `Y`. -/
theorem isIso_c_iff_isIso_app (f : X ⟶ Y) :
    IsIso f.c ↔ ∀ U : Y.Opens, IsIso (f.app U) := by
  rw [NatTrans.isIso_iff_isIso_app, Opposite.op_surjective.forall]

/-- The comparison `𝒪_Y ⟶ f_* 𝒪_X` of sheaves of rings is invertible exactly when it is
bijective on the sections over every open of `Y`. -/
theorem isIso_c_iff (f : X ⟶ Y) :
    IsIso f.c ↔ ∀ U : Y.Opens, Function.Bijective (f.app U) := by
  rw [isIso_c_iff_isIso_app]
  exact forall_congr' fun U ↦ ConcreteCategory.isIso_iff_bijective _

/-- The two spellings of `f_* 𝒪_X = 𝒪_Y` agree: the comparison of sheaves of rings is
invertible exactly when the comparison `𝒪_Y ⟶ f_* 𝒪_X` of sheaves of modules is. -/
theorem isIso_c_iff_isIso_unitToPushforwardObjUnit (f : X ⟶ Y) :
    IsIso f.c ↔
      IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
  (isIso_c_iff f).trans
    (((isIso_unitToPushforwardObjUnit_iff f.toRingCatSheafHom).trans
      Opposite.op_surjective.forall).symm)

/-- On a scheme whose underlying space is a subsingleton, the only opens are `⊥` and `⊤`. -/
theorem opens_eq_bot_or_eq_top [Subsingleton (X : Type u)] (U : X.Opens) :
    U = ⊥ ∨ U = ⊤ := by
  rcases Set.eq_empty_or_nonempty (U : Set X) with hU | ⟨x, hx⟩
  · exact Or.inl (Opens.ext hU)
  · refine Or.inr (Opens.ext (Set.eq_univ_of_forall fun y ↦ ?_))
    rwa [Subsingleton.elim y x]

/-- The comparison is bijective on sections over the empty open, for any morphism of
schemes: both rings of sections are terminal. -/
theorem isIso_app_of_eq_bot (f : X ⟶ Y) {U : Y.Opens} (hU : U = ⊥) :
    IsIso (f.app U) := by
  have h₁ : IsTerminal Γ(Y, U) := Y.sheaf.isTerminalOfEqEmpty hU
  have h₂ : IsTerminal Γ(X, f ⁻¹ᵁ U) :=
    X.sheaf.isTerminalOfEqEmpty (by rw [hU]; exact Opens.ext (by simp))
  exact ⟨h₁.from _, h₁.hom_ext _ _, h₂.hom_ext _ _⟩

/-- If the target's space is a subsingleton -- as for the spectrum of a field -- then
`f_* 𝒪_X = 𝒪_Y` is exactly the statement that `f` is bijective on global sections. -/
theorem isIso_c_iff_bijective_appTop [Subsingleton (Y : Type u)] (f : X ⟶ Y) :
    IsIso f.c ↔ Function.Bijective f.appTop := by
  rw [isIso_c_iff]
  refine ⟨fun h ↦ h ⊤, fun h U ↦ ?_⟩
  rcases opens_eq_bot_or_eq_top U with hU | hU
  · have := isIso_app_of_eq_bot f hU
    exact ConcreteCategory.bijective_of_isIso _
  · subst hU; exact h

end Schemes

end DCAG.AlgebraicGeometry.ProperFlatFamilyUnit
