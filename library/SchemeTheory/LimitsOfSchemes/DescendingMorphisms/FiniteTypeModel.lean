/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/FiniteTypeModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.NoetherianSystem
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Finite type models over a limit of Noetherian schemes

Let `S = lim S_i` be a limit of Noetherian schemes with affine transition morphisms. A good diagram
for `X ⟶ S` is a scheme `W` of finite type over a stage `S_i` with a closed immersion of `X` into
`S ×_{S_i} W`.

## Main definitions

* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram`: a good diagram.
* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.induced`: its morphism `X ⟶ S ×_{S_i} W`.

## Main results

* `AlgebraicGeometry.LimitNoetherianSituation.nonempty_goodDiagram_of_isClosedImmersion`: a closed
  immersion into the base change of a finite-type model gives a good diagram.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

namespace LimitNoetherianSituation

section Situation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  (D : LimitNoetherianSituation.{v, u} I)

/-- The transition morphisms of a limit-Noetherian situation are affine. -/
instance isAffineHom_system_map {i j : Iᵒᵖ} (g : i ⟶ j) : IsAffineHom (D.system.map g) :=
  D.transition_affine g

/-- Every scheme of a limit-Noetherian situation is Noetherian. -/
instance isNoetherian_system_obj (i : Iᵒᵖ) : IsNoetherian (D.system.obj i) :=
  D.noetherian i.unop

/-- Every projection `S ⟶ S_i` out of the limit of a limit-Noetherian situation is affine. -/
theorem isAffineHom_limitCone_π (i : Iᵒᵖ) : IsAffineHom (D.limitCone.π.app i) :=
  EventualLimit.isAffineHom_π_app D.system D.limitCone D.isLimit i

/-- The limit of a limit-Noetherian situation is quasi-compact. -/
theorem compactSpace_limitScheme [EssentiallySmall.{u} I] : CompactSpace D.limitScheme := by
  have : InitiallySmall.{u} Iᵒᵖ := initiallySmall_of_essentiallySmall Iᵒᵖ
  exact Scheme.compactSpace_of_isLimit_of_initiallySmall D.system D.limitCone D.isLimit

/-- The limit of a limit-Noetherian situation is quasi-separated. -/
theorem quasiSeparatedSpace_limitScheme :
    QuasiSeparatedSpace D.limitScheme := by
  obtain ⟨i⟩ : Nonempty Iᵒᵖ := inferInstance
  have hπ : IsAffineHom (D.limitCone.π.app i) := D.isAffineHom_limitCone_π i
  have : QuasiSeparated (D.limitCone.π.app i ≫ terminal.from (D.system.obj i)) :=
    inferInstance
  refine (quasiSeparatedSpace_iff_quasiSeparated D.limitScheme).2 ?_
  simpa using this

/-- A scheme quasi-compact over the limit of a limit-Noetherian situation is quasi-compact. -/
theorem compactSpace_of_quasiCompact_toLimitScheme [EssentiallySmall.{u} I] {X : Scheme.{u}}
    (f : X ⟶ D.limitScheme) [QuasiCompact f] : CompactSpace X :=
  have := D.compactSpace_limitScheme
  QuasiCompact.compactSpace_of_compactSpace f

/-- A scheme quasi-separated over the limit of a limit-Noetherian situation is quasi-separated. -/
theorem quasiSeparatedSpace_of_quasiSeparated_toLimitScheme [EssentiallySmall.{u} I]
    {X : Scheme.{u}} (f : X ⟶ D.limitScheme) [QuasiSeparated f] : QuasiSeparatedSpace X :=
  have := D.quasiSeparatedSpace_limitScheme
  AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated f

end Situation

/-- A diagram `X ⟶ W ⟶ S_i` over `S ⟶ S_i` in which `W ⟶ S_i` is of finite type and the induced map
`X ⟶ S ×_{S_i} W` is a closed immersion. -/
structure GoodDiagram {I : Type v} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : LimitNoetherianSituation.{v, u} I)
    {X : Scheme.{u}} (f : X ⟶ D.limitScheme) where
  /-- The stage `i` over which the model is defined. -/
  index : I
  /-- The finite-type model over `S_i`. -/
  W : Scheme.{u}
  /-- The structure morphism `W ⟶ S_i`. -/
  modelMap : W ⟶ D.system.obj (op index)
  /-- The horizontal morphism `X ⟶ W`. -/
  toModel : X ⟶ W
  /-- The square with vertical maps `f` and `modelMap` commutes. -/
  commutes : f ≫ D.limitCone.π.app (op index) = toModel ≫ modelMap
  /-- The model is locally of finite type over `S_i`. -/
  locallyOfFiniteType : LocallyOfFiniteType modelMap
  /-- The model morphism is quasi-compact, so it is of finite type. -/
  quasiCompact : QuasiCompact modelMap
  /-- The induced morphism from `X` to the base change of the model is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion (pullback.lift f toModel commutes)

namespace GoodDiagram

/-- The morphism `X ⟶ S ×_{S_i} W` induced by a good diagram. -/
noncomputable abbrev induced {I : Type v} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] {D : LimitNoetherianSituation.{v, u} I}
    {X : Scheme.{u}} {f : X ⟶ D.limitScheme} (G : GoodDiagram D f) :
    X ⟶ pullback (D.limitCone.π.app (op G.index)) G.modelMap :=
  pullback.lift f G.toModel G.commutes

end GoodDiagram

section Construction

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  (D : LimitNoetherianSituation.{v, u} I) {X : Scheme.{u}} {f : X ⟶ D.limitScheme}

/-- A closed immersion of `X` into the base change of a finite-type model over a stage of the
system, compatible with `f`, yields a good diagram. -/
theorem nonempty_goodDiagram_of_isClosedImmersion (j : I) {W : Scheme.{u}}
    (w : W ⟶ D.system.obj (op j)) (hw₁ : LocallyOfFiniteType w) (hw₂ : QuasiCompact w)
    (g : X ⟶ pullback (D.limitCone.π.app (op j)) w) (hg : IsClosedImmersion g)
    (hgf : g ≫ pullback.fst (D.limitCone.π.app (op j)) w = f) :
    Nonempty (GoodDiagram D f) := by
  have hcomm : f ≫ D.limitCone.π.app (op j) =
      (g ≫ pullback.snd (D.limitCone.π.app (op j)) w) ≫ w := by
    rw [← hgf, Category.assoc, Category.assoc, pullback.condition]
  have hlift : pullback.lift f (g ≫ pullback.snd (D.limitCone.π.app (op j)) w) hcomm = g := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hgf]
    · rw [pullback.lift_snd]
  refine ⟨⟨j, W, w, g ≫ pullback.snd _ _, hcomm, hw₁, hw₂, ?_⟩⟩
  rw [hlift]
  exact hg

end Construction

end LimitNoetherianSituation

end AlgebraicGeometry
