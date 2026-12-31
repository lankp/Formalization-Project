/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxFunctor/Stage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.LimitApproxFinish.StageLimits
public import SchemeTheory.LimitsOfSchemes.LimitApproxFunctor.Glue

/-!
# Glueing diagrams of schemes

Natural transformations `α : Dw ⟶ Dx` and `β : Dw ⟶ Dy` of diagrams of schemes whose components are
open immersions give a diagram whose value at `j` is `Dx.obj j` glued to `Dy.obj j` along `Dw.obj
j`.

## Main definitions

* `AlgebraicGeometry.gluePairFunctor`: the glued diagram.
* `AlgebraicGeometry.gluePairFunctorInl`, `AlgebraicGeometry.gluePairFunctorInr`: the open
  immersions of `Dx` and `Dy` into it.

## Main results

* `AlgebraicGeometry.isPullback_gluePairFunctorInl_app`,
  `AlgebraicGeometry.isPullback_gluePairFunctorInr_app`: `Dx.obj j` and `Dy.obj j` are the inverse
  images of `Dx.obj k` and `Dy.obj k`, if this holds for `Dw` in the other diagram.
* `AlgebraicGeometry.isAffineHom_gluePairFunctor_map`: the transition morphisms are affine if those
  of `Dx` and `Dy` are.
* `AlgebraicGeometry.locallyOfFiniteType_terminal_from_gluePairFunctor_obj`,
  `AlgebraicGeometry.quasiCompact_terminal_from_gluePairFunctor_obj`: the glued schemes are locally
  of finite type, or quasi-compact, if those of `Dx` and `Dy` are.

## References

* [Stacks Project, Tag 07RN](https://stacks.math.columbia.edu/tag/07RN)
* [Stacks Project, Tag 01JA](https://stacks.math.columbia.edu/tag/01JA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v w u

namespace AlgebraicGeometry

/-- In a cartesian square with open immersions as vertical morphisms, the upper open is the inverse
image of the lower one. -/
lemma preimage_opensRange_of_isPullback {A B A' B' : Scheme.{u}} {iA : A' ⟶ A} {iB : B' ⟶ B}
    [IsOpenImmersion iA] [IsOpenImmersion iB] {m : A ⟶ B} {m' : A' ⟶ B'}
    (h : IsPullback iA m' m iB) : m ⁻¹ᵁ iB.opensRange = iA.opensRange := by
  have : HasPullback m iB := h.hasPullback
  calc m ⁻¹ᵁ iB.opensRange
      = (pullback.fst m iB).opensRange := (Scheme.Hom.opensRange_pullbackFst iB m).symm
    _ = (h.isoPullback.hom ≫ pullback.fst m iB).opensRange :=
        (Scheme.Hom.opensRange_comp_of_isIso _ _).symm
    _ = iA.opensRange := by simp only [h.isoPullback_hom_fst]

section Functor

variable {J : Type w} [Category.{v} J] {Dw Dx Dy : J ⥤ Scheme.{u}} (α : Dw ⟶ Dx) (β : Dw ⟶ Dy)
  [∀ j, IsOpenImmersion (α.app j)] [∀ j, IsOpenImmersion (β.app j)]

/-- The diagram with values `Dx.obj j` glued to `Dy.obj j` along `Dw.obj j`. -/
@[simps obj]
noncomputable def gluePairFunctor : J ⥤ Scheme.{u} where
  obj j := Scheme.gluePair (α.app j) (β.app j)
  map {_ _} u := Scheme.gluePairMap (Dw.map u) (Dx.map u) (Dy.map u)
    (α.naturality u).symm (β.naturality u).symm
  map_id _ := Scheme.gluePair_hom_ext _ _ (by simp) (by simp)
  map_comp _ _ := Scheme.gluePair_hom_ext _ _ (by simp) (by simp)

/-- The value of `gluePairFunctor` on a morphism is the morphism of glueings. -/
@[simp]
lemma gluePairFunctor_map {j k : J} (u : j ⟶ k) :
    (gluePairFunctor α β).map u = Scheme.gluePairMap (Dw.map u) (Dx.map u) (Dy.map u)
      (α.naturality u).symm (β.naturality u).symm :=
  rfl

/-- The open immersion of `Dx` into the glued diagram. -/
noncomputable def gluePairFunctorInl : Dx ⟶ gluePairFunctor α β where
  app j := Scheme.gluePairInl (α.app j) (β.app j)
  naturality {_ _} u := (Scheme.gluePairInl_gluePairMap (Dw.map u) (Dx.map u) (Dy.map u)
    (α.naturality u).symm (β.naturality u).symm).symm

/-- The components of `gluePairFunctorInl`. -/
@[simp]
lemma gluePairFunctorInl_app (j : J) :
    (gluePairFunctorInl α β).app j = Scheme.gluePairInl (α.app j) (β.app j) := rfl

/-- The open immersion of `Dy` into the glued diagram. -/
noncomputable def gluePairFunctorInr : Dy ⟶ gluePairFunctor α β where
  app j := Scheme.gluePairInr (α.app j) (β.app j)
  naturality {_ _} u := (Scheme.gluePairInr_gluePairMap (Dw.map u) (Dx.map u) (Dy.map u)
    (α.naturality u).symm (β.naturality u).symm).symm

/-- The components of `gluePairFunctorInr`. -/
@[simp]
lemma gluePairFunctorInr_app (j : J) :
    (gluePairFunctorInr α β).app j = Scheme.gluePairInr (α.app j) (β.app j) := rfl

/-- The components of `gluePairFunctorInl` are open immersions. -/
instance isOpenImmersion_gluePairFunctorInl_app (j : J) :
    IsOpenImmersion ((gluePairFunctorInl α β).app j) :=
  inferInstanceAs (IsOpenImmersion (Scheme.gluePairInl (α.app j) (β.app j)))

/-- The components of `gluePairFunctorInr` are open immersions. -/
instance isOpenImmersion_gluePairFunctorInr_app (j : J) :
    IsOpenImmersion ((gluePairFunctorInr α β).app j) :=
  inferInstanceAs (IsOpenImmersion (Scheme.gluePairInr (α.app j) (β.app j)))

variable (hα : ∀ ⦃j k : J⦄ (u : j ⟶ k), Dx.map u ⁻¹ᵁ (α.app k).opensRange = (α.app j).opensRange)
  (hβ : ∀ ⦃j k : J⦄ (u : j ⟶ k), Dy.map u ⁻¹ᵁ (β.app k).opensRange = (β.app j).opensRange)

include hβ in
/-- `Dx.obj j` is the inverse image of `Dx.obj k` in the glued diagram. -/
lemma isPullback_gluePairFunctorInl_app ⦃j k : J⦄ (u : j ⟶ k) :
    IsPullback (Dx.map u) ((gluePairFunctorInl α β).app j)
      ((gluePairFunctorInl α β).app k) ((gluePairFunctor α β).map u) :=
  Scheme.isPullback_gluePairInl_gluePairMap (Dw.map u) (Dx.map u) (Dy.map u)
    (α.naturality u).symm (β.naturality u).symm (hβ u)

include hα in
/-- `Dy.obj j` is the inverse image of `Dy.obj k` in the glued diagram. -/
lemma isPullback_gluePairFunctorInr_app ⦃j k : J⦄ (u : j ⟶ k) :
    IsPullback (Dy.map u) ((gluePairFunctorInr α β).app j)
      ((gluePairFunctorInr α β).app k) ((gluePairFunctor α β).map u) :=
  Scheme.isPullback_gluePairInr_gluePairMap (Dw.map u) (Dx.map u) (Dy.map u)
    (α.naturality u).symm (β.naturality u).symm (hα u)

include hα hβ in
/-- The transition morphisms of the glued diagram are affine if those of `Dx` and `Dy` are. -/
lemma isAffineHom_gluePairFunctor_map
    [∀ {j k : J} (u : j ⟶ k), IsAffineHom (Dx.map u)]
    [∀ {j k : J} (u : j ⟶ k), IsAffineHom (Dy.map u)] {j k : J} (u : j ⟶ k) :
    IsAffineHom ((gluePairFunctor α β).map u) :=
  Scheme.isAffineHom_gluePairMap (Dw.map u) (Dx.map u) (Dy.map u)
    (α.naturality u).symm (β.naturality u).symm (hα u) (hβ u)

/-- The glued schemes are locally of finite type over the final scheme if those of `Dx` and `Dy`
are. -/
lemma locallyOfFiniteType_terminal_from_gluePairFunctor_obj
    [∀ j, LocallyOfFiniteType (terminal.from (Dx.obj j))]
    [∀ j, LocallyOfFiniteType (terminal.from (Dy.obj j))] (j : J) :
    LocallyOfFiniteType (terminal.from ((gluePairFunctor α β).obj j)) :=
  Scheme.locallyOfFiniteType_terminal_from_gluePair _ _

/-- The glued schemes are quasi-compact over the final scheme if those of `Dx` and `Dy` are
quasi-compact. -/
lemma quasiCompact_terminal_from_gluePairFunctor_obj [∀ j, CompactSpace (Dx.obj j)]
    [∀ j, CompactSpace (Dy.obj j)] (j : J) :
    QuasiCompact (terminal.from ((gluePairFunctor α β).obj j)) :=
  Scheme.quasiCompact_terminal_from_gluePair _ _

end Functor

end AlgebraicGeometry
