/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPointsAlgebraicSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProj
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The relative Proj is an algebraic space

Let `π : P ⟶ X` be presented as a relative Proj over the scheme points of `X`.  Then `π` is
representable, `P` is an algebraic space if `X` is one, and the presentation is compatible with base
change.

## Main definitions

* `AlgebraicGeometry.Space.RelativeProjPoints.fibreComparison`: the morphism `T' ×_X P ⟶ T ×_X P`
  over `T' ⟶ T`.

## Main results

* `AlgebraicGeometry.Space.RelativeProjPoints.isAlgebraicSpace`: `P` is an algebraic space.
* `AlgebraicGeometry.Space.RelativeProjPoints.isPullback_fibreComparison`: `T' ×_X P` is the base
  change of `T ×_X P`.

## References

* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 02WY](https://stacks.math.columbia.edu/tag/02WY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

namespace RelativeProjPoints

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : P ⟶ X}
    (d : RelativeProjPoints B S hS π)

/-! ### The structure morphism is representable -/

include d in
/-- The morphism `π` is representable. -/
theorem relativelyRepresentable : yoneda.relativelyRepresentable π := by
  intro T f
  exact ⟨d.fibre T f, d.fibreHom T f, d.fibreToSpace T f, d.isPullback T f⟩

include d in
/-- If `X` is an algebraic space, then so is `P` (Stacks 084B, first assertion). -/
theorem isAlgebraicSpace (hX : IsAlgebraicSpace B S hS X) : IsAlgebraicSpace B S hS P :=
  isAlgebraicSpace_of_relativelyRepresentable B S hS π d.relativelyRepresentable hX

/-! ### Compatibility with further base change -/

/-- The morphism `T' ×_X P ⟶ T ×_X P` over `h : T' ⟶ T`. -/
def fibreComparison (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (h : T' ⟶ T) :
    d.fibre T' (yoneda.map h ≫ f) ⟶ d.fibre T f :=
  Yoneda.fullyFaithful.preimage
    ((d.isPullback T f).lift (d.fibreToSpace T' (yoneda.map h ≫ f))
      (yoneda.map (d.fibreHom T' (yoneda.map h ≫ f)) ≫ yoneda.map h)
      (by rw [(d.isPullback T' (yoneda.map h ≫ f)).w, Category.assoc]))

/-- The morphism `fibreComparison` lies over `P`. -/
@[simp] theorem map_fibreComparison_comp_fibreToSpace (T : BigFppfOver B S hS)
    (f : yoneda.obj T ⟶ X) {T' : BigFppfOver B S hS} (h : T' ⟶ T) :
    yoneda.map (d.fibreComparison T f h) ≫ d.fibreToSpace T f =
      d.fibreToSpace T' (yoneda.map h ≫ f) := by
  rw [fibreComparison, Yoneda.fullyFaithful.map_preimage]
  exact (d.isPullback T f).lift_fst _ _ _

/-- The morphism `fibreComparison` lies over `h`. -/
theorem fibreComparison_comp_fibreHom (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (h : T' ⟶ T) :
    d.fibreComparison T f h ≫ d.fibreHom T f =
      d.fibreHom T' (yoneda.map h ≫ f) ≫ h := by
  apply Yoneda.fullyFaithful.map_injective
  rw [Functor.map_comp, Functor.map_comp, fibreComparison, Yoneda.fullyFaithful.map_preimage]
  exact (d.isPullback T f).lift_snd _ _ _

/-- The space `T' ×_X P` is the base change of `T ×_X P` along `h : T' ⟶ T`. -/
theorem isPullback_fibreComparison (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (h : T' ⟶ T) :
    IsPullback (yoneda.map (d.fibreComparison T f h))
      (yoneda.map (d.fibreHom T' (yoneda.map h ≫ f)))
      (yoneda.map (d.fibreHom T f)) (yoneda.map h) := by
  refine ((d.isPullback T f).paste_horiz_iff ?_).mp ?_
  · rw [← Functor.map_comp, fibreComparison_comp_fibreHom, Functor.map_comp]
  · rw [map_fibreComparison_comp_fibreToSpace]
    exact d.isPullback T' (yoneda.map h ≫ f)

/-- The object `T' ×_X P` of the site is the base change of `T ×_X P` along `h`. -/
theorem isPullback_fibreComparison_site (T : BigFppfOver B S hS) (f : yoneda.obj T ⟶ X)
    {T' : BigFppfOver B S hS} (h : T' ⟶ T) :
    IsPullback (d.fibreComparison T f h) (d.fibreHom T' (yoneda.map h ≫ f))
      (d.fibreHom T f) h :=
  IsPullback.of_map_of_faithful yoneda (d.isPullback_fibreComparison T f h)

end RelativeProjPoints

end AlgebraicGeometry.Space

end
