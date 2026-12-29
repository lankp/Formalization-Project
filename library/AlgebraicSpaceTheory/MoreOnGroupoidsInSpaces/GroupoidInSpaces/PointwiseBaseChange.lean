/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidInSpaces/PointwiseBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic

/-!
# Base change of groupoids in algebraic spaces: the pointwise construction

The ingredients of the base change of a groupoid in algebraic spaces along a morphism of bases:
the base change `AlgebraicGeometry.Space.pullbackMapOver` of a morphism over the base, the
pointwise base change `AlgebraicGeometry.Space.FiberBaseChange.pointwise` of a pointwise groupoid,
the description `AlgebraicGeometry.Space.fiberProductAtEquiv` of the sections of a fibre product,
the identity law from the composition law (`AlgebraicGeometry.Space.mapIdentityOfMapComp`), the
induced map on composable pairs, and the transport
`AlgebraicGeometry.Space.transportPointwise` of a pointwise groupoid along bijections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

namespace Space

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicSpaces C S hS}

/-! ### Base change -/

namespace FiberBaseChange

/-- The set of objects of a base-changed groupoid at a test object: pairs of a point of the
new base and a point of the old object set with the same image in the old base. -/
abbrev Obj {X U Z : Type u} (f : X → Z) (q : U → Z) :=
  {p : X × U // f p.1 = q p.2}

end FiberBaseChange

/-- The sections of a fibre product of algebraic spaces over a test object are the pairs of
sections with the same image, limits of presheaves being computed pointwise. -/
noncomputable def fiberProductAtEquiv
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {F G H : AlgebraicSpaces C S hS}
    (f : F ⟶ H) (g : G ⟶ H)
    (T : (BigFppfOver C S hS)ᵒᵖ) :
    ((AlgebraicSpaces.fiberProduct C S hS f g).obj.obj T) ≃
      FiberBaseChange.Obj (f.hom.app T) (g.hom.app T) := by
  let e₁ := CategoryTheory.Limits.pullbackObjIso f.hom g.hom T
  let e₂ := CategoryTheory.Limits.Types.pullbackIsoPullback
    (f.hom.app T) (g.hom.app T)
  exact e₁.toEquiv.trans e₂.toEquiv

/-- The second component of a section of a fibre product is its second projection. -/
theorem fiberProductAtEquiv_snd
    {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
    {F G H : AlgebraicSpaces C S hS}
    (f : F ⟶ H) (g : G ⟶ H)
    (T : (BigFppfOver C S hS)ᵒᵖ)
    (x : (AlgebraicSpaces.fiberProduct C S hS f g).obj.obj T) :
    (fiberProductAtEquiv f g T x).val.2 =
      (pullback.snd f.hom g.hom).app T x := by
  simp only [fiberProductAtEquiv]
  exact congrArg (fun k => k x) (pullbackObjIso_hom_comp_snd f.hom g.hom T)

end Space

end AlgebraicGeometry

end
