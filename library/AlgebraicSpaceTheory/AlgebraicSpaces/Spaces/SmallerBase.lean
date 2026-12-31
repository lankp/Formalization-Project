/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallerBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension

/-!
# Algebraic spaces over a smaller base scheme

Let `g : S ⟶ S'` be a morphism of a big fppf site.  Presheaves on the big fppf site of `S` are
presheaves on that of `S'` with a morphism to the representable presheaf of `S`, by extension along
`g`.  So an algebraic space over `S` is an algebraic space over `S'` with a morphism to `S`.

## Main definitions

* `AlgebraicGeometry.smallerBasePresheafEquivalence`: the equivalence for presheaves.
* `AlgebraicGeometry.spacesOverSmallerBaseFunctor`: the functor for algebraic spaces.
* `AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso`: its composition with the forgetful
  functor is the extension along `g`.

## Main results

* `AlgebraicGeometry.Space.relocalizeToYoneda_eq`: the morphism to `S` is the structural morphism of
  the extension.

## References

* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S S' : Scheme.{u}) (hS : B.Contains S) (hS' : B.Contains S')
  (g : B.obj hS ⟶ B.obj hS')

/-- For a morphism `g : S ⟶ S'`, presheaves on the big fppf site of `S` are equivalent to
presheaves on that of `S'` with a morphism to the representable presheaf of `S`. See also [SGA, 3 I
1.4.1], [SGA, 3 IV 4.5.2]. -/
noncomputable def smallerBasePresheafEquivalence :
    ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ≌
      Over (yoneda.obj (Over.mk g) : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u) :=
  ((Over.iteratedSliceEquiv (Over.mk g)).op.congrLeft (E := Type u)).symm.trans
    (OverShriek.presheafEquivalence (U := Over.mk g))

/-- The equivalence `AlgebraicGeometry.smallerBasePresheafEquivalence`, followed by the functor
forgetting the morphism to `S`, is the extension along `g`. -/
noncomputable def smallerBasePresheafForgetIso :
    (smallerBasePresheafEquivalence B S S' hS hS' g).functor ⋙
        Over.forget (yoneda.obj (Over.mk g)) ≅
      OverShriek.relocalizePresheafFunctor g :=
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun W ↦
    (Equiv.toIso {
      toFun := fun ⟨φ, s⟩ ↦ ⟨⟨φ.left, s⟩, Over.w φ⟩
      invFun := fun ⟨⟨ψ, s⟩, h⟩ ↦ ⟨Over.homMk ψ h, s⟩
      left_inv := by rintro ⟨φ, s⟩; congr 1
      right_inv := fun _ ↦ rfl }))
    (fun _ ↦ by ext; rfl))
    (fun _ ↦ by ext; rfl)

/-- **From [Stacks, Tag 04SG].** For a morphism `g : S ⟶ S'`, the functor from algebraic spaces
over `S` to algebraic spaces over `S'` with a morphism to `S`. It sends `F` to its extension along
`g`, with the morphism that sends a section over `ψ : T ⟶ S` to `ψ`. -/
@[stacks 04SG "the forward functor of the equivalence"]
noncomputable def spacesOverSmallerBaseFunctor :
    AlgebraicSpaces B S hS ⥤ SpacesOverSmallerBase B S S' hS hS' g :=
  ObjectProperty.lift _
    (ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F) ⋙
      (smallerBasePresheafEquivalence B S S' hS hS' g).functor)
    (fun F ↦ isAlgebraicSpace_of_iso B S' hS'
      ((smallerBasePresheafForgetIso B S S' hS hS' g).app F.1)
      (isAlgebraicSpace_viewOver B S S' hS hS' g F.1 F.2))

/-- **From [Stacks, Tag 04SG].** The functor `AlgebraicGeometry.spacesOverSmallerBaseFunctor`,
followed by the functor forgetting the morphism to `S`, is the extension along `g`. -/
@[stacks 04SG "the forward functor is the lower-shriek extension"]
noncomputable def spacesOverSmallerBaseFunctorForgetIso :
    (spacesOverSmallerBaseFunctor B S S' hS hS' g ⋙
        ObjectProperty.ι (fun X : Over (yoneda.obj (Over.mk g) :
          (BigFppfOver B S' hS')ᵒᵖ ⥤ Type u) ↦ IsAlgebraicSpace B S' hS' X.left) ⋙
        Over.forget (yoneda.obj (Over.mk g))) ≅
      (ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦
          IsAlgebraicSpace B S hS F) ⋙ OverShriek.relocalizePresheafFunctor g) :=
  Functor.isoWhiskerLeft
    (ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F))
    (smallerBasePresheafForgetIso B S S' hS hS' g)

/-- For an algebraic space `F` over `S`, the morphism from the image of `F` to `S` sends the
section of the extension given by `ψ : T ⟶ S` and a section of `F` over `ψ` to `ψ`. -/
theorem spacesOverSmallerBaseFunctor_hom_app_forgetIso_inv_app
    (F : AlgebraicSpaces B S hS) (W : (BigFppfOver B S' hS')ᵒᵖ)
    (s : ((OverShriek.relocalizePresheafFunctor g).obj F.1).obj W) :
    (((spacesOverSmallerBaseFunctor B S S' hS hS' g).obj F).1.hom.app W)
        (((spacesOverSmallerBaseFunctorForgetIso B S S' hS hS' g).inv.app F).app W s) =
      Over.homMk s.1.1 s.2 :=
  Over.OverMorphism.ext rfl

/-- The morphism from the image of an algebraic space `F` over `S` to the representable presheaf of
`S` is the structural morphism of the extension of `F`. -/
theorem Space.relocalizeToYoneda_eq (F : AlgebraicSpaces B S hS) :
    (spacesOverSmallerBaseFunctorForgetIso B S S' hS hS' g).inv.app F ≫
        ((spacesOverSmallerBaseFunctor B S S' hS hS' g).obj F).1.hom =
      OverShriek.relocalizeToYoneda g F.1 := by
  ext W s
  exact spacesOverSmallerBaseFunctor_hom_app_forgetIso_inv_app B S S' hS hS' g F W s

end AlgebraicGeometry
