/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/PseudoCoherentFrom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Closed immersions into affine space over the base

* `AlgebraicGeometry.exists_isClosedImmersion_affineSpace`: a morphism of affine schemes locally of
  finite type is a closed immersion into an affine space over the target followed by the projection.
* `AlgebraicGeometry.exists_isClosedImmersion_affineSpace_resLE`: the same for the restriction of a
  morphism locally of finite type to affine opens.

## References

* [Stacks Project, Tag 01T2](https://stacks.math.columbia.edu/tag/01T2)
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

/-- A morphism of affine schemes locally of finite type is a closed immersion into an affine space
over the target followed by the projection. -/
public theorem exists_isClosedImmersion_affineSpace {X S : Scheme.{u}} [IsAffine X] [IsAffine S]
    (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∃ (n : ℕ) (i : X ⟶ AffineSpace (ULift.{u} (Fin n)) S),
      IsClosedImmersion i ∧ i ≫ (AffineSpace.over (ULift.{u} (Fin n)) S).hom = f := by
  have hft : RingHom.FiniteType (f.appTop).hom :=
    HasRingHomProperty.appTop @LocallyOfFiniteType f ‹_›
  let _ : Algebra Γ(S, ⊤) Γ(X, ⊤) := (f.appTop).hom.toAlgebra
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let v : ULift.{u} (Fin n) → Γ(X, ⊤) := fun i => φ (.X i.down)
  have hsurj : Function.Surjective (MvPolynomial.aeval v (R := Γ(S, ⊤))) := by
    have h : (MvPolynomial.aeval v).comp (MvPolynomial.rename ULift.up) = φ := by
      ext
      simp [v]
    exact Function.Surjective.of_comp (g := MvPolynomial.rename ULift.up)
      (by rwa [← AlgHom.coe_comp, h])
  have hover : AffineSpace.homOfVector f v ≫
      (AffineSpace.over (ULift.{u} (Fin n)) S).hom = f :=
    AffineSpace.homOfVector_over _ _
  refine ⟨n, AffineSpace.homOfVector f v, ?_, hover⟩
  have key : ((AffineSpace.homOfVector f v).appTop).hom.comp
      (MvPolynomial.eval₂Hom ((AffineSpace.over (ULift.{u} (Fin n)) S).hom.appTop).hom
        (AffineSpace.coord S)) = (MvPolynomial.aeval v (R := Γ(S, ⊤))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_C]
      exact ConcreteCategory.congr_hom
        ((Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop hover)) a
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
  refine IsClosedImmersion.of_surjective_of_isAffine _ (Function.Surjective.of_comp
    (g := MvPolynomial.eval₂Hom ((AffineSpace.over (ULift.{u} (Fin n)) S).hom.appTop).hom
      (AffineSpace.coord S)) ?_)
  rwa [← RingHom.coe_comp, key]

/-- For a morphism `f` locally of finite type and affine opens `U` of the source and `V` of the
target with `U ⊆ f⁻¹(V)`, the morphism `U ⟶ V` is a closed immersion into an affine space over `V`
followed by the projection. -/
public theorem exists_isClosedImmersion_affineSpace_resLE {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (V : S.affineOpens) (U : X.affineOpens) (h : U.1 ≤ f ⁻¹ᵁ V.1) :
    ∃ (n : ℕ) (i : (U.1 : Scheme.{u}) ⟶ AffineSpace (ULift.{u} (Fin n)) (V.1 : Scheme.{u})),
      IsClosedImmersion i ∧
        i ≫ (AffineSpace.over (ULift.{u} (Fin n)) (V.1 : Scheme.{u})).hom =
          f.resLE V.1 U.1 h :=
  let : IsAffine (U.1 : Scheme.{u}) := U.2
  let : IsAffine (V.1 : Scheme.{u}) := V.2
  exists_isClosedImmersion_affineSpace (f.resLE V.1 U.1 h)

end AlgebraicGeometry

end
