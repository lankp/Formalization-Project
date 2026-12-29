/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAlgebraEquivalence2/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# The functor underlying the anti-equivalence of affine schemes and quasi-coherent algebras

Let `S` be a scheme. The anti-equivalence of Stacks Tag 01SA between the schemes affine over
`S` and the quasi-coherent sheaves of commutative `𝒪_S`-algebras is given by the functor
`X ↦ f_* 𝒪_X`. This file shows that this functor indeed lands in the quasi-coherent algebras,
which is what makes it a functor to the category `QuasicoherentAlgebra S`.

## Main results

* `isQuasicoherent_pushforwardAlgebra`: for an affine morphism `f : X ⟶ S` the algebra
  `f_* 𝒪_X` is quasi-coherent.
* `affineQuasicoherentPushforwardFunctor` is the resulting functor
  `(AffineOver S)ᵒᵖ ⥤ QuasicoherentAlgebra S`.

## Implementation notes

The module underlying the algebra `f_* 𝒪_X` is, by the definitions of
`DCAG.RelativeSpec.AlgebraSheaf.underlyingModule` and of
`DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardRing`, *equal* to the restriction of
scalars along `f.toRingCatSheafHom` of the unit module over `f_* 𝒪_X`; this is
`underlyingModule_pushforwardAlgebra`, proved by `rfl`. Quasi-coherence of the latter is
`DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_restrictScalars_pushforwardRing`,
i.e. Stacks Tag 02KG for the structure sheaf.

Composing the lift with the inclusion of the full subcategory of quasi-coherent algebras
returns `affinePushforwardAlgebraFunctor` definitionally, by
`CategoryTheory.ObjectProperty.liftCompιIso`.

## References

* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.AffineQcohPushforward

universe u

namespace DCAG.AffineAlgebraEquivalence

/-! ### Quasi-coherence of the pushed-forward structure sheaf -/

/-- For an affine morphism `f : X ⟶ S`, the sheaf of algebras `f_* 𝒪_X` is quasi-coherent.
This is the half of Stacks Tag 02KG which makes `X ↦ f_* 𝒪_X` a functor into the category of
quasi-coherent `𝒪_S`-algebras. -/
public theorem isQuasicoherent_pushforwardAlgebra {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffineHom f] :
    DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent (pushforwardAlgebra f) :=
  isQuasicoherent_restrictScalars_pushforwardRing f

/-- The functor `X ↦ f_* 𝒪_X` from the schemes affine over `S`, contravariantly, to the
quasi-coherent sheaves of commutative `𝒪_S`-algebras. This is the functor underlying the
anti-equivalence of Stacks Tag 01SA. -/
public noncomputable def affineQuasicoherentPushforwardFunctor (S : Scheme.{u}) :
    (AffineOver S)ᵒᵖ ⥤ QuasicoherentAlgebra S :=
  ObjectProperty.lift _ (affinePushforwardAlgebraFunctor S) fun X ↦
    letI := X.unop.property
    isQuasicoherent_pushforwardAlgebra X.unop.obj.hom

/-- Composing the functor into quasi-coherent algebras with the inclusion of the full
subcategory returns the pushforward functor into all algebra sheaves. -/
public noncomputable def affineQuasicoherentPushforwardFunctorCompι (S : Scheme.{u}) :
    affineQuasicoherentPushforwardFunctor S ⋙ (IsQuasicoherentAlgebra S).ι ≅
      affinePushforwardAlgebraFunctor S :=
  ObjectProperty.liftCompιIso _ _ _

end DCAG.AffineAlgebraEquivalence

end
