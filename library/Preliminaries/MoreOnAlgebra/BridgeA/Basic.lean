/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/BridgeA/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction

/-!
# Derived coextension of scalars and the derived internal Hom

Let `f : R → A` be a homomorphism of commutative rings. The functor `RHom_R(A, -) : D(R) ⥤ D(A)`,
followed by the restriction of scalars to `D(R)`, is the derived internal Hom from `A`, if the
derived extension of scalars, followed by the restriction, is the derived tensor product with `A`.
The two statements are about the right and the left adjoints.

## Main definitions

* `DCAG.DerivedHom.DerivedHomAdjunction.tensorAt`, `DCAG.DerivedHom.DerivedHomAdjunction.homAt`: the
  derived tensor product and the derived internal Hom with a fixed object.
* `DCAG.DerivedHom.DerivedHomAdjunction.tensorHomAdjunctionAt`: their adjunction.
* `Dualizing.derivedAlgebraSingle`: the algebra `A` as an object of `D(R)`.
* `Dualizing.derivedCoextendRestrictScalarsAdj`: the adjunction of the two composites with the
  restriction of scalars.
* `Dualizing.derivedHomRestrictScalarsInternalHomIso`: the isomorphism above.

## Implementation notes

The rings and the modules have independent universes, so `A` occurs as `ULift A`. The derived
extension of scalars is given by its universal property.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open scoped ChangeOfRings

universe uR uA v w

namespace DCAG.DerivedHom.DerivedHomAdjunction

variable {R : Type uR} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
  (d : DerivedHomAdjunction R)

/-- The derived tensor product with a fixed object of `D(R)`. -/
noncomputable def tensorAt (L : DerivedCategory (ModuleCat.{v} R)) :
    DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R) :=
  (Functor.curry.obj d.tensor).flip.obj L

/-- The derived internal Hom from a fixed object of `D(R)`. -/
noncomputable def homAt (L : DerivedCategory (ModuleCat.{v} R)) :
    DerivedCategory (ModuleCat.{v} R) ⥤ DerivedCategory (ModuleCat.{v} R) :=
  (Functor.curry.obj d.hom).obj (Opposite.op L)

/-- The derived tensor product with an object is left adjoint to the derived internal Hom from it.
-/
noncomputable def tensorHomAdjunctionAt (L : DerivedCategory (ModuleCat.{v} R)) :
    d.tensorAt L ⊣ d.homAt L := by
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun K M ↦ (d.homEquiv K L M).symm.toEquiv
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }
  · intro X' X Y g a
    exact d.homEquiv_naturality_left g a
  · intro X Y Y' a g
    refine (Equiv.symm_apply_eq _).2 ?_
    have ha : d.homEquiv X L Y ((d.homEquiv X L Y).symm a) = a :=
      (d.homEquiv X L Y).apply_symm_apply _
    have h := d.homEquiv_naturality_right g ((d.homEquiv X L Y).symm a)
    rw [ha] at h
    exact h.symm

end DCAG.DerivedHom.DerivedHomAdjunction

namespace Dualizing

attribute [local instance] HasDerivedCategory.standard

/-- The extension of scalars along a ring homomorphism is additive. -/
local instance extendScalarsAdditiveOfRingHom {S : Type uR} {T : Type uA} [CommRing S]
    [CommRing T] (f : S →+* T) : (ModuleCat.extendScalars.{uR, uA, v} f).Additive := by
  let := f.toAlgebra
  constructor
  intro X Y a b
  ext x
  change (1 : T) ⊗ₜ[S,f] ((a + b) x) =
    (1 : T) ⊗ₜ[S,f] a x + (1 : T) ⊗ₜ[S,f] b x
  rw [show (a + b : X ⟶ Y) x = a x + b x by rfl, TensorProduct.tmul_add]

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- The algebra `A` in degree zero, as an object of `D(R)`. -/
noncomputable def derivedAlgebraSingle : DerivedCategory (ModuleCat.{max v uR uA} R) :=
  (DerivedCategory.singleFunctor (ModuleCat.{max v uR uA} R) 0).obj
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{max v uR uA} A)))

/-- The functor `RHom_R(A, -)`, followed by the restriction of scalars to `D(R)`. -/
noncomputable def derivedCoextendRestrictScalarsFunctor :
    DerivedCategory (ModuleCat.{max v uR uA} R) ⥤ DerivedCategory (ModuleCat.{max v uR uA} R) :=
  derivedHom.{uR, v, uA} f ⋙ (ModuleCat.restrictScalars.{max v uR uA} f).mapDerivedCategory

/-- The derived internal Hom from the algebra `A`. -/
noncomputable def derivedInternalHomAlgebraFunctor :
    DerivedCategory (ModuleCat.{max v uR uA} R) ⥤ DerivedCategory (ModuleCat.{max v uR uA} R) :=
  (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max v uR uA, max v uR uA + 1}
      R).homAt
    (derivedAlgebraSingle.{uR, uA, v} f)

/-- The derived tensor product with the algebra `A`. -/
noncomputable def derivedExtendRestrictScalarsTensorFunctor :
    DerivedCategory (ModuleCat.{max v uR uA} R) ⥤ DerivedCategory (ModuleCat.{max v uR uA} R) :=
  (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max v uR uA, max v uR uA + 1}
      R).tensorAt
    (derivedAlgebraSingle.{uR, uA, v} f)

/-- The derived extension of scalars, followed by the restriction, is left adjoint to
`RHom_R(A, -)`, followed by the restriction. -/
noncomputable def derivedCoextendRestrictScalarsAdj
    (F : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ))] :
    F ⋙ (ModuleCat.restrictScalars.{max v uR uA} f).mapDerivedCategory ⊣
      derivedCoextendRestrictScalarsFunctor.{uR, uA, v} f :=
  (CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{uR, uA, v}
      f F comparison).comp
    (derivedHomAdjunction.{uR, uA, v} f)

/-- Let the derived extension of scalars, followed by the restriction, be isomorphic to the derived
tensor product with `A`. Then `RHom_R(A, -)`, followed by the restriction, is isomorphic to the
derived internal Hom from `A`. -/
noncomputable def derivedHomRestrictScalarsInternalHomIso
    (F : DerivedCategory (ModuleCat.{max v uR uA} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA} R) (ComplexShape.up ℤ))]
    (tensorIso : F ⋙ (ModuleCat.restrictScalars.{max v uR uA} f).mapDerivedCategory ≅
      derivedExtendRestrictScalarsTensorFunctor.{uR, uA, v} f) :
    derivedCoextendRestrictScalarsFunctor.{uR, uA, v} f ≅
      derivedInternalHomAlgebraFunctor.{uR, uA, v} f :=
  Adjunction.rightAdjointUniq
    (derivedCoextendRestrictScalarsAdj.{uR, uA, v} f F comparison)
    (((DCAG.DerivedHom.derivedHomAdjunctionOverRing.{uR, max v uR uA, max v uR uA + 1}
        R).tensorHomAdjunctionAt
      (derivedAlgebraSingle.{uR, uA, v} f)).ofNatIsoLeft tensorIso.symm)

end Dualizing
