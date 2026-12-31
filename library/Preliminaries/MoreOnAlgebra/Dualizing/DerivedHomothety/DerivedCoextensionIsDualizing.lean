/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomothety/DerivedCoextensionIsDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.BLinear

/-!
# The derived coextension of a dualizing complex is dualizing

Let `f : A → B` be a finite homomorphism of Noetherian rings and `ω` a dualizing complex over `A`.
Then `RHom_A(B, ω)` is a dualizing complex over `B`.

## Main results

* `Dualizing.nonempty_endLinearEquiv_derivedHom`: the endomorphisms of `RHom_A(B, ω)` are `B`.
* `Dualizing.isDualizingComplex_derivedHom_of_finite`: the statement above.

## References

* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Let `f` be finite and `ω` dualizing. The endomorphisms of `RHom_A(B, ω)` are `B`, as a
`B`-module. -/
theorem nonempty_endLinearEquiv_derivedHom [IsNoetherianRing A] (f : A →+* B) (hf : f.Finite)
    (ω : DerivedCategory (ModuleCat.{max v u} A)) (hω : IsDualizingComplex ω) :
    Nonempty (End ((derivedHom.{u, v, u} f).obj ω) ≃ₗ[B] B) := by
  obtain ⟨E, hE⟩ := exists_endAddEquiv_hom_derivedTensorUnit.{u, v} f hf hω
  let S := DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0
  let u := DCAG.DerivedHom.ExtComparison.unitIsoSingle.{u, max v u} A
  let T := targetAsModule.{u, v} f
  let R : ModuleCat.{max v u} A := ModuleCat.of A (ULift.{max v u} A)
  let Φ : (S.obj R ⟶ S.obj T) ≃+ (R ⟶ T) :=
    { (Functor.FullyFaithful.ofFullyFaithful S).homEquiv.symm with
      map_add' := fun x y ↦ S.map_injective (by
        simp [Functor.FullyFaithful.homEquiv]) }
  have hΦ (x : S.obj R ⟶ S.obj T) (g : T ⟶ T) : Φ (x ≫ S.map g) = Φ x ≫ g :=
    S.map_injective (by simp [Φ, Functor.FullyFaithful.homEquiv])
  let ev : (R ⟶ T) ≃+ B := ModuleCat.homAddEquiv.trans
    (((ULift.moduleEquiv.congrLeft T A).trans (LinearMap.ringLmapEquivSelf A A T)).toAddEquiv.trans
      AddEquiv.ulift)
  have hev (y : R ⟶ T) (b : B) : ev (y ≫ targetMul.{u, v} f b) = b • ev y := rfl
  let P := (precompAddEquiv u (targetSingle.{u, v} f)).symm
  have hP (x : DCAG.DerivedHom.derivedTensorUnit.{u, max v u} A ⟶ targetSingle.{u, v} f)
      (g : T ⟶ T) : P (x ≫ S.map g) = P x ≫ S.map g := (Category.assoc u.inv x (S.map g)).symm
  exact ⟨{ E.trans (P.trans (Φ.trans ev)) with
    map_smul' := fun b φ ↦
      (congrArg (fun x ↦ ev (Φ (P x))) (hE b φ)).trans
        ((congrArg (fun x ↦ ev (Φ x)) (hP _ _)).trans ((congrArg ev (hΦ _ _)).trans (hev _ b))) }⟩

/-- Let `f : A → B` be a finite homomorphism of Noetherian rings and `ω` a dualizing complex over
`A`. Then `RHom_A(B, ω)` is a dualizing complex over `B`. -/
@[stacks 0AX0, stacks 0A7I "the surjective case, a surjection being a finite ring map"]
theorem isDualizingComplex_derivedHom_of_finite [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →+* B) (hf : f.Finite) (ω : DerivedCategory (ModuleCat.{max v u} A))
    (hω : IsDualizingComplex ω) :
    IsDualizingComplex ((derivedHom.{u, v, u} f).obj ω) :=
  isDualizingComplex_derivedHom_of_finite_of_endLinearEquiv.{u, v} f hf ω hω
    (nonempty_endLinearEquiv_derivedHom.{u, v} f hf ω hω).some

end Dualizing
