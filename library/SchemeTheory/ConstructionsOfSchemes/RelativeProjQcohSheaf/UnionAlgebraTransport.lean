/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/UnionAlgebraTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassScale

/-!
# Isomorphic graded algebras have isomorphic functors of quadruples

Let `F` be the functor of equivalence classes of quadruples of positive degree for a graded algebra
on a scheme `X`. A homomorphism `Φ : 𝒜 ⟶ ℬ` of graded algebras with invertible components gives an
isomorphism of the functors `F` for `ℬ` and for `𝒜`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.algebraTransportEquiv`: the bijection on the
  elements over `T`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.algebraTransportIso`: the isomorphism of functors.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.algebraTransport_pullback`: the bijection is
  natural in `T`.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry DCAG.RingedSpace

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

/-! ### Equivalent quadruples -/

namespace Quadruple

variable {X T : Scheme.{u}}
  {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}
  {d d' : ℤ} {f : T ⟶ X}

/-- Equivalent quadruples for `ℬ` give equivalent quadruples for `𝒜`. -/
theorem Equivalent.algebraTransport (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B)
    (hiso : ∀ n : ℤ, IsIso (Φ.app n)) {P : Quadruple f B d} {Q : Quadruple f B d'}
    (he : Equivalent P Q) :
    Equivalent (Quadruple.algebraTransport Φ hiso P) (Quadruple.algebraTransport Φ hiso Q) :=
  CompatibleAt.algebraTransport Φ hiso he

end Quadruple

/-! ### The functor `F` -/

section FLevel

variable {X : Scheme.{u}}
  {A B : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf X.toRingedSpace)}
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom A B) (h : ∀ n : ℤ, IsIso (Φ.app n))

/-- The map from `F(T)` for `ℬ` to `F(T)` for `𝒜` given by a homomorphism `Φ : 𝒜 ⟶ ℬ` with
invertible components. -/
def F.algebraTransport {T : Scheme.{u}} (ξ : F B T) : F A T :=
  ⟨ξ.1,
    Quot.lift
      (fun P : PositiveQuadruple ξ.1 B ↦
        Quot.mk (UnionRel (f := ξ.1) (A := A)) ⟨P.1, Quadruple.algebraTransport Φ h P.2⟩)
      (fun _ _ hrel ↦ by
        cases hrel with
        | strict hs =>
            exact Quot.sound (UnionRel.strict
              ((Quadruple.strictlyEquivalent_algebraTransport_iff Φ h).mpr hs))
        | equivalent he =>
            exact Quot.sound (UnionRel.equivalent
              (Quadruple.Equivalent.algebraTransport Φ h he)))
      ξ.2⟩

/-- The map does not change the morphism to `X`. -/
@[simp] theorem F.algebraTransport_fst {T : Scheme.{u}} (ξ : F B T) :
    (F.algebraTransport Φ h ξ).1 = ξ.1 := rfl

/-- The map sends the class of a quadruple for `ℬ` to the class of the quadruple for `𝒜` that `Φ`
gives. -/
@[simp] theorem F.algebraTransport_mk {T : Scheme.{u}} (f : T ⟶ X) {d : ℤ} (hd : 0 < d)
    (P : Quadruple f B d) :
    F.algebraTransport Φ h (F.mk f hd P) =
      F.mk f hd (Quadruple.algebraTransport Φ h P) := rfl

/-- The bijection of `F(T)` for `ℬ` with `F(T)` for `𝒜` given by a homomorphism `Φ : 𝒜 ⟶ ℬ` with
invertible components. -/
def F.algebraTransportEquiv (T : Scheme.{u}) : F B T ≃ F A T where
  toFun ξ := F.algebraTransport Φ h ξ
  invFun ξ :=
    F.algebraTransport (unitalHomInverse Φ h) (isIso_unitalHomInverse_app Φ h) ξ
  left_inv ξ := by
    obtain ⟨f, q⟩ := ξ
    induction q using Quot.ind with
    | _ P =>
        exact congrArg
          (fun R : Quadruple f B P.1.1 ↦
            (⟨f, Quot.mk (UnionRel (f := f) (A := B)) ⟨P.1, R⟩⟩ : F B T))
          (Quadruple.algebraTransport_inverse_algebraTransport Φ h P.2)
  right_inv ξ := by
    obtain ⟨f, q⟩ := ξ
    induction q using Quot.ind with
    | _ P =>
        exact congrArg
          (fun R : Quadruple f A P.1.1 ↦
            (⟨f, Quot.mk (UnionRel (f := f) (A := A)) ⟨P.1, R⟩⟩ : F A T))
          (Quadruple.algebraTransport_algebraTransport_inverse Φ h P.2)

/-- This bijection is the map given by `Φ`. -/
@[simp] theorem F.algebraTransportEquiv_apply (T : Scheme.{u}) (ξ : F B T) :
    F.algebraTransportEquiv Φ h T ξ = F.algebraTransport Φ h ξ := rfl

/-- The map given by `Φ` is natural in `T`. -/
theorem F.algebraTransport_pullback {T T' : Scheme.{u}} (g : T' ⟶ T) (ξ : F B T) :
    F.algebraTransport Φ h (F.pullback g ξ) = F.pullback g (F.algebraTransport Φ h ξ) := by
  obtain ⟨f, q⟩ := ξ
  induction q using Quot.ind with
  | _ P =>
      exact (congrArg
        (fun R : Quadruple (g ≫ f) A P.1.1 ↦
          (⟨g ≫ f, Quot.mk (UnionRel (f := g ≫ f) (A := A)) ⟨P.1, R⟩⟩ : F A T'))
        (Quadruple.algebraTransport_pullback Φ h P.2 g)).symm

/-- The natural transformation from the functor `F` for `ℬ` to that for `𝒜` given by `Φ`. -/
def F.algebraTransportNat : F.functor B ⟶ F.functor A where
  app _T := TypeCat.ofHom (F.algebraTransport Φ h)
  naturality _ _ φ := TypeCat.homEquiv.injective (funext fun ξ ↦
    F.algebraTransport_pullback Φ h φ.unop ξ)

/-- The components of this natural transformation are the maps given by `Φ`. -/
@[simp] theorem F.algebraTransportNat_app (T : Scheme.{u}ᵒᵖ) (ξ : F B T.unop) :
    (F.algebraTransportNat Φ h).app T ξ = F.algebraTransport Φ h ξ := rfl

/-- This natural transformation is an isomorphism. -/
instance F.isIso_algebraTransportNat : IsIso (F.algebraTransportNat Φ h) := by
  have : ∀ T : Scheme.{u}ᵒᵖ, IsIso ((F.algebraTransportNat Φ h).app T) := fun T ↦
    (isIso_iff_bijective _).mpr (F.algebraTransportEquiv Φ h T.unop).bijective
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphism of the functors `F` for `ℬ` and for `𝒜` given by a homomorphism `Φ : 𝒜 ⟶ ℬ` with
invertible components. -/
def F.algebraTransportIso : F.functor B ≅ F.functor A :=
  asIso (F.algebraTransportNat Φ h)

end FLevel

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
