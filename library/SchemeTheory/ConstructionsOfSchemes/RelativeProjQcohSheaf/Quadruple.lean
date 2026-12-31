/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/Quadruple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Basic

/-!
# Quadruples and the sets `F_d(T)`

Let `S` be a scheme, `𝒜` a graded `𝒪_S`-algebra and `d` an integer.  A quadruple over a
scheme `T` consists of a morphism `f : T ⟶ S`, an invertible module `L` on `T` and a homomorphism
`ψ : f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}` of graded algebras that is surjective in degree one.  Two quadruples
over the same `f` are strictly equivalent if an isomorphism `L ≅ L'` carries `ψ` to `ψ'`.  The set
`F_d(T)` consists of the strict equivalence classes.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple`: the quadruples over `f`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.StrictlyEquivalent`: strict equivalence.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd`: the set `F_d(T)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_equivalence`: strict
  equivalence is an equivalence relation.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.strictlyEquivalent_iff_exists_hom`: an
  isomorphism of Laurent algebras that carries `ψ` to `ψ'` suffices.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.mk_eq_mk_iff`: equality of classes.

## Implementation notes

The target of `ψ` is the sum over all integers `n`, and not over `n ≥ 0` only.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01O6](https://stacks.math.columbia.edu/tag/01O6)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {T S : Scheme.{u}}

/-- A quadruple over a morphism `f : T ⟶ S`: an invertible module `L` on `T` and a homomorphism
`ψ : f^*𝒜^{(d)} ⟶ ⨁ L^{⊗ n}` of graded algebras that is surjective in degree one
([Stacks, Tag 01NS]). -/
@[stacks 01NS "quadruples over a test scheme"]
structure Quadruple (f : T ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ) where
  /-- The invertible module on the test scheme. -/
  L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)
  /-- `L` is invertible. -/
  isInvertible : DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L
  /-- The map `ψ : f^*𝒜^{(d)} ⟶ ⨁_{n ∈ ℤ} L^{⊗ n}`. -/
  twisting :
    letI : DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L :=
      isInvertible
    Twisting f A d L
  /-- The component of degree one of `ψ` is surjective. -/
  epi_app_one :
    letI : DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L :=
      isInvertible
    Epi (twisting.app 1)

namespace Quadruple

variable {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}

/-- The module of a quadruple is invertible. -/
instance instIsInvertible (P : Quadruple f A d) :
    DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) P.L :=
  P.isInvertible

/-- The module of a quadruple is invertible, in the sense of
`DCAG.SheafOfModules.IsInvertible`. -/
instance instIsInvertibleAlgebraicGeometry (P : Quadruple f A d) :
    DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T)
      P.L := P.isInvertible

/-- The tensor product with the module of a quadruple is an equivalence. -/
instance instIsEquivalenceTensorRight (P : Quadruple f A d) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨T.toRingedSpace.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
          (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj P.L).IsEquivalence :=
  DCAG.SheafOfModules.isEquivalence_tensorRightFunctor_of_isInvertible _ _ _

/-- The isomorphism `L^{⊗ 1} ≅ L` for the module `L` of a quadruple. -/
abbrev oneIso (P : Quadruple f A d) : (laurent P.L).piece 1 ≅ P.L :=
  tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) P.L

/-- The isomorphism `L^{⊗ 1} ≅ (L')^{⊗ 1}` given by an isomorphism `β : L ≅ L'` of the modules of
two quadruples. -/
abbrev pieceOneIso {P Q : Quadruple f A d} (β : P.L ≅ Q.L) :
    (laurent P.L).piece 1 ≅ (laurent Q.L).piece 1 :=
  P.oneIso ≪≫ β ≪≫ Q.oneIso.symm

/-- Two quadruples over the same morphism are strictly equivalent if there is an isomorphism
`β : L ≅ L'` that carries `ψ` to `ψ'`.  It is given with the isomorphism `γ` of the Laurent algebras
whose component of degree one is `β`. -/
@[stacks 01NS "strict equivalence of quadruples"]
def StrictlyEquivalent (P Q : Quadruple f A d) : Prop :=
  ∃ (β : P.L ≅ Q.L) (γ : laurent P.L ≅ laurent Q.L),
    γ.hom.app 1 = (pieceOneIso β).hom ∧
      ∀ n : ℤ, P.twisting.app n ≫ γ.hom.app n = Q.twisting.app n

/-- The components of an isomorphism of graded algebras and of its inverse compose to the identity.
-/
private theorem hom_app_inv_app
    {R : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf T.toRingedSpace)}
    {R' : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf T.toRingedSpace)}
    (γ : R ≅ R') (n : ℤ) : γ.hom.app n ≫ γ.inv.app n = 𝟙 _ :=
  congrArg (fun φ : R ⟶ R ↦ φ.app n) γ.hom_inv_id

/-- If the component of degree `n` of `γ` is an isomorphism `e`, that of `γ⁻¹` is `e⁻¹`. -/
private theorem inv_app_eq
    {R : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf T.toRingedSpace)}
    {R' : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf T.toRingedSpace)}
    (γ : R ≅ R') (n : ℤ) {e : R.piece n ≅ R'.piece n} (h : γ.hom.app n = e.hom) :
    γ.inv.app n = e.inv := by
  rw [← Category.id_comp (γ.inv.app n), ← e.inv_hom_id, Category.assoc, ← h,
    hom_app_inv_app γ n, Category.comp_id]

/-- Strict equivalence of quadruples is an equivalence relation. -/
@[stacks 01NS "strict equivalence of quadruples"]
theorem strictlyEquivalent_equivalence :
    Equivalence (StrictlyEquivalent (f := f) (A := A) (d := d)) where
  refl P := ⟨Iso.refl P.L, Iso.refl (laurent P.L), by simp, by simp⟩
  symm := by
    rintro P Q ⟨β, γ, h1, hψ⟩
    refine ⟨β.symm, γ.symm, ?_, fun n ↦ ?_⟩
    · change γ.inv.app 1 = (pieceOneIso β.symm).hom
      rw [inv_app_eq γ 1 h1]
      simp
    · change Q.twisting.app n ≫ γ.inv.app n = P.twisting.app n
      rw [← hψ n, Category.assoc, hom_app_inv_app γ n, Category.comp_id]
  trans := by
    rintro P Q R ⟨β, γ, h1, hψ⟩ ⟨β', γ', h1', hψ'⟩
    refine ⟨β ≪≫ β', γ ≪≫ γ', ?_, fun n ↦ ?_⟩
    · change γ.hom.app 1 ≫ γ'.hom.app 1 = (pieceOneIso (β ≪≫ β')).hom
      rw [h1, h1']
      simp
    · change P.twisting.app n ≫ γ.hom.app n ≫ γ'.hom.app n = R.twisting.app n
      rw [← Category.assoc, hψ n, hψ' n]

/-- The component of degree `n` of an isomorphism of Laurent algebras, as an isomorphism. -/
private def appIso {P Q : Quadruple f A d} (γ : laurent P.L ≅ laurent Q.L) (n : ℤ) :
    (laurent P.L).piece n ≅ (laurent Q.L).piece n where
  hom := γ.hom.app n
  inv := γ.inv.app n
  hom_inv_id := hom_app_inv_app γ n
  inv_hom_id := hom_app_inv_app γ.symm n

/-- Two quadruples are strictly equivalent if and only if an isomorphism of the Laurent algebras
carries `ψ` to `ψ'`. -/
theorem strictlyEquivalent_iff_exists_hom (P Q : Quadruple f A d) :
    StrictlyEquivalent P Q ↔
      ∃ γ : laurent P.L ≅ laurent Q.L,
        ∀ n : ℤ, P.twisting.app n ≫ γ.hom.app n = Q.twisting.app n := by
  refine ⟨fun ⟨_, γ, _, hψ⟩ ↦ ⟨γ, hψ⟩, fun ⟨γ, hψ⟩ ↦ ?_⟩
  refine ⟨P.oneIso.symm ≪≫ appIso γ 1 ≪≫ Q.oneIso, γ, ?_, hψ⟩
  simp [appIso]

/-- Strict equivalence of quadruples over `f`, as a setoid. -/
def setoid (f : T ⟶ S)
    (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ) :
    Setoid (Quadruple f A d) where
  r := StrictlyEquivalent
  iseqv := strictlyEquivalent_equivalence

end Quadruple

/-- The set `F_d(T)` of strict equivalence classes of quadruples of degree `d` over `T`: the pairs
of a morphism `f : T ⟶ S` and a class of quadruples over `f` ([Stacks, Tag 01NS]). -/
@[stacks 01NS "the set of strict equivalence classes of quadruples over a test scheme"]
def Fd (A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)) (d : ℤ)
    (T : Scheme.{u}) : Type (u + 1) :=
  Σ f : T ⟶ S, Quotient (Quadruple.setoid f A d)

/-- The class in `F_d(T)` of a quadruple. -/
def Fd.mk {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    (f : T ⟶ S) (P : Quadruple f A d) : Fd A d T :=
  ⟨f, Quotient.mk _ P⟩

/-- Two quadruples over the same morphism have the same class if and only if they are strictly
equivalent. -/
theorem Fd.mk_eq_mk_iff
    {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
    {f : T ⟶ S} (P Q : Quadruple f A d) :
    Fd.mk f P = Fd.mk f Q ↔ Quadruple.StrictlyEquivalent P Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : (Quotient.mk (Quadruple.setoid f A d) P) = Quotient.mk _ Q :=
      eq_of_heq (Sigma.mk.injEq .. ▸ h).2
    exact Quotient.exact h2
  · exact congrArg (fun q ↦ (⟨f, q⟩ : Fd A d T)) (Quotient.sound h)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
