/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertSymmetricPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; texts.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres

/-!
# Fibre powers of a scheme

Let $X$ be a scheme over $S$ and $X^n$ its $n$-fold fibre product over $S$. If $X$ is smooth over
$S$, then so is $X^n$. If $S$ is the spectrum of a field and $X$ is smooth and geometrically
irreducible, then $X^n$ is integral.

## Main definitions

* `DCAG.Scheme.fibrePowerSuccIso`: the isomorphism $X^{n+1} \cong X^n \times_S X$.

## Main results

* `DCAG.Scheme.smooth_fibrePower_hom`: fibre powers of a smooth scheme are smooth.
* `DCAG.Scheme.irreducibleSpace_fibrePower`, `DCAG.Scheme.isIntegral_fibrePower`: they are
  irreducible or integral if $X$ is geometrically irreducible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Scheme

variable {S : Scheme.{u}} (X : Over S)

/-- **The isomorphism `X^{n+1} ≅ Xⁿ ×_S X`**, `(x₀, …, xₙ) ↦ ((x₁, …, xₙ), x₀)`. -/
def fibrePowerSuccIso (n : ℕ) :
    (∏ᶜ fun _ : Fin (n + 1) ↦ X) ≅ (∏ᶜ fun _ : Fin n ↦ X) ⨯ X where
  hom := prod.lift (Pi.lift fun i ↦ Pi.π (fun _ : Fin (n + 1) ↦ X) i.succ)
    (Pi.π (fun _ : Fin (n + 1) ↦ X) 0)
  inv := Pi.lift (Fin.cases prod.snd fun i ↦ prod.fst ≫ Pi.π (fun _ : Fin n ↦ X) i)
  hom_inv_id := Pi.hom_ext _ _ fun i ↦ by
    cases i using Fin.cases <;> simp
  inv_hom_id := by
    refine prod.hom_ext (Pi.hom_ext _ _ fun i ↦ ?_) ?_ <;> simp

/-- The fibre power `X⁰` is `S`. -/
theorem isIso_fibrePower_zero_hom : IsIso (∏ᶜ fun _ : Fin 0 ↦ X).hom := by
  let r : (∏ᶜ fun _ : Fin 0 ↦ X) ⟶ Over.mk (𝟙 S) := Over.homMk (∏ᶜ fun _ : Fin 0 ↦ X).hom
  have : IsIso r := ⟨Pi.lift fun i ↦ Fin.elim0 i, Pi.hom_ext _ _ fun i ↦ Fin.elim0 i,
    Over.mkIdTerminal.hom_ext _ _⟩
  exact (Over.forget S).map_isIso r

/-- The structure morphism of `A ×_S X` as a composite of morphisms of schemes. -/
theorem prod_hom_eq (A : Over S) :
    (A ⨯ X).hom = (Over.prodLeftIsoPullback A X).hom ≫ pullback.fst A.hom X.hom ≫ A.hom := by
  rw [Over.prodLeftIsoPullback_hom_fst_assoc, Over.w]

/-- The morphism `f × id : A ×_S X ⟶ B ×_S X` is the base change of `f : A ⟶ B`. -/
theorem isPullback_prod_fst_prodMap_left {A B : Over S} (f : A ⟶ B) :
    IsPullback (prod.fst : A ⨯ X ⟶ A).left (prod.map f (𝟙 X)).left f.left
      (prod.fst : B ⨯ X ⟶ B).left := by
  have h : IsPullback (prod.fst : A ⨯ X ⟶ A) (prod.map f (𝟙 X)) f prod.fst :=
    IsPullback.of_iso_pullback ⟨by simp⟩ (pullbackProdFstIsoProd f X).symm (by simp)
      (by rw [pullbackProdFstIsoProd, Iso.symm_hom, pullback.lift_snd])
  exact h.map (Over.forget S)

/-- The fibre powers of a smooth scheme over `S` are smooth over `S`. -/
instance smooth_fibrePower_hom [Smooth X.hom] (n : ℕ) :
    Smooth (∏ᶜ fun _ : Fin n ↦ X).hom := by
  induction n with
  | zero => have := isIso_fibrePower_zero_hom X; infer_instance
  | succ n ih =>
    have h : (∏ᶜ fun _ : Fin (n + 1) ↦ X).hom = (fibrePowerSuccIso X n).hom.left ≫
        ((∏ᶜ fun _ : Fin n ↦ X) ⨯ X).hom := (Over.w _).symm
    have : IsIso (fibrePowerSuccIso X n).hom.left := (Over.forget S).map_isIso _
    rw [h, prod_hom_eq]
    infer_instance

/-- The fibre powers of a geometrically irreducible and universally open scheme over an irreducible
scheme are irreducible. -/
theorem irreducibleSpace_fibrePower [GeometricallyIrreducible X.hom] [UniversallyOpen X.hom]
    [IrreducibleSpace S] (n : ℕ) : IrreducibleSpace (∏ᶜ fun _ : Fin n ↦ X).left := by
  induction n with
  | zero =>
    have := isIso_fibrePower_zero_hom X
    let e := (asIso (∏ᶜ fun _ : Fin 0 ↦ X).hom).symm
    exact e.hom.surjective.irreducibleSpace e.hom.continuous
  | succ n ih =>
    have : IrreducibleSpace
        (Limits.pullback (∏ᶜ fun _ : Fin n ↦ X).hom X.hom : Scheme.{u}) := inferInstance
    let e := ((Over.forget S).mapIso (fibrePowerSuccIso X n) ≪≫
      Over.prodLeftIsoPullback _ X).inv
    exact e.surjective.irreducibleSpace e.continuous

/-- **The fibre powers of a smooth and geometrically irreducible scheme over a field are integral.**
-/
theorem isIntegral_fibrePower {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [Smooth X.hom] [GeometricallyIrreducible X.hom] (n : ℕ) :
    IsIntegral (∏ᶜ fun _ : Fin n ↦ X).left := by
  have := irreducibleSpace_fibrePower X n
  have := geometricallyReduced_of_smooth (∏ᶜ fun _ : Fin n ↦ X).hom
  have : IsReduced (∏ᶜ fun _ : Fin n ↦ X).left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (∏ᶜ fun _ : Fin n ↦ X).hom
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨‹_›, ‹_›⟩

end DCAG.Scheme

end
