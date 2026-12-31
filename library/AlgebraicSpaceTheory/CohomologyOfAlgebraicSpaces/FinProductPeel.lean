/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/FinProductPeel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FibrePowerSite

/-!
# Finite products as iterated binary products

## Main definitions

* `DCAG.FinProd.isLimitBinaryFanPiSucc`: a product of `n + 1` objects is the product of the first
  and the product of the others.
* `AlgebraicGeometry.Space.isLimitFanOverProdObj`: the fibre product over `S` of finitely many
  schemes is their product in the big fppf site over `S`.
* `AlgebraicGeometry.Space.yonedaOverProdObjIso`: the presheaf it represents is the product of the
  represented presheaves.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.FinProd

variable {C : Type u} [Category.{v} C]

/-- The projection of a product of `n + 1` objects that forgets the first factor. -/
def piTail {n : ℕ} (A : Fin (n + 1) → C) [HasProduct A]
    [HasProduct fun i : Fin n ↦ A i.succ] :
    ∏ᶜ A ⟶ ∏ᶜ fun i : Fin n ↦ A i.succ :=
  Pi.lift fun i : Fin n ↦ Pi.π A i.succ

/-- The projection `piTail` is compatible with the projections to the factors. -/
@[simp]
theorem piTail_comp_π {n : ℕ} (A : Fin (n + 1) → C) [HasProduct A]
    [HasProduct fun i : Fin n ↦ A i.succ] (i : Fin n) :
    piTail A ≫ Pi.π (fun i : Fin n ↦ A i.succ) i = Pi.π A i.succ :=
  Pi.lift_comp_π _ i

/-- A product of `n + 1` objects is the product of the first and the product of the others. -/
def isLimitBinaryFanPiSucc {n : ℕ} (A : Fin (n + 1) → C) [HasProduct A]
    [HasProduct fun i : Fin n ↦ A i.succ] :
    IsLimit (BinaryFan.mk (Pi.π A 0) (piTail A)) := by
  refine BinaryFan.isLimitMk
    (fun s ↦ Pi.lift fun j ↦ Fin.cases (motive := fun j ↦ s.pt ⟶ A j) s.fst
      (fun i ↦ s.snd ≫ Pi.π (fun i : Fin n ↦ A i.succ) i) j)
    (fun s ↦ by simp) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, piTail_comp_π, Pi.lift_comp_π]
    exact Fin.cases_succ _
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Pi.lift_comp_π]
    induction j using Fin.cases with
    | zero => simpa using h₁
    | succ i => rw [Fin.cases_succ, ← piTail_comp_π A i, ← Category.assoc, h₂]

/-- The projection of a product of one object is an isomorphism. -/
instance isIso_pi_π_fin_one (A : Fin 1 → C) [HasProduct A] : IsIso (Pi.π A 0) := by
  refine ⟨Pi.lift fun j ↦ Fin.cases (motive := fun j ↦ A 0 ⟶ A j) (𝟙 (A 0))
    (fun i ↦ i.elim0) j, ?_, ?_⟩
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    induction j using Fin.cases with
    | zero => simp
    | succ i => exact i.elim0
  · simp

end DCAG.FinProd

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism to a finite fibre product over `S` is determined by its components. -/
theorem overProdObj_hom_ext {n : ℕ} (Y : Fin n → BigFppfOver B S hS)
    {T : BigFppfOver B S hS} {f g : T ⟶ overProdObj B S hS Y}
    (h : ∀ i, f ≫ overProdObjπ B S hS Y i = g ≫ overProdObjπ B S hS Y i) : f = g := by
  refine BigFppfOver.map_toScheme_injective B S hS ?_
  refine DCAG.Chow.overProd_hom_ext (fun i ↦ B.inclusion.map (Y i).hom) _ _ ?_ fun i ↦ ?_
  · have key : ∀ k : T ⟶ overProdObj B S hS Y,
        (BigFppfOver.toScheme B S hS).map k ≫ (DCAG.Chow.overProd
            fun i ↦ B.inclusion.map (Y i).hom).hom = B.inclusion.map T.hom := by
      intro k
      rw [← overProdObj_hom B S hS Y,
        show (BigFppfOver.toScheme B S hS).map k = B.inclusion.map k.left from rfl,
        ← Functor.map_comp, Over.w]
    exact (key f).trans (key g).symm
  · have hi := congrArg (BigFppfOver.toScheme B S hS).map (h i)
    rw [Functor.map_comp, Functor.map_comp, overProdObjπ_toScheme] at hi
    exact hi

/-- The fibre product over `S` of finitely many schemes is their product in the big fppf site over
`S`. -/
def isLimitFanOverProdObj {n : ℕ} (Y : Fin n → BigFppfOver B S hS) :
    IsLimit (Fan.mk (overProdObj B S hS Y) (overProdObjπ B S hS Y)) :=
  Fan.IsLimit.mk _ (fun s ↦ overProdObjLift B S hS Y s.pt fun i ↦ s.proj i)
    (fun s i ↦ overProdObjLift_comp_π B S hS Y s.pt _ i)
    fun s m hm ↦ overProdObj_hom_ext B S hS Y fun i ↦ by
      rw [overProdObjLift_comp_π]
      exact hm i

/-- The presheaf represented by a finite fibre product over `S` is the product of the presheaves
represented by the factors. -/
def yonedaOverProdObjIso {n : ℕ} (Y : Fin n → BigFppfOver B S hS) :
    (∏ᶜ fun i ↦ yoneda.obj (Y i)) ≅ yoneda.obj (overProdObj B S hS Y) :=
  (productIsProduct fun i ↦ yoneda.obj (Y i)).conePointUniqueUpToIso
    (isLimitFanMkObjOfIsLimit yoneda Y _ (isLimitFanOverProdObj B S hS Y))

/-- The isomorphism is compatible with the projections. -/
@[simp]
theorem yonedaOverProdObjIso_hom_comp_π {n : ℕ} (Y : Fin n → BigFppfOver B S hS) (i : Fin n) :
    (yonedaOverProdObjIso B S hS Y).hom ≫ yoneda.map (overProdObjπ B S hS Y i) =
      Pi.π (fun i ↦ yoneda.obj (Y i)) i :=
  (productIsProduct fun i ↦ yoneda.obj (Y i)).conePointUniqueUpToIso_hom_comp
    (isLimitFanMkObjOfIsLimit yoneda Y _ (isLimitFanOverProdObj B S hS Y)) ⟨i⟩

end AlgebraicGeometry.Space

end
