/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/MilnorSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOnSites.DerivedLimit.DerivedSectionsAndInverseLimits
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism

/-!
# The Milnor sequence for hypercohomology over an object of a ringed site

Let `(C, O)` be a ringed site, `U` an object of `C` and `L` the derived limit of an inverse system
`(K_n)` in the unbounded derived category of `O`-modules. There is a short exact sequence `0 ⟶ R¹lim
H^{m-1}(U, K_n) ⟶ H^m(U, L) ⟶ lim H^m(U, K_n) ⟶ 0` of modules over `O(U)`.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.exists_milnor_shortExact_derivedSections`: this sequence.

## References

* [Stacks Project, Tag 0BKX](https://stacks.math.columbia.edu/tag/0BKX)
* [Stacks Project, Tag 0D6K](https://stacks.math.columbia.edu/tag/0D6K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.Cohomology.HypercohomologyEdge

universe u v wRing wModule g

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]

attribute [local instance] evaluation_additive

/-- The Milnor sequence `0 ⟶ R¹lim H^{m-1}(U, K_n) ⟶ H^m(U, L) ⟶ lim H^m(U, K_n) ⟶ 0` of an inverse
system `(K_n)` with derived limit `L`, which is given by its distinguished triangle. The second map
is the one that the projections `L ⟶ K_n` induce. See [Stacks, Tag 0BKX]. -/
theorem exists_milnor_shortExact_derivedSections (U : C)
    (K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{wModule} O))
    [HasProduct fun n : ℕ ↦ K.obj ⟨n⟩]
    (L : DerivedCategory (SheafOfModules.{wModule} O))
    (p : L ⟶ ∏ᶜ fun n : ℕ ↦ K.obj ⟨n⟩)
    (hL : ∃ δ : (∏ᶜ fun n : ℕ ↦ K.obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧,
      Triangle.mk p (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) (n + 1) ≫
            K.map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory (SheafOfModules.{wModule} O)))
    (m : ℤ) :
    let RG := derivedSections O U
    let Hprev := DerivedCategory.homologyFunctor
      (ModuleCat.{wModule} (O.obj.obj (.op U))) (m - 1)
    let Hcur := DerivedCategory.homologyFunctor
      (ModuleCat.{wModule} (O.obj.obj (.op U))) m
    let E := K ⋙ RG
    let Fprev := E ⋙ Hprev
    let Fcur := E ⋙ Hcur
    let dprev : (∏ᶜ fun n : ℕ ↦ Fprev.obj ⟨n⟩) ⟶ (∏ᶜ fun n : ℕ ↦ Fprev.obj ⟨n⟩) :=
      Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ Fprev.obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ Fprev.obj ⟨n⟩) (n + 1) ≫
            Fprev.map (homOfLE (Nat.le_succ n)).op
    ∃ h : HasProduct fun n : ℕ ↦ E.obj ⟨n⟩,
      letI := h
      ∃ (a : RG.obj L ⟶ ∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩)
        (b : (∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩) ⟶ (RG.obj L)⟦(1 : ℤ)⟧),
        let T := Triangle.mk a (Pi.lift fun n : ℕ ↦
          Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) n -
            Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) (n + 1) ≫
              E.map (homOfLE (Nat.le_succ n)).op) b
        T ∈ distTriang (DerivedCategory (ModuleCat.{wModule} (O.obj.obj (.op U)))) ∧
        (∀ n : ℕ, a ≫ Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) n =
          RG.map (p ≫ Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) n)) ∧
        ∃ (ePrev : Hprev.obj (∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩) ≅ ∏ᶜ fun n : ℕ ↦ Fprev.obj ⟨n⟩)
          (i : cokernel dprev ⟶ Hcur.obj (RG.obj L))
          (q : Hcur.obj (RG.obj L) ⟶ limit Fcur)
          (zero : i ≫ q = 0),
          ePrev.hom = piComparison Hprev (fun n : ℕ ↦ E.obj ⟨n⟩) ∧
            cokernel.π dprev ≫ i =
              ePrev.inv ≫ DerivedCategory.HomologySequence.δ T (m - 1) m ∧
            (ShortComplex.mk i q zero).ShortExact ∧
            ∀ n : ℕ, q ≫ limit.π Fcur ⟨n⟩ =
              Hcur.map (RG.map (p ≫ Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) n)) :=
  DCAG.Cohomology.DerivedSectionsMilnor.exists_milnor_shortExact_of_rightDerived
    (SheafOfModules.evaluation O (.op U)) (derivedSections O U)
    ((homotopySections O U).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ)))
    K L p hL m

end DCAG.Cohomology.HypercohomologyEdge

end
