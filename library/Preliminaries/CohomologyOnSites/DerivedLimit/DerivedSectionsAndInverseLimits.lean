/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/DerivedSectionsAndInverseLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorTriangleShortExact

/-!
# Derived sections and derived limits

Let `(C, O)` be a ringed site, `U` an object of `C` and `(Kₙ)` an inverse system in `D(O)` with
derived limit `L`.  There is a short exact sequence
`0 ⟶ R¹lim H^{m-1}(U, Kₙ) ⟶ H^m(U, L) ⟶ lim H^m(U, Kₙ) ⟶ 0`.

## Main results

* `DCAG.Cohomology.DerivedSectionsMilnor.exists_milnor_shortExact_of_rightDerived`: the sequence for
  a right derived functor.
* `DCAG.Cohomology.DerivedSectionsMilnor.exists_shortExact_limOne_cohomology_derivedSections`: the
  sequence above.

## Implementation notes

`R¹lim` is the cokernel of the map `(xₙ) ↦ (xₙ - f(xₙ₊₁))` on the product.  The maps of the sequence
are described by the connecting map of a distinguished triangle and by the projections.

## References

* [Stacks Project, Tag 0D6K](https://stacks.math.columbia.edu/tag/0D6K)
* [Stacks Project, Tag 08U1](https://stacks.math.columbia.edu/tag/08U1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry DCAG.Cohomology.Localization

namespace DCAG.Cohomology.DerivedSectionsMilnor

universe w w₁ w₂ v₁ v₂ u₁ u₂ u v g

attribute [local instance] HasDerivedCategory.standard

section General

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  [IsGrothendieckAbelian.{w} A]
  [HasProductsOfShape ℕ B] [HasExactLimitsOfShape (Discrete ℕ) B] [HasLimitsOfShape ℕᵒᵖ B]

/-- Let `RF` be the right derived functor of an additive functor `F` that preserves countable
products, with values in a category in which these are exact, and let `L` be a derived limit of an
inverse system `(Kₙ)`.  Then `RF(L)` is a derived limit of `(RF(Kₙ))`, and there is a short exact
sequence `0 ⟶ R¹lim H^{m-1}(RF(Kₙ)) ⟶ H^m(RF(L)) ⟶ lim H^m(RF(Kₙ)) ⟶ 0`. -/
theorem exists_milnor_shortExact_of_rightDerived
    (F : A ⥤ B) [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (K : ℕᵒᵖ ⥤ DerivedCategory A) [HasProduct fun n : ℕ ↦ K.obj ⟨n⟩]
    (L : DerivedCategory A) (p : L ⟶ ∏ᶜ fun n : ℕ ↦ K.obj ⟨n⟩)
    (hL : ∃ δ : (∏ᶜ fun n : ℕ ↦ K.obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧,
      Triangle.mk p (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) (n + 1) ≫
            K.map (homOfLE (Nat.le_succ n)).op) δ ∈ distTriang (DerivedCategory A))
    (m : ℤ) :
    let Hprev := DerivedCategory.homologyFunctor B (m - 1)
    let Hcur := DerivedCategory.homologyFunctor B m
    let E := K ⋙ RF
    let Fprev := E ⋙ Hprev
    let Fcur := E ⋙ Hcur
    let dprev : (∏ᶜ fun n : ℕ ↦ Fprev.obj ⟨n⟩) ⟶ (∏ᶜ fun n : ℕ ↦ Fprev.obj ⟨n⟩) :=
      Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ Fprev.obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ Fprev.obj ⟨n⟩) (n + 1) ≫
            Fprev.map (homOfLE (Nat.le_succ n)).op
    ∃ h : HasProduct fun n : ℕ ↦ E.obj ⟨n⟩,
      letI := h
      ∃ (a : RF.obj L ⟶ ∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩)
        (b : (∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩) ⟶ (RF.obj L)⟦(1 : ℤ)⟧),
        let T := Triangle.mk a (Pi.lift fun n : ℕ ↦
          Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) n -
            Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) (n + 1) ≫
              E.map (homOfLE (Nat.le_succ n)).op) b
        T ∈ distTriang (DerivedCategory B) ∧
        (∀ n : ℕ, a ≫ Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) n =
          RF.map (p ≫ Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) n)) ∧
        ∃ (ePrev : Hprev.obj (∏ᶜ fun n : ℕ ↦ E.obj ⟨n⟩) ≅ ∏ᶜ fun n : ℕ ↦ Fprev.obj ⟨n⟩)
          (i : cokernel dprev ⟶ Hcur.obj (RF.obj L))
          (q : Hcur.obj (RF.obj L) ⟶ limit Fcur)
          (zero : i ≫ q = 0),
          ePrev.hom = piComparison Hprev (fun n : ℕ ↦ E.obj ⟨n⟩) ∧
            cokernel.π dprev ≫ i =
              ePrev.inv ≫ DerivedCategory.HomologySequence.δ T (m - 1) m ∧
            (ShortComplex.mk i q zero).ShortExact ∧
            ∀ n : ℕ, q ≫ limit.π Fcur ⟨n⟩ =
              Hcur.map (RF.map (p ≫ Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) n)) := by
  intro Hprev Hcur E Fprev Fcur dprev
  obtain ⟨h₀, δ, hδ⟩ := DCAG.Injectives.isDerivedLimit_map_rightDerivedFunctor F RF α K L p hL
  have h : HasProduct fun n : ℕ ↦ E.obj ⟨n⟩ := h₀
  have hπ (n : ℕ) : (RF.map p ≫ piComparison RF fun n : ℕ ↦ K.obj ⟨n⟩) ≫
      Pi.π (fun n : ℕ ↦ E.obj ⟨n⟩) n = RF.map (p ≫ Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) n) := by
    rw [Category.assoc, RF.map_comp]
    exact congrArg (RF.map p ≫ ·) (piComparison_comp_π RF (fun n : ℕ ↦ K.obj ⟨n⟩) n)
  obtain ⟨ePrev, i, q, zero, he, hi, hq, hse⟩ :=
    DerivedCategory.exists_milnor_shortExact_of_distTriang E (RF.obj L) _ δ hδ m
  exact ⟨h, _, δ, hδ, hπ, ePrev, i, q, zero, he, hi, hse, fun n ↦ by
    rw [hq n, ← Functor.map_comp, hπ n]⟩

end General

section RingedSite

/-- Let `L` be a derived limit of an inverse system `(Kₙ)` in `D(O)`.  Then `RΓ(U, L)` is a derived
limit of `(RΓ(U, Kₙ))`, and there is a short exact sequence
`0 ⟶ R¹lim H^{m-1}(U, Kₙ) ⟶ H^m(U, L) ⟶ lim H^m(U, Kₙ) ⟶ 0`. -/
@[stacks 0D6K "short exact sequence over an object"]
theorem exists_shortExact_limOne_cohomology_derivedSections (X : RingedSite.{u, u, u}) (U : X.C)
    [HasSheafify X.J AddCommGrpCat.{u}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [IsGrothendieckAbelian.{g} (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))]
    (K : ℕᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    [HasProduct fun n : ℕ ↦ K.obj ⟨n⟩]
    (L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (p : L ⟶ ∏ᶜ fun n : ℕ ↦ K.obj ⟨n⟩)
    (hL : ∃ δ : (∏ᶜ fun n : ℕ ↦ K.obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧,
      Triangle.mk p (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ K.obj ⟨n⟩) (n + 1) ≫
            K.map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang
          (DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))))
    (m : ℤ) :
    let RG := derivedSectionsOverObject X U
    let Hprev := DerivedCategory.homologyFunctor AddCommGrpCat.{u} (m - 1)
    let Hcur := DerivedCategory.homologyFunctor AddCommGrpCat.{u} m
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
        T ∈ distTriang (DerivedCategory AddCommGrpCat.{u}) ∧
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
  have : PreservesLimitsOfShape (Discrete ℕ)
      (SheafOfModules.evaluation.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (op U)) :=
    SheafOfModules.evaluationPreservesLimitsOfShape.{u}
      (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O) (D := Discrete ℕ) (op U)
  exists_milnor_shortExact_of_rightDerived (sectionsOverObject X U)
    (derivedSectionsOverObject X U)
    ((homotopySectionsOverObject X U).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ)))
    K L p hL m

end RingedSite

end DCAG.Cohomology.DerivedSectionsMilnor
