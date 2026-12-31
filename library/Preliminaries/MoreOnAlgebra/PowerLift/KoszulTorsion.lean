/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/PowerLift/KoszulTorsion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedComplete.KoszulTensorVanishing
public import Preliminaries.MoreOnAlgebra.ExtendMap
import Preliminaries.MoreOnAlgebra.HomotopyCofiber
public import Preliminaries.MoreOnAlgebra.PowerLift.SingleTorsion
import all Preliminaries.MoreOnAlgebra.HomotopyCofiber

/-!
# Morphisms from a Koszul complex to a complex with power-torsion cohomology

Let `f₁, …, f_r` and `g` be elements of a commutative ring `A` and `E` an object of `D(A)`. If the
cohomology of `E` in the degrees `-r, …, 0` is `g`-power torsion, then so is the group of morphisms
from the Koszul complex of `f₁, …, f_r` to `E`.

## Main results

* `DCAG.Koszul.PowerLift.homPowerTorsion_koszul`: the statement above.

## Implementation notes

The Koszul complex of a sequence with a further entry `a` is the mapping cone of the multiplication
by `a`. Private lemmas on such cones are taken from
`Preliminaries.MoreOnAlgebra.HomotopyCofiber` by `import all`. The derived
category is an argument.

## References

* [Stacks Project, Tag 08E3](https://stacks.math.columbia.edu/tag/08E3)
* [Stacks Project, Tag 0629](https://stacks.math.columbia.edu/tag/0629)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u w

namespace DCAG.Koszul.PowerLift

variable {A : Type u} [CommRing A]

/-- The Koszul complex of a sequence of length `r` as a cochain complex in the degrees `-r, …, 0`.
-/
private abbrev koszulCochain {r : ℕ} (f : Fin r → A) : CochainComplex (ModuleCat.{u} A) ℤ :=
  (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj (Koszul.seqComplex f)

/-- The Koszul complex of a sequence as an object of `D(A)`. -/
private abbrev koszulObj [HasDerivedCategory.{w} (ModuleCat.{u} A)] {r : ℕ} (f : Fin r → A) :
    DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Q.obj (koszulCochain f)

/-- The ring in degree `j`, as an object of `D(A)`. -/
private abbrev ringAt (A : Type u) [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (j : ℤ) : DerivedCategory (ModuleCat.{u} A) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} A) j).obj (ModuleCat.of A A)

/-- The Koszul complex of `f₁, …, f_r, a` is the mapping cone of the multiplication by `a` on that
of `f₁, …, f_r`. -/
private theorem exists_iso_koszulCochain_snoc {r : ℕ} (f : Fin r → A) (a : A) :
    Nonempty (koszulCochain (Fin.snoc f a) ≅
      CochainComplex.mappingCone (a • 𝟙 (koszulCochain f))) := by
  obtain ⟨e1⟩ := Koszul.seqComplex_snoc_iso_cone f a
  let e3 : Koszul.seqComplex (Fin.snoc f a) ≅
      HomologicalComplex.homotopyCofiber (a • 𝟙 (Koszul.seqComplex f)) :=
    e1 ≪≫ (Koszul.cofiberIsoCone.{u, u} (Koszul.seqComplex f) (a • 𝟙 _)).symm
  have h : HomologicalComplex.extendMap (a • 𝟙 (Koszul.seqComplex f))
      ComplexShape.embeddingDownNat = a • 𝟙 (koszulCochain f) :=
    (HomologicalComplex.extendMap_smul a _ _).trans
      (congrArg (a • ·) (HomologicalComplex.extendMap_id _ _))
  exact ⟨(ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).mapIso e3 ≪≫
    Koszul.extendHomotopyCofiberIso _ _ (a • 𝟙 (Koszul.seqComplex f)) ≪≫
    eqToIso (congrArg (fun φ : koszulCochain f ⟶ koszulCochain f ↦
      CochainComplex.mappingCone φ) h)⟩

/-- Let `K` be the Koszul complex of a sequence of length `r`. If the groups of morphisms from
`A[-j]` to `E` are `g`-power torsion for `-r - m ≤ j ≤ -m`, then so is that from `K[m]` to `E`. -/
private theorem homPowerTorsion_koszulObj_shift [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (g : A) (E : DerivedCategory (ModuleCat.{u} A)) :
    ∀ (r : ℕ) (f : Fin r → A) (m : ℤ),
      (∀ j : ℤ, -(r : ℤ) - m ≤ j → j ≤ -m → HomPowerTorsion g (ringAt A j) E) →
      HomPowerTorsion g ((koszulObj f)⟦m⟧) E := by
  intro r
  induction r with
  | zero =>
    intro f m hgen
    let e : koszulObj f ≅ ringAt A 0 := KoszulTensorVanishing.koszulEmptyIsoSingle f
    refine HomPowerTorsion.of_iso
      ((((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso m (-m) 0
            (by lia)).app (ModuleCat.of A A)).symm ≪≫
        ((shiftFunctor (DerivedCategory (ModuleCat.{u} A)) m).mapIso e).symm) ?_
    exact hgen (-m) (by lia) (by lia)
  | succ r ih =>
    intro f m hgen
    have hs : Fin.snoc (fun i : Fin r ↦ f i.castSucc) (f (Fin.last r)) = f := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    have h₂ : HomPowerTorsion g ((koszulObj (fun i : Fin r ↦ f i.castSucc))⟦m⟧) E :=
      ih _ m (fun j hj₁ hj₂ ↦ hgen j (by lia) hj₂)
    have h₁' : HomPowerTorsion g ((koszulObj (fun i : Fin r ↦ f i.castSucc))⟦m + 1⟧) E :=
      ih _ (m + 1) (fun j hj₁ hj₂ ↦ hgen j (by lia) (by lia))
    have h₁ : HomPowerTorsion g
        (((koszulObj (fun i : Fin r ↦ f i.castSucc))⟦m⟧)⟦(1 : ℤ)⟧) E :=
      HomPowerTorsion.of_iso
        ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} A)) m 1 (m + 1) rfl).app
          (koszulObj (fun i : Fin r ↦ f i.castSucc))) h₁'
    obtain ⟨e⟩ := exists_iso_koszulCochain_snoc (fun i : Fin r ↦ f i.castSucc) (f (Fin.last r))
    rw [← hs]
    exact HomPowerTorsion.of_iso ((shiftFunctor _ m).mapIso (DerivedCategory.Q.mapIso e)).symm
      (.of_distTriang₃ _ (Triangle.shift_distinguished _
        (DerivedCategory.mappingCone_triangle_distinguished
          (f (Fin.last r) • 𝟙 (koszulCochain (fun i : Fin r ↦ f i.castSucc)))) m) h₂ h₁)

/-- If the cohomology of `E` in the degrees `-r, …, 0` is `g`-power torsion, then so is the group of
morphisms in `D(A)` from the Koszul complex of `f₁, …, f_r` to `E`. -/
theorem homPowerTorsion_koszul [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (g : A) (E : DerivedCategory (ModuleCat.{u} A)) {r : ℕ}
    (f : Fin r → A)
    (hE : ∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ 0 →
      ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj E, ∃ k : ℕ, g ^ k • x = 0) :
    HomPowerTorsion g
      (DerivedCategory.Q.obj
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).obj
          (Koszul.seqComplex f))) E := by
  have h := homPowerTorsion_koszulObj_shift g E r f 0
    (fun j hj₁ hj₂ ↦ homPowerTorsion_singleRing g j E (hE j (by lia) (by lia)))
  exact HomPowerTorsion.of_iso
    ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} A)) ℤ).app (koszulObj f)) h

end DCAG.Koszul.PowerLift
