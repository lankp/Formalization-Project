/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertSchemeSmoothness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; texts.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Basic
import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen

/-!
# Hilbert families of degree zero

A scheme that is finite locally free of degree zero over another is empty. For a scheme $X$ over $S$
the empty subscheme is therefore the only Hilbert family of degree zero over a scheme $T$, and
$\mathrm{Hilb}^0_{X/S}$ is represented by $S$.

## Main definitions

* `DCAG.Hilbert.familyZero`: the empty subscheme as a Hilbert family of degree zero.

## Main results

* `DCAG.Morphisms.isEmpty_of_isFiniteLocallyFreeOfRank_zero`: a scheme that is finite locally free
  of degree zero over another is empty.
* `DCAG.Hilbert.isIso_hom_of_representsHilbertFunctorOfRank_zero`: the scheme that represents
  $\mathrm{Hilb}^0_{X/S}$ is $S$.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Morphisms

/-- **A morphism from the empty scheme is finite locally free of degree zero.** -/
theorem isFiniteLocallyFreeOfRank_zero_of_isEmpty_source {Z T : Scheme.{u}} (g : Z ⟶ T)
    [IsEmpty Z] : IsFiniteLocallyFreeOfRank g 0 := by
  have hpush : IsZero (pushforwardStructureSheaf g) := by
    refine (IsZero.iff_id_eq_zero _).2 (Scheme.Modules.hom_ext _ _ fun U ↦ ?_)
    have : Subsingleton Γ(pushforwardStructureSheaf g, U) :=
      inferInstanceAs (Subsingleton Γ(Z, g ⁻¹ᵁ U))
    ext x
    exact Subsingleton.elim _ _
  have hfree : IsZero (_root_.SheafOfModules.free (R := T.ringCatSheaf) PEmpty.{u + 1}) := by
    refine (IsZero.iff_id_eq_zero _).2 ((_root_.SheafOfModules.freeHomEquiv _).injective ?_)
    funext a
    exact a.elim
  exact .mk (toIsAffineHom := inferInstance)
    (toIsFiniteLocallyFreeOfRank := SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
      (hfree.iso hpush)
      (SheafOfModules.isFiniteLocallyFreeOfRank_free_of_equiv PEmpty.{u + 1} 0
        (Equiv.equivOfIsEmpty _ _)))

/-- **A scheme that is finite locally free of degree zero over another is empty.** -/
theorem isEmpty_of_isFiniteLocallyFreeOfRank_zero {Z T : Scheme.{u}} (g : Z ⟶ T)
    [h : IsFiniteLocallyFreeOfRank g 0] : IsEmpty Z := by
  obtain ⟨hfin, hflat, -⟩ :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).mp
      (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree g 0)
  let : IsFinite g := hfin
  let : Flat g := hflat
  refine ⟨fun z ↦ ?_⟩
  have h1 := g.one_le_finrank_map z
  have h0 := (isFiniteLocallyFreeOfRank_iff_forall_finrank_eq g 0).mp h (g z)
  lia

end DCAG.Morphisms

namespace DCAG.Hilbert

variable {S : Scheme.{u}}

/-- The ideal sheaf of a Hilbert family of degree zero is the unit ideal sheaf. -/
theorem HilbertFamily.ideal_eq_top {X T : Over S} (D : HilbertFamily X T 0) : D.ideal = ⊤ := by
  have := D.isFiniteLocallyFreeOfRank
  have he : IsEmpty D.ideal.subscheme :=
    DCAG.Morphisms.isEmpty_of_isFiniteLocallyFreeOfRank_zero
      (D.ideal.subschemeι ≫ ((Over.pullback T.hom).obj X).hom)
  rw [← D.ideal.ker_subschemeι]
  exact @Scheme.ker_eq_top_of_isEmpty _ _ D.ideal.subschemeι he

/-- **The empty subscheme as a Hilbert family of degree zero.** -/
def familyZero (X T : Over S) : HilbertFamily X T 0 where
  ideal := ⊤
  isFiniteLocallyFreeOfRank :=
    have : IsEmpty (⊤ : ((Over.pullback T.hom).obj X).left.IdealSheafData).subscheme :=
      inferInstance
    DCAG.Morphisms.isFiniteLocallyFreeOfRank_zero_of_isEmpty_source _

/-- Two morphisms over `S` to a scheme that represents `Hilb^0_{X/S}` are equal. -/
private theorem hom_ext_of_represents_zero {X H T : Over S}
    (hH : RepresentsHilbertFunctorOfRank X H 0) (a b : T ⟶ H) : a = b :=
  hH.family.injective (HilbertFamily.ext
    ((HilbertFamily.ideal_eq_top _).trans (HilbertFamily.ideal_eq_top _).symm))

/-- **The Hilbert functor of degree zero is represented by `S`**: if `H` represents `Hilb^0_{X/S}`,
then `H ⟶ S` is an isomorphism. -/
theorem isIso_hom_of_representsHilbertFunctorOfRank_zero {X H : Over S}
    (hH : RepresentsHilbertFunctorOfRank X H 0) : IsIso H.hom := by
  let T₀ : Over S := Over.mk (𝟙 S)
  let q₀ : T₀ ⟶ H := hH.family.symm (familyZero X T₀)
  let r : H ⟶ T₀ := Over.homMk H.hom
  have hrq : r ≫ q₀ = 𝟙 H := hom_ext_of_represents_zero hH _ _
  have hqr : q₀ ≫ r = 𝟙 T₀ := Over.mkIdTerminal.hom_ext _ _
  let : IsIso r := ⟨q₀, hrq, hqr⟩
  exact (Over.forget S).map_isIso r

end DCAG.Hilbert

end
