/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/SchemeImageDominant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The scheme-theoretic image of a dominant morphism of schemes

## Main results

* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_eq_top_of_isSchemeTheoreticallyDominant`:
  a scheme-theoretically dominant morphism of schemes has the whole target as its scheme-theoretic
  image in the sense of algebraic spaces.

## References

* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A closed subspace of a scheme of the site is the image of a closed immersion of schemes of the
site. -/
theorem exists_closedImmersion_range {V : BigFppfOver B S hS} (Zs : Subfunctor (yoneda.obj V))
    (hZ : IsClosedSubspace B S hS Zs) :
    ∃ (R : BigFppfOver B S hS) (j : R ⟶ V),
      AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j) ∧
        Zs = Subfunctor.range (yoneda.map j) := by
  have hpull : IsPullback (hZ.2.rep.fst (𝟙 (yoneda.obj V)))
      (yoneda.map (hZ.2.rep.snd (𝟙 (yoneda.obj V)))) Zs.ι (𝟙 (yoneda.obj V)) :=
    hZ.2.rep.isPullback (𝟙 (yoneda.obj V))
  have ha : IsIso (hZ.2.rep.fst (𝟙 (yoneda.obj V))) := hpull.isIso_fst_of_isIso
  refine ⟨_, hZ.2.rep.snd (𝟙 (yoneda.obj V)),
    hZ.2.property (𝟙 (yoneda.obj V)) _ _ hpull, Eq.symm ?_⟩
  calc Subfunctor.range (yoneda.map (hZ.2.rep.snd (𝟙 (yoneda.obj V))))
      = Subfunctor.range (hZ.2.rep.fst (𝟙 (yoneda.obj V)) ≫ Zs.ι) := by rw [hpull.w]; simp
    _ = Zs := by
        rw [Subfunctor.range_comp, Subfunctor.range_eq_top, Subfunctor.image_top,
          Subfunctor.range_ι]

/-- The scheme-theoretic image of a scheme-theoretically dominant morphism of schemes of the site is
the whole target. -/
@[ega "IV 11.10.3" "(iv)"]
theorem schemeTheoreticImageSubfunctor_eq_top_of_isSchemeTheoreticallyDominant
    {A V : BigFppfOver B S hS} (f : A ⟶ V)
    (hdom : IsSchemeTheoreticallyDominant ((BigFppfOver.toScheme B S hS).map f)) :
    schemeTheoreticImageSubfunctor B S hS (yoneda.map f) = ⊤ := by
  obtain ⟨R, j, hj, heq⟩ := exists_closedImmersion_range B S hS
    (schemeTheoreticImageSubfunctor B S hS (yoneda.map f))
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS (yoneda.map f)
      (isAlgebraicSpace_yoneda B S hS V))
  obtain ⟨l, hl⟩ : ∃ l : A ⟶ R, l ≫ j = f := by
    have hmem : Subfunctor.range (yoneda.map f) ≤ Subfunctor.range (yoneda.map j) := by
      rw [← heq]
      exact range_le_schemeTheoreticImageSubfunctor B S hS (yoneda.map f)
    exact hmem (op A) ⟨𝟙 A, by simp⟩
  have hjc := hj
  have hkerJ : ((BigFppfOver.toScheme B S hS).map j).ker = ⊥ := by
    have hle : ((BigFppfOver.toScheme B S hS).map j).ker ≤
        ((BigFppfOver.toScheme B S hS).map f).ker := by
      rw [show (BigFppfOver.toScheme B S hS).map f =
        (BigFppfOver.toScheme B S hS).map l ≫ (BigFppfOver.toScheme B S hS).map j by
          rw [← Functor.map_comp, hl]]
      exact Scheme.Hom.le_ker_comp _ _
    rw [hdom.ker_eq_bot] at hle
    exact le_antisymm hle bot_le
  have hJiso : IsIso ((BigFppfOver.toScheme B S hS).map j) := by
    rw [IsClosedImmersion.isIso_iff_ker_eq_bot]
    exact hkerJ
  have hrefl : (BigFppfOver.toScheme B S hS).ReflectsIsomorphisms := inferInstance
  have : IsIso j := (isIso_iff_of_reflects_iso j (BigFppfOver.toScheme B S hS)).mp hJiso
  rw [heq]
  exact Subfunctor.range_eq_top (yoneda.map j)

end AlgebraicGeometry.Space

end
