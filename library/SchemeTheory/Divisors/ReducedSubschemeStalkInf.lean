/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ReducedSubschemeStalkInf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# The ideal sheaf of a reduced closed subscheme as a finite infimum of stalk ideals

Let `I` be an ideal sheaf on a scheme `X` whose closed subscheme `I.subscheme` is reduced, and
let `g : Y ⟶ I.subscheme` be a surjective morphism.  Then `I` is recovered as the kernel of the
composite `g ≫ I.subschemeι`, and if `Y` is covered by finitely many open immersions `ε j`, the
ideal that `I` induces in each local ring of `X` is the infimum of the ideals induced by the
kernels of the morphisms `ε j ≫ g ≫ I.subschemeι`.

## Main results

* `AlgebraicGeometry.IdealSheafData.stalk_iInf_fin`: the ideal induced in a local ring by a finite
  infimum of ideal sheaves is the infimum of the induced ideals.

## Implementation notes

For the first statement the inequality `I ≤ (g ≫ I.subschemeι).ker` is formal, from
`AlgebraicGeometry.Scheme.Hom.le_ker_comp` and
`AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι`.  The reverse inequality uses that a
reduced closed subscheme is determined by its support: `I` is the vanishing ideal of `I.support`,
and the support of the kernel contains the range of `g ≫ I.subschemeι`, which is the range of
`I.subschemeι` because `g` is surjective.

The second statement is proved sectionwise.  A section of `𝒪_Y` whose restriction along each
`ε i` vanishes has vanishing germ at every point, because the stalk maps of an open immersion are
isomorphisms, hence the section is zero.

The stalk computation reduces, on an affine open neighbourhood of the point, to the statement that
localization commutes with finite infima of ideals, `IsLocalization.map_inf`.

## References

* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Localization commutes with the infimum of a finite family of ideals indexed by a `Finset`. -/
private theorem Ideal.map_finsetInf_algebraMap_of_isLocalization
    {R S : Type*} [CommRing R] [CommRing S] (M : Submonoid R) [Algebra R S]
    [IsLocalization M S] {ι : Type*} (s : Finset ι) (I : ι → Ideal R) :
    (s.inf I).map (algebraMap R S) = s.inf fun i ↦ (I i).map (algebraMap R S) := by
  classical
  refine Finset.induction_on s (by simp [_root_.Ideal.map_top]) ?_
  intro a s _ ih
  rw [Finset.inf_insert, Finset.inf_insert, IsLocalization.map_inf M S, ih]

/-- Localization commutes with the infimum of a family of ideals indexed by `Fin m`. -/
private theorem Ideal.map_iInf_fin_algebraMap_of_isLocalization
    {R S : Type*} [CommRing R] [CommRing S] (M : Submonoid R) [Algebra R S]
    [IsLocalization M S] {m : ℕ} (I : Fin m → Ideal R) :
    (⨅ j, I j).map (algebraMap R S) = ⨅ j, (I j).map (algebraMap R S) := by
  rw [← Finset.inf_univ_eq_iInf I,
    ← Finset.inf_univ_eq_iInf fun j ↦ (I j).map (algebraMap R S),
    Ideal.map_finsetInf_algebraMap_of_isLocalization M]

/-- **The ideal induced in a local ring by a finite infimum of ideal sheaves is the infimum of
the induced ideals.** -/
theorem IdealSheafData.stalk_iInf_fin
    {X : Scheme.{u}} [IsLocallyNoetherian X] {m : ℕ} (F : Fin m → X.IdealSheafData) (x : X) :
    IdealSheafData.stalk (⨅ j, F j) x = ⨅ j, IdealSheafData.stalk (F j) x := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) (by simp)
  simp_rw [IdealSheafData.stalk_eq_map_germ _ x ⟨U, hU⟩ hxU]
  rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  exact @Ideal.map_iInf_fin_algebraMap_of_isLocalization _ _ _ _
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.algebra_section_stalk ⟨x, hxU⟩)
    (hU.isLocalization_stalk ⟨x, hxU⟩) m _

end AlgebraicGeometry

end
