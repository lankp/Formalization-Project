/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/Implications.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.Divisors.QuasiRegular
public import SchemeTheory.Divisors.Stalkwise

/-!
# Implications between the regularity conditions

Regular implies Koszul-regular, which implies `H₁`-regular, which implies quasi-regular.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulSequenceExactOn_of_isRegularSequenceOn`: the
  Koszul complex of a regular sequence of sections is exact in positive degrees.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isIso_quasiRegularMap_of_isKoszulSequenceExactOn`: a
  family whose Koszul complex is exact in degree one is quasi-regular.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularIdealSheaf_of_isRegularIdealSheaf`,
  `DCAG.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegularIdealSheaf_of_isH1RegularIdealSheaf`: the
  implications for ideal sheaves.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_isRegularImmersion`,
  `DCAG.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_isKoszulRegularImmersion`,
  `DCAG.AlgebraicGeometry.RegularIdealSheaf.isQuasiRegularImmersion_of_isH1RegularImmersion`: the
  implications for immersions.

## References

* [Stacks Project, Lemma 31.21.2 (Tag 063K)](https://stacks.math.columbia.edu/tag/063K)
* [Stacks Project, Lemma 31.21.1 (Tag 063C)](https://stacks.math.columbia.edu/tag/063C)
* [Stacks Project, Lemma 31.20.2 (Tag 063E)](https://stacks.math.columbia.edu/tag/063E)
* [Stacks Project, Lemma 15.30.2 (Tag 062F)](https://stacks.math.columbia.edu/tag/062F)
* [Stacks Project, Lemma 15.30.5 (Tag 062I)](https://stacks.math.columbia.edu/tag/062I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.RingTheory.QuasiRegular
open DCAG.RingTheory.RegularIdealSheaf
open DCAG.AlgebraicGeometry.QuasiRegular
open DCAG.RingedSpace

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

/-- A family whose list is weakly regular is Koszul-regular. -/
private theorem isKoszulRegular_of_isWeaklyRegular_ofFn {A : Type*} [CommRing A] {r : ℕ}
    {f : Fin r → A} (h : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    Koszul.IsKoszulRegular f :=
  (Koszul.isKoszulRegularOn_self_iff _).mp
    (Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular.1 h)

section Sequences

variable (X : RingedSpace.{u, u})

/-- The Koszul complex of a regular sequence of sections is exact in positive degrees ([Stacks, Tag
063C]). -/
theorem isKoszulSequenceExactOn_of_isRegularSequenceOn (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) (h : IsRegularSequenceOn X U f) :
    IsKoszulSequenceExactOn X U f (fun j ↦ 0 < j) :=
  (isKoszulSequenceExactOn_iff_forall_germ_isKoszulRegular X U f).mpr fun y hy ↦
    isKoszulRegular_of_isWeaklyRegular_ofFn
      (isWeaklyRegular_germFamily_of_isRegularSequenceOn X U f h y hy)

/-- If the Koszul complex of a family of sections is exact in degree `1`, then its quasi-regularity
map is an isomorphism ([Stacks, Tag 062I]). -/
theorem isIso_quasiRegularMap_of_isKoszulSequenceExactOn (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) (h : IsKoszulSequenceExactOn X U f (fun j ↦ j = 1)) :
    IsIso (quasiRegularMap (X.restrict U.isOpenEmbedding)
      (fun i ↦ sectionOnRestriction X U (f i))).hom :=
  (isQuasiRegularMapIso_iff_forall_germ X U f).mpr fun y hy ↦
    (isQuasiRegularRel_iff_bijective _).mpr
      ((isQuasiRegular_ofFn_iff _).mp
        (Koszul.isQuasiRegular_of_isH1RegularOn
          ((Koszul.isH1RegularOn_self_iff _).mpr
            ((isKoszulSequenceExactOn_iff_forall_germ_isH1Regular X U f).mp h y hy))))

end Sequences

section IdealSheaves

variable (X : RingedSpace.{u, u}) (J : (structureSheafModule X).Submodule)

/-- A regular ideal sheaf is Koszul-regular ([Stacks, Tag 063E]). -/
@[stacks 063E "regular implies Koszul-regular"]
theorem isKoszulRegularIdealSheaf_of_isRegularIdealSheaf (h : IsRegularIdealSheaf X J) :
    IsKoszulRegularIdealSheaf X J := by
  intro x hx
  obtain ⟨U, hxU, r, f, hreg, hgen⟩ := h x hx
  exact ⟨U, hxU, r, f, isKoszulSequenceExactOn_of_isRegularSequenceOn X U f hreg, hgen⟩

/-- An `H₁`-regular ideal sheaf is quasi-regular ([Stacks, Tag 063E]). -/
@[stacks 063E "H₁-regular implies quasi-regular"]
theorem isQuasiRegularIdealSheaf_of_isH1RegularIdealSheaf (h : IsH1RegularIdealSheaf X J) :
    IsQuasiRegularIdealSheaf X J := by
  intro x hx
  obtain ⟨U, hxU, r, f, hh1, hgen⟩ := h x hx
  exact ⟨U, hxU, r, f, isIso_quasiRegularMap_of_isKoszulSequenceExactOn X U f hh1, hgen⟩

end IdealSheaves

section Immersions

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]

/-- A regular immersion is Koszul-regular ([Stacks, Tag 063K]). -/
@[stacks 063K]
theorem isKoszulRegularImmersion_of_isRegularImmersion (h : IsRegularImmersion i) :
    IsKoszulRegularImmersion i :=
  isKoszulRegularIdealSheaf_of_isRegularIdealSheaf
    i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace (definingIdeal i) h

/-- A Koszul-regular immersion is `H₁`-regular ([Stacks, Tag 063K]). -/
@[stacks 063K]
theorem isH1RegularImmersion_of_isKoszulRegularImmersion (h : IsKoszulRegularImmersion i) :
    IsH1RegularImmersion i :=
  IsKoszulRegularIdealSheaf.isH1RegularIdealSheaf h

/-- An `H₁`-regular immersion is quasi-regular ([Stacks, Tag 063K]). -/
@[stacks 063K]
theorem isQuasiRegularImmersion_of_isH1RegularImmersion (h : IsH1RegularImmersion i) :
    IsQuasiRegularImmersion i :=
  isQuasiRegularIdealSheaf_of_isH1RegularIdealSheaf
    i.coborderRange.toScheme.toLocallyRingedSpace.toRingedSpace (definingIdeal i) h

end Immersions

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
