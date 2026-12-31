/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorClosedImmersion.lean
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorSupportedInOpenRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; parts of two files in one; names,
texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget

/-!
# Ideal sheaves and monomorphisms

Let $j : X \to Y$ be a monomorphism of schemes. The direct and the inverse image of ideal sheaves
are inverse bijections between the closed subschemes of $X$ that are closed in $Y$ and the closed
subschemes of $Y$ that lie in $X$. The two closed subschemes are isomorphic.

## Main results

* `AlgebraicGeometry.IsClosedImmersion.exists_comp_eq_iff_ker_le`: a morphism factors through a
  closed immersion if and only if its kernel contains that of the closed immersion.
* `AlgebraicGeometry.Scheme.IdealSheafData.map_comap_eq_of_exists_comp_eq`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_map_eq_of_isClosedImmersion_comp`: the two images
  are inverse to each other.
* `AlgebraicGeometry.Scheme.IdealSheafData.isFiniteLocallyFreeOfRank_comap`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isFiniteLocallyFreeOfRank_map`: they preserve the closed
  subschemes that are finite locally free of rank $d$ over a base.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The base change of a monomorphism `i : Z' ⟶ Z` along `z : A ⟶ Z` is an isomorphism if and only
if `z` factors through `i`. -/
theorem isIso_pullback_snd_iff_exists_comp_eq {A Z' Z : Scheme.{u}} (i : Z' ⟶ Z) [Mono i]
    (z : A ⟶ Z) : IsIso (pullback.snd i z) ↔ ∃ l : A ⟶ Z', l ≫ i = z := by
  refine ⟨fun _ ↦ ⟨inv (pullback.snd i z) ≫ pullback.fst i z, ?_⟩, fun ⟨l, hl⟩ ↦ ?_⟩
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  · have : IsSplitEpi (pullback.snd i z) :=
      ⟨⟨pullback.lift l (𝟙 A) (by simpa using hl), pullback.lift_snd _ _ _⟩⟩
    exact isIso_of_mono_of_isSplitEpi _

/-- **A morphism factors through a closed immersion `c` if and only if its kernel contains that of
`c`.** -/
theorem IsClosedImmersion.exists_comp_eq_iff_ker_le {A C P : Scheme.{u}} (c : C ⟶ P)
    [IsClosedImmersion c] (a : A ⟶ P) : (∃ l : A ⟶ C, l ≫ c = a) ↔ c.ker ≤ a.ker :=
  ⟨fun ⟨l, hl⟩ ↦ hl ▸ Scheme.Hom.le_ker_comp l c,
    fun h ↦ ⟨IsClosedImmersion.lift c a h, IsClosedImmersion.lift_fac c a h⟩⟩

/-- The kernel of a base change of a closed immersion is the inverse image of its kernel. -/
theorem IsClosedImmersion.ker_comap_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [IsClosedImmersion g] :
    g.ker.comap f = fst.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← h.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

namespace Scheme.IdealSheafData

variable {X Y T : Scheme.{u}} (j : X ⟶ Y)

/-- The closed subscheme of `K.comap j` maps to that of `K` over `j`. -/
theorem comapIso_hom_snd_subschemeι (K : Y.IdealSheafData) :
    ((K.comapIso j).hom ≫ pullback.snd j K.subschemeι) ≫ K.subschemeι =
      (K.comap j).subschemeι ≫ j := by
  rw [Category.assoc, ← pullback.condition, comapIso_hom_fst_assoc]

section Comap

variable [Mono j] {K : Y.IdealSheafData} (h : ∃ l, l ≫ j = K.subschemeι)
include h

/-- A closed subscheme of `Y` that lies in `X` is isomorphic to its inverse image in `X`. -/
theorem exists_iso_comap_of_exists_comp_eq :
    ∃ e : (K.comap j).subscheme ≅ K.subscheme,
      e.hom ≫ K.subschemeι = (K.comap j).subschemeι ≫ j := by
  have := (isIso_pullback_snd_iff_exists_comp_eq j K.subschemeι).mpr h
  exact ⟨K.comapIso j ≪≫ asIso (pullback.snd j K.subschemeι), comapIso_hom_snd_subschemeι j K⟩

/-- **A closed subscheme of `Y` that lies in `X` is the direct image of its inverse image.** -/
theorem map_comap_eq_of_exists_comp_eq : (K.comap j).map j = K := by
  obtain ⟨e, he⟩ := exists_iso_comap_of_exists_comp_eq j h
  rw [map, ← he, Scheme.Hom.ker_comp_of_isIso, ker_subschemeι]

/-- The inverse image in `X` of a closed subscheme of `Y` that lies in `X` is finite locally free of
rank `d` over `T` if the closed subscheme is. -/
theorem isFiniteLocallyFreeOfRank_comap {p : Y ⟶ T} {q : X ⟶ T} (hq : j ≫ p = q) {d : ℕ}
    (hK : DCAG.Morphisms.IsFiniteLocallyFreeOfRank (K.subschemeι ≫ p) d) :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank ((K.comap j).subschemeι ≫ q) d := by
  obtain ⟨e, he⟩ := exists_iso_comap_of_exists_comp_eq j h
  rw [← hq, ← reassoc_of% he]
  exact DCAG.Morphisms.isFiniteLocallyFreeOfRank_precomp e _ hK

end Comap

section Map

variable (I : X.IdealSheafData) [IsClosedImmersion (I.subschemeι ≫ j)]

/-- A closed subscheme of `X` that is closed in `Y` is isomorphic to its direct image. -/
theorem exists_iso_map_of_isClosedImmersion_comp :
    ∃ e : (I.map j).subscheme ≅ I.subscheme, e.hom ≫ I.subschemeι ≫ j = (I.map j).subschemeι := by
  have h : (I.subschemeι ≫ j).ker = (I.map j).subschemeι.ker := (ker_subschemeι _).symm
  have := IsClosedImmersion.isIso_lift (I.subschemeι ≫ j) (I.map j).subschemeι h
  exact ⟨asIso (IsClosedImmersion.lift _ _ h.le), IsClosedImmersion.lift_fac _ _ _⟩

/-- **A closed subscheme of `X` that is closed in `Y` is the inverse image of its direct image.** -/
theorem comap_map_eq_of_isClosedImmersion_comp [Mono j] : (I.map j).comap j = I := by
  obtain ⟨e, he⟩ := exists_iso_map_of_isClosedImmersion_comp j I
  obtain ⟨e', he'⟩ := exists_iso_comap_of_exists_comp_eq j (K := I.map j)
    ⟨e.hom ≫ I.subschemeι, by rw [Category.assoc, he]⟩
  have h : ((I.map j).comap j).subschemeι = (e' ≪≫ e).hom ≫ I.subschemeι := by
    rw [← cancel_mono j, ← he', ← he, Iso.trans_hom, Category.assoc, Category.assoc]
  rw [← ker_subschemeι ((I.map j).comap j), h, Scheme.Hom.ker_comp_of_isIso, ker_subschemeι]

/-- The direct image in `Y` of a closed subscheme of `X` that is closed in `Y` is finite locally
free of rank `d` over `T` if the closed subscheme is. -/
theorem isFiniteLocallyFreeOfRank_map {p : Y ⟶ T} {q : X ⟶ T} (hq : j ≫ p = q) {d : ℕ}
    (hI : DCAG.Morphisms.IsFiniteLocallyFreeOfRank (I.subschemeι ≫ q) d) :
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank ((I.map j).subschemeι ≫ p) d := by
  obtain ⟨e, he⟩ := exists_iso_map_of_isClosedImmersion_comp j I
  rw [← he, Category.assoc, Category.assoc, hq]
  exact DCAG.Morphisms.isFiniteLocallyFreeOfRank_precomp e _ hI

end Map

end Scheme.IdealSheafData

end AlgebraicGeometry

end
