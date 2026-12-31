/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SeparatedEqualizer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import Preliminaries.Tags.StacksAttribute

/-!
# Equality of morphisms to a separated algebraic space

Two morphisms `f, g : X ⟶ Y` over `T` agree on a largest subfunctor of `X`, the inverse image of the
relative diagonal of `Y`. If `Y` is separated over `T`, it is a closed subspace. Therefore `f = g`
if they agree on a subspace whose scheme-theoretic closure is `X`. A dense open subspace need not
have this property.

## References

* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
* [Stacks Project, Tag 084N](https://stacks.math.columbia.edu/tag/084N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Equalizer

variable {T X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The relative diagonal of a morphism is a monomorphism. -/
private theorem mono_diagonal (q : Y ⟶ T) : Mono (pullback.diagonal q) :=
  have : IsSplitMono (pullback.diagonal q) :=
    IsSplitMono.mk' ⟨pullback.fst q q, pullback.diagonal_fst q⟩
  inferInstance

/-- The largest subfunctor of `X` on which two morphisms `f, g : X ⟶ Y` over `T` agree. It is the
inverse image of the relative diagonal of `Y` under `(f, g) : X ⟶ Y ×_T Y`. -/
def eqSubfunctor (q : Y ⟶ T) (f g : X ⟶ Y) (hfg : f ≫ q = g ≫ q) : Subfunctor X :=
  (Subfunctor.range (pullback.diagonal q)).preimage (pullback.lift f g hfg)

/-- Two morphisms `a, b : Z ⟶ Y` over `T` are equal if and only if `(a, b) : Z ⟶ Y ×_T Y` factors
through the relative diagonal. -/
private theorem range_lift_le_range_diagonal_iff {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (q : Y ⟶ T) (a b : Z ⟶ Y) (hab : a ≫ q = b ≫ q) :
    Subfunctor.range (pullback.lift a b hab) ≤ Subfunctor.range (pullback.diagonal q) ↔
      a = b := by
  have := mono_diagonal B S hS q
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨r, hr⟩ : ∃ r : Z ⟶ Y, r ≫ pullback.diagonal q = pullback.lift a b hab :=
      ⟨Subfunctor.lift (pullback.lift a b hab) h ≫
        (asIso (Subfunctor.toRange (pullback.diagonal q))).inv, by
          rw [Category.assoc, inv_toRange_comp, Subfunctor.lift_ι]⟩
    have ha : r = a := by simpa using (hr =≫ pullback.fst q q).trans (pullback.lift_fst a b hab)
    have hb : r = b := by simpa using (hr =≫ pullback.snd q q).trans (pullback.lift_snd a b hab)
    exact ha.symm.trans hb
  · rintro rfl
    have hlift : pullback.lift a a hab = a ≫ pullback.diagonal q := by
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      · rw [pullback.lift_snd, Category.assoc, pullback.diagonal_snd, Category.comp_id]
    rw [hlift]
    exact Subfunctor.range_comp_le a (pullback.diagonal q)

/-- A subfunctor of `X` is contained in the agreement locus of `f` and `g` if and only if `f` and
`g` agree on it. -/
theorem le_eqSubfunctor_iff (q : Y ⟶ T) (f g : X ⟶ Y) (hfg : f ≫ q = g ≫ q)
    (U : Subfunctor X) : U ≤ eqSubfunctor B S hS q f g hfg ↔ U.ι ≫ f = U.ι ≫ g := by
  have himage : U.image (pullback.lift f g hfg) =
      Subfunctor.range (U.ι ≫ pullback.lift f g hfg) := by
    rw [Subfunctor.range_comp, Subfunctor.range_ι]
  have hcomp : U.ι ≫ pullback.lift f g hfg = pullback.lift (U.ι ≫ f) (U.ι ≫ g)
      (by rw [Category.assoc, hfg, Category.assoc]) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  rw [eqSubfunctor, ← Subfunctor.image_le_iff, himage, hcomp,
    range_lift_le_range_diagonal_iff]

/-- Two morphisms are equal if and only if their agreement locus is `X`. -/
theorem eqSubfunctor_eq_top_iff (q : Y ⟶ T) (f g : X ⟶ Y) (hfg : f ≫ q = g ≫ q) :
    eqSubfunctor B S hS q f g hfg = ⊤ ↔ f = g := by
  rw [eqSubfunctor, Subfunctor.preimage_eq_top_iff, range_lift_le_range_diagonal_iff]

/-- The agreement locus of two morphisms `X ⟶ Y` over `T` is a closed subspace of `X` if `Y` is
separated over `T`. -/
theorem isClosedSubspace_eqSubfunctor (hT : IsAlgebraicSpace B S hS T)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (q : Y ⟶ T) (f g : X ⟶ Y)
    (hfg : f ≫ q = g ≫ q) (hq : IsSeparated B S hS q) :
    IsClosedSubspace B S hS (eqSubfunctor B S hS q f g hfg) := by
  have := mono_diagonal B S hS q
  refine isClosedSubspace_preimage B S hS (pullback.lift f g hfg) _
    (isAlgebraicSpace_pullback B S hS q q hY hY hT) hX ⟨?_, ?_⟩
  · exact isAlgebraicSpace_of_iso B S hS
      (asIso (Subfunctor.toRange (pullback.diagonal q))) hY
  · have h := MorphismProperty.RespectsIso.precomp _
      (asIso (Subfunctor.toRange (pullback.diagonal q))).inv (pullback.diagonal q) hq
    rwa [inv_toRange_comp] at h

/-- Let `X` and `Y` be algebraic spaces over `T`, with `Y` separated over `T`. Let `U` be an open
subspace of `X` whose scheme-theoretic closure is `X`. Two morphisms `X ⟶ Y` over `T` that agree on
`U` are equal. -/
@[stacks 084N]
theorem eq_of_eq_on_of_schemeTheoreticImageSubfunctor_eq_top (hT : IsAlgebraicSpace B S hS T)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (p : X ⟶ T) (q : Y ⟶ T)
    (f g : X ⟶ Y) (hf : f ≫ q = p) (hg : g ≫ q = p) (U : Subfunctor X)
    (hfg : U.ι ≫ f = U.ι ≫ g)
    (hclosure : schemeTheoreticImageSubfunctor B S hS U.ι = ⊤) (hq : IsSeparated B S hS q) :
    f = g := by
  have hfgT : f ≫ q = g ≫ q := hf.trans hg.symm
  refine (eqSubfunctor_eq_top_iff B S hS q f g hfgT).1 (top_le_iff.1 ?_)
  calc (⊤ : Subfunctor X) = schemeTheoreticImageSubfunctor B S hS U.ι := hclosure.symm
    _ ≤ eqSubfunctor B S hS q f g hfgT :=
        schemeTheoreticImageSubfunctor_le B S hS U.ι
          (isClosedSubspace_eqSubfunctor B S hS hT hX hY q f g hfgT hq)
          (by
            rw [Subfunctor.range_ι]
            exact (le_eqSubfunctor_iff B S hS q f g hfgT U).2 hfg)

end Equalizer

end AlgebraicGeometry.Space

end
