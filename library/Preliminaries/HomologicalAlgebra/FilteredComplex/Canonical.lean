/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Canonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The spectral sequence of a filtered complex

## Main definitions

* `CochainComplex.Filtered.spectralSequenceFunctor`: the functor that maps a filtered complex to
  its spectral sequence.
* `CochainComplex.Filtered.pageIso`: the isomorphism of `E_r^{p,q}` with
  `Z_r^{p,q} / (D_r^{p,q} ⊓ Z_r^{p,q})`.

## Main results

* `CochainComplex.Filtered.exists_pageIso_d`: the differential of the page `r` is induced by that
  of the complex.

## References

* [Stacks Project, Tag 012M](https://stacks.math.columbia.edu/tag/012M)
* [Stacks Project, Tag 012O](https://stacks.math.columbia.edu/tag/012O)
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace CochainComplex

namespace Filtered

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The functor that maps a filtered complex to its spectral sequence, which starts at the page
`0`. -/
@[ega "0 11.2.3" "page part of E(u)"]
noncomputable def spectralSequenceFunctor :
    Filtered C ⥤ CohomologicalSpectralSequence C 0 where
  obj K := filteredSpectralSequence K
  map φ := filteredSpectralSequenceMap φ
  map_id K := filteredSpectralSequenceMap_id K
  map_comp φ ψ := filteredSpectralSequenceMap_comp φ ψ

/-- The functor maps a filtered complex to its spectral sequence. -/
@[simp]
lemma spectralSequenceFunctor_obj (K : Filtered C) :
    spectralSequenceFunctor.obj K = filteredSpectralSequence K :=
  rfl

/-- The functor maps a morphism of filtered complexes to the induced morphism of spectral
sequences. -/
@[simp]
lemma spectralSequenceFunctor_map {K L : Filtered C} (φ : K ⟶ L) :
    spectralSequenceFunctor.map φ = filteredSpectralSequenceMap φ :=
  rfl

/-- The term `E_r^{p,q}` of the spectral sequence of a filtered complex `K` is
`Z_r^{p,q} / (D_r^{p,q} ⊓ Z_r^{p,q})`, a subquotient of `K^{p+q}`. -/
noncomputable def pageIso (K : Filtered C) (r p q : ℤ) (hr : 0 ≤ r) :
    ((spectralSequenceFunctor.obj K).page r hr).X (p, q) ≅
      FilteredComplexSpectralSequence.pageObj K.X (filtrationSubobject K) r p (p + q) :=
  FilteredComplexSpectralSequence.pageXIso K.X (filtrationSubobject K)
    (filtrationSubobject_antitone K) r p q (p + q) hr rfl

/-- There are isomorphisms `E_r^{p,q} ≅ Z_r^{p,q} / (D_r^{p,q} ⊓ Z_r^{p,q})` under which the
differential `d_r^{p,q}` is induced by the differential `K^n ⟶ K^{n+1}` for `n = p + q`. -/
lemma exists_pageIso_d (K : Filtered C) :
    ∃ e : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q),
        ((spectralSequenceFunctor.obj K).page r hr).X (p, q) ≅
          Limits.cokernel (Subobject.ofLE _ _ (inf_le_right :
            FilteredComplexSpectralSequence.boundaries K.X (filtrationSubobject K) r p n ⊓
                FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r p n ≤
              FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r p n)),
      ∀ (r p q n : ℤ) (hr : 0 ≤ r) (hn : n = p + q),
        ∃ δ : (FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r p n : C) ⟶
            (FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r (p + r)
              (n + 1) : C),
          δ ≫ (FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r (p + r)
                (n + 1)).arrow =
              (FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r p n).arrow ≫
                K.X.d n (n + 1) ∧
          Limits.cokernel.π (Subobject.ofLE _ _ (inf_le_right :
              FilteredComplexSpectralSequence.boundaries K.X (filtrationSubobject K) r p n ⊓
                  FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r p n ≤
                FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r p n)) ≫
                (e r p q n hr hn).inv ≫
                ((spectralSequenceFunctor.obj K).page r hr).d (p, q) (p + r, q - r + 1) =
            δ ≫ Limits.cokernel.π (Subobject.ofLE _ _ (inf_le_right :
                FilteredComplexSpectralSequence.boundaries K.X (filtrationSubobject K) r (p + r)
                      (n + 1) ⊓
                    FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r (p + r)
                      (n + 1) ≤
                  FilteredComplexSpectralSequence.cycles K.X (filtrationSubobject K) r (p + r)
                    (n + 1))) ≫
              (e r (p + r) (q - r + 1) (n + 1) hr (by lia)).inv := by
  refine ⟨fun r p q n hr hn ↦ FilteredComplexSpectralSequence.pageXIso K.X (filtrationSubobject K)
    (filtrationSubobject_antitone K) r p q n hr hn, ?_⟩
  intro r p q n hr hn
  subst hn
  refine ⟨FilteredComplexSpectralSequence.deltaCycles K.X (filtrationSubobject K) r p (p + q),
    FilteredComplexSpectralSequence.deltaCycles_arrow K.X (filtrationSubobject K) r p (p + q), ?_⟩
  change Limits.cokernel.π
      (FilteredComplexSpectralSequence.den K.X (filtrationSubobject K) r p (p + q)) ≫
      (FilteredComplexSpectralSequence.pageXIso K.X (filtrationSubobject K)
        (filtrationSubobject_antitone K) r p q (p + q) hr rfl).inv ≫
      ((FilteredComplexSpectralSequence.spectralSequence K.X (filtrationSubobject K)
        (filtrationSubobject_antitone K)).page r hr).d (p, q) (p + r, q - r + 1) =
    FilteredComplexSpectralSequence.deltaCycles K.X (filtrationSubobject K) r p (p + q) ≫
      Limits.cokernel.π
        (FilteredComplexSpectralSequence.den K.X (filtrationSubobject K) r (p + r) (p + q + 1)) ≫
      (FilteredComplexSpectralSequence.pageXIso K.X (filtrationSubobject K)
        (filtrationSubobject_antitone K) r (p + r) (q - r + 1) (p + q + 1) hr (by lia)).inv
  rw [FilteredComplexSpectralSequence.spectralSequence_d,
    FilteredComplexSpectralSequence.pageXIso_inv, Category.id_comp,
    ← Category.assoc, FilteredComplexSpectralSequence.π_comp_pageMap, Category.assoc]

end Filtered

end CochainComplex
