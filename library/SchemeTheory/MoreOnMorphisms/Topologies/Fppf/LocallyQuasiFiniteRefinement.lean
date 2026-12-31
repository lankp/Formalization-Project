/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/LocallyQuasiFiniteRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.QuasiFiniteSlices
public import SchemeTheory.TopologiesOnSchemes.Fppf.FiniteFreeDomination

/-!
# Locally quasi-finite refinements of fppf coverings

## Main results

* `AlgebraicGeometry.hasLocallyQuasiFiniteRefinement`: every fppf covering has a refinement by an
  fppf covering with locally quasi-finite members.
* `DCAG.Topologies.Fppf.exists_openCover_finiteLocallyFree_refinement`: every fppf covering has a
  refinement composed of an open covering, a finite locally free surjection, an open covering and a
  finite locally free surjection.

## References

* [Stacks Project, Tag 0572](https://stacks.math.columbia.edu/tag/0572)
* [Stacks Project, Tag 05WN](https://stacks.math.columbia.edu/tag/05WN)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry

/-- Every fppf covering has a refinement by an fppf covering whose members are locally quasi-finite.
-/
@[stacks 0572]
theorem hasLocallyQuasiFiniteRefinement {S : Scheme.{u}} (𝒰 : S.Cover.{v} Scheme.fppfPrecoverage) :
    HasLocallyQuasiFiniteRefinement 𝒰 := by
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage :=
    inferInstanceAs (Scheme.JointlySurjective
      (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)))
  have h (s : S) : ∃ (i : 𝒰.I₀) (T : Scheme.{u}) (g : T ⟶ S) (h : T ⟶ 𝒰.X i), h ≫ 𝒰.f i = g ∧
      (Flat g ∧ LocallyOfFinitePresentation g) ∧
      (LocallyOfFiniteType g ∧ LocallyQuasiFinite g) ∧ s ∈ Set.range g := by
    obtain ⟨i, hi⟩ := 𝒰.exists_eq s
    have hfi : Flat (𝒰.f i) ∧ LocallyOfFinitePresentation (𝒰.f i) := 𝒰.map_prop i
    have := hfi.1
    have := hfi.2
    obtain ⟨T, g, h, hfac, hflat, hlfp, hlft, hlqf, hs⟩ :=
      exists_flat_locallyQuasiFinite_factorization_through (𝒰.f i) s hi
    exact ⟨i, T, g, h, hfac, ⟨hflat, hlfp⟩, ⟨hlft, hlqf⟩, hs⟩
  choose i T g h hfac hfppf hqf hs using h
  exact ⟨Scheme.Cover.mkOfCovers S T g (fun s ↦ ⟨s, hs s⟩) hfppf, ⟨⟨i, h, hfac⟩⟩, hqf⟩

end AlgebraicGeometry

namespace DCAG.Topologies.Fppf

/-- Every fppf covering has a refinement by a family obtained from an open covering, finite locally
free surjections onto its members, open coverings of their sources, and finite locally free
surjections onto the members of these. -/
@[stacks 05WN]
theorem exists_openCover_finiteLocallyFree_refinement (S : Scheme.{u})
    (𝒮 : S.Cover.{v} Scheme.fppfPrecoverage) :
    ∃ (𝒰 : S.OpenCover.{max u v})
      (W : 𝒰.I₀ → Scheme.{u})
      (g : ∀ j, W j ⟶ 𝒰.X j)
      (𝒲 : ∀ j, (W j).OpenCover.{max u v})
      (T : ∀ j, (𝒲 j).I₀ → Scheme.{u})
      (h : ∀ j k, T j k ⟶ (𝒲 j).X k),
      (∀ j, Surjective (g j) ∧ DCAG.Morphisms.IsFiniteLocallyFree (g j)) ∧
      (∀ j k, Surjective (h j k) ∧ DCAG.Morphisms.IsFiniteLocallyFree (h j k)) ∧
      Presieve.ofArrows
          (fun jk : Σ j, (𝒲 j).I₀ ↦ T jk.1 jk.2)
          (fun jk ↦ h jk.1 jk.2 ≫ (𝒲 jk.1).f jk.2 ≫ g jk.1 ≫ 𝒰.f jk.1) ∈
        Scheme.fppfPrecoverage S ∧
      ∀ j k, ∃ i, ∃ l : T j k ⟶ 𝒮.X i,
        l ≫ 𝒮.f i = h j k ≫ (𝒲 j).f k ≫ g j ≫ 𝒰.f j :=
  exists_openCover_finiteLocallyFree_refinement_of_locallyQuasiFinite S 𝒮
    (hasLocallyQuasiFiniteRefinement 𝒮)

end DCAG.Topologies.Fppf
