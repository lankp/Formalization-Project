/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Saturation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Preliminaries.MoreOnAlgebra.Homology.ProjectiveDimension.Criteria
public import Preliminaries.MoreOnAlgebra.Perfect.Basic

/-!
# Retracts of perfect objects

Let `R` be a ring, not necessarily commutative. A retract of a perfect object of `D(R)` is perfect.

## Main results

* `DCAG.Perfect.isPerfect_of_pseudoCoherent_of_ext_endpoint_vanishing`: a pseudo-coherent object
  without cohomology below `a` is perfect if its `Ext⁻ᵃ⁺¹` into every module vanishes.
* `DCAG.Perfect.isPerfect_of_retract`: retracts of perfect objects are perfect.

## Implementation notes

Projective amplitude is used in place of Tor amplitude, which needs a commutative ring. Modules are
in `Type (max u v)` for a ring in `Type u`, as in the characterization of pseudo-coherent objects.

## References

* [Stacks Project, Tag 066S](https://stacks.math.columbia.edu/tag/066S)
* [Stacks Project, Tag 0A5P](https://stacks.math.columbia.edu/tag/0A5P)
* [Stacks Project, Tag 0G9A](https://stacks.math.columbia.edu/tag/0G9A)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

universe u v

namespace DCAG.Perfect

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [Ring R]

/-- A pseudo-coherent object of `D(R)` without cohomology below `a` is perfect if
`Ext⁻ᵃ⁺¹(K, N) = 0` for all modules `N`. -/
theorem isPerfect_of_pseudoCoherent_of_ext_endpoint_vanishing
    (K : DerivedCategory (ModuleCat.{max u v} R)) (a : ℤ)
    (hK : PseudoCoherence.IsPseudoCoherent K) (hGE : K.IsGE a)
    (hext : ∀ N : ModuleCat.{max u v} R, Subsingleton (DerivedCategory.Ext K
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v} R) 0).obj N) (-a + 1))) :
    IsPerfect K := by
  obtain ⟨E, ⟨b, _⟩, hE, ⟨e⟩⟩ := PseudoCoherence.finiteProjectiveRepresentative_of_pseudoCoherent hK
  have (i : ℤ) : CategoryTheory.Projective (E.X i) :=
    have := (hE i).2
    (E.X i).projective_of_categoryTheory_projective
  have : E.IsGE a := (DerivedCategory.isGE_Q_obj_iff E a).1
    (DerivedCategory.TStructure.t.isGE_of_iso e.symm a)
  have := (hE a).1
  have hop : finiteProjective R (E.opcycles a) :=
    ⟨.of_surjective _ ((ModuleCat.epi_iff_surjective (E.pOpcycles a)).1 inferInstance),
      (IsProjective.iff_projective _).2
        (ProjectiveDimension.projective_opcycles_of_ext_subsingleton E K e a b hext)⟩
  have h := finiteProjective_truncGE_X E a hE hop
  exact ⟨E.truncGE a, a, b, inferInstance, inferInstance, fun i ↦ (h i).1, fun i ↦ (h i).2,
    ⟨e.symm ≪≫ asIso (DerivedCategory.Q.map (E.πTruncGE a))⟩⟩

/-- A retract of a perfect object of `D(R)` is perfect. -/
@[stacks 066S]
theorem isPerfect_of_retract {X Y : DerivedCategory (ModuleCat.{max u v} R)}
    (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X) (hY : IsPerfect Y) : IsPerfect X := by
  have : IsSplitMono f := ⟨⟨⟨g, hfg⟩⟩⟩
  obtain ⟨Z, q, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT
    (Triangle.mor₃_eq_zero_of_mono₁ _ hT (inferInstanceAs (Mono f)))
  have hX : PseudoCoherence.IsPseudoCoherent X :=
    ((_root_.PseudoCoherence.isPseudoCoherentFrom_and_pseudoCoherent_of_biproduct X Z 0).2
      (isPseudoCoherent_of_isPerfect _ (ObjectProperty.prop_of_iso _ e hY))).1
  obtain ⟨P, a, b, ha, hb, -, hp, ⟨eP⟩⟩ := hY
  have hYa : ProjectiveDimension.HasProjectiveAmplitude Y a b := ⟨P, ⟨eP.symm⟩, hp, ha, hb⟩
  have : Y.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso eP.symm a
  refine isPerfect_of_pseudoCoherent_of_ext_endpoint_vanishing X a hX
    ((X.isGE_iff a).2 fun n hn ↦ ((Y.isGE_iff a).1 inferInstance n hn).of_mono
      ((DerivedCategory.homologyFunctor _ n).map f)) fun N ↦ ?_
  have : Subsingleton (Y ⟶ _) :=
    ProjectiveDimension.subsingleton_ext_of_hasProjectiveAmplitude hYa N (-a + 1)
      (by simp [Set.mem_Icc])
  exact Function.Surjective.subsingleton (f := (f ≫ ·))
    fun u ↦ ⟨g ≫ u, by simp [← Category.assoc, hfg]⟩

end DCAG.Perfect
