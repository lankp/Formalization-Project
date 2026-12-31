/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/LocalApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModulesOfLE
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
import Preliminaries.DerivedCategories.Embedding.StupidTruncHomology
import Preliminaries.DerivedCategories.StrictlyPerfectApproximation

/-!
# Approximations by strictly perfect complexes with no terms above a degree

Let `X` be a ringed space and let `K` be an `m`-pseudo-coherent object of the derived category of
`O_X`-modules whose cohomology vanishes in degrees above `r`, where `m ≤ r`. Then `K` is
approximated locally by strictly perfect complexes with no terms in degrees above `r`: the
truncation `τ^{≤ r}` of a strictly perfect approximation is strictly perfect on a smaller open.

## Main results

* `AlgebraicGeometry.RingedSpace.exists_local_homotopy_zero_of_le`: a morphism from a strictly
  perfect complex to a complex without cohomology is locally null homotopic.
* `AlgebraicGeometry.RingedSpace.exists_strictlyPerfect_approximation_boundedAbove`: the
  approximation.

## References

* [Stacks Project, Tag 08C7](https://stacks.math.columbia.edu/tag/08C7)
* [Stacks Project, Tag 08DN](https://stacks.math.columbia.edu/tag/08DN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

universe u d

variable {X : RingedSpace.{u, u}} {U : Opens X.carrier}
  {P F : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}

/-- Let `α : P ⟶ F` be a morphism of complexes of `O_U`-modules with `P` strictly perfect and
`Pⁱ = 0` for `i < a`. If `Hⁱ(F) = 0` for `i ≥ a`, then every point of `U` has an open neighbourhood
`W ≤ U` in `X` on which `α` is null homotopic. -/
theorem exists_local_homotopy_zero_of_le (α : P ⟶ F) (a : ℤ) (hP : IsStrictlyPerfect P)
    (hPa : ∀ i : ℤ, i < a → IsZero (P.X i)) (hF : ∀ i : ℤ, a ≤ i → IsZero (F.homology i))
    (x : X.carrier) (hxU : x ∈ U) :
    ∃ (W : Opens X.carrier) (hWU : W ≤ U), x ∈ W ∧
      Nonempty (Homotopy
        (((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).map α) 0) := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := CochainComplex (OXMod.{u, u} (X.restrict _)) ℤ)
  obtain ⟨W, hWU, hxW, β, ⟨H⟩⟩ := exists_local_lift_homotopy_of_le α (0 : Z ⟶ F) a hP hPa
    (fun j hj ↦ ((HomologicalComplex.homologyFunctor _ _ j).map_isZero hZ).isIso (hF j hj.le) _)
    ((hF a le_rfl).epi _) x hxU
  exact ⟨W, hWU, hxW, ⟨H.symm.trans (Homotopy.ofEq (by rw [Functor.map_zero, comp_zero]))⟩⟩

/-- Let `P` be a strictly perfect complex of `O_U`-modules with `Hⁱ(P) = 0` for `i > r`. Then every
point of `U` has an open neighbourhood `W ≤ U` in `X` such that the cycles of `P|_W` in degree `r`
are a direct summand of a finite free module. -/
theorem exists_isDirectSummandOfFiniteFree_cycles (hP : IsStrictlyPerfect P) (r : ℤ)
    (hr : ∀ i : ℤ, r < i → IsZero (P.homology i)) (x : X.carrier) (hxU : x ∈ U) :
    ∃ (W : Opens X.carrier) (hWU : W ≤ U), x ∈ W ∧
      IsDirectSummandOfFiniteFree
        ((((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).cycles
          r) := by
  let e := ComplexShape.embeddingUpIntGE (r + 1)
  obtain ⟨W, hWU, hxW, ⟨H⟩⟩ := exists_local_homotopy_zero_of_le (P.ιStupidTrunc e) (r + 1)
    (isStrictlyPerfect_stupidTrunc hP e) (P.isZero_X_stupidTrunc_embeddingUpIntGE (r + 1))
    (fun i hi ↦ hr i (by lia)) x hxU
  have h (i : ℤ) (hi : r + 1 ≤ i) : IsIso
      ((((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (P.ιStupidTrunc e)).f i) :=
    have := P.isIso_ιStupidTrunc_embeddingUpIntGE_f (r + 1) i hi
    inferInstanceAs (IsIso ((restrictModulesOfLE X hWU).map ((P.ιStupidTrunc e).f i)))
  obtain ⟨ρ⟩ := CochainComplex.nonempty_retract_cycles_of_homotopy_zero _ r (h _ le_rfl)
    (h _ (by lia)) H
  exact ⟨W, hWU, hxW, isDirectSummandOfFiniteFree_of_retract ρ
    ((isStrictlyPerfect_restrictModulesOfLE hWU hP).directSummand r)⟩

/-- Let `K` be an `m`-pseudo-coherent object of the derived category of `O_X`-modules with
`Hⁱ(K) = 0` for `i > r`, where `m ≤ r`. Then `K` is represented by a complex `C` such that every
point has an open neighbourhood `U` with a morphism to `C|_U` from a strictly perfect complex which
is zero in degrees above `r`; the morphism is an isomorphism on cohomology in degrees above `m` and
an epimorphism in degree `m`. -/
theorem exists_strictlyPerfect_approximation_boundedAbove
    [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (K : DerivedCategory (OXMod.{u, u} X)) (m r : ℤ) (hmr : m ≤ r) (hK : IsPseudoCoherentFrom K m)
    (hr : ∀ i : ℤ, r < i → IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj K)) :
    ∃ C : CochainComplex (OXMod.{u, u} X) ℤ, Nonempty (DerivedCategory.Q.obj C ≅ K) ∧
      ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
        ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
          IsStrictlyPerfect P ∧ (∀ i : ℤ, r < i → IsZero (P.X i)) ∧
          ∃ α : P ⟶ restrictComplex C U,
            (∀ i : ℤ, m < i → IsIso (HomologicalComplex.homologyMap α i)) ∧
            Epi (HomologicalComplex.homologyMap α m) := by
  obtain ⟨C, hC, ⟨e⟩⟩ := hK
  have hCr (U : Opens X.carrier) (i : ℤ) (hi : r < i) :
      IsZero ((restrictComplex C U).homology i) :=
    isZero_homology_restrictComplex C U i ((hr i hi).of_iso
      (((DerivedCategory.homologyFunctorFactors _ i).app C).symm ≪≫
        (DerivedCategory.homologyFunctor _ i).mapIso e))
  refine ⟨C, ⟨e⟩, fun x ↦ ?_⟩
  obtain ⟨U, hxU, P, hP, α, hα, hα₀⟩ := hC x
  obtain ⟨W, hWU, hxW, hW⟩ := exists_isDirectSummandOfFiniteFree_cycles hP r (fun i hi ↦
    have := hα i (hmr.trans_lt hi)
    (hCr U i hi).of_iso (asIso (HomologicalComplex.homologyMap α i))) x hxU
  obtain ⟨h, h₀⟩ := isIso_and_epi_homologyMap_map_comp (restrictModulesOfLE X hWU) α
    (restrictComplexOfLEIso X hWU C) m hα hα₀
  exact ⟨W, hxW, exists_isStrictlyPerfect_boundedAbove_of_approximation
    (isStrictlyPerfect_restrictModulesOfLE hWU hP) m r hmr (hCr W) _ h h₀ hW⟩

end AlgebraicGeometry.RingedSpace

end
