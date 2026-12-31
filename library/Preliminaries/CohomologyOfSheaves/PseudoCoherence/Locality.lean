/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Local.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens

/-!
# Pseudo-coherence is local

Let `X` be a ringed space. A complex of `O_X`-modules, or an object of the derived category, is
`m`-pseudo-coherent if and only if its restrictions to the members of an open covering are.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_restrictComplex` and
  `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedRestrictModules`: restriction to an
  open subspace preserves `m`-pseudo-coherence.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_local` and
  `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_restrict`: `m`-pseudo-coherence
  follows from that of the restrictions to neighbourhoods of the points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u, u}}

/-- Let `K` be a complex of `O_X`-modules whose restriction to an open `U` is `m`-pseudo-coherent.
Then every point of `U` has an open neighbourhood `W` in `X` such that `K|_W` receives a morphism
from a strictly perfect complex which is an isomorphism on cohomology in degrees above `m` and an
epimorphism in degree `m`. -/
theorem exists_local_strictlyPerfect_approximation_of_restrict
    (K : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ) (U : Opens X.carrier)
    (hU : IsPseudoCoherentComplexFrom (restrictComplex K U) m) (x : X.carrier) (hxU : x ∈ U) :
    ∃ W : Opens X.carrier, x ∈ W ∧
      ∃ P' : CochainComplex (OXMod.{u, u} (X.restrict W.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P' ∧
        ∃ β : P' ⟶ restrictComplex K W,
          (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap β j)) ∧
          Epi (HomologicalComplex.homologyMap β m) := by
  obtain ⟨V, hxV, P, hP, α, hα, hα₀⟩ := hU ⟨x, hxU⟩
  let D := CorrespondingOpens.ofSub U V
  exact ⟨D.base, ⟨⟨x, hxU⟩, hxV, rfl⟩, _, D.isStrictlyPerfect_compare hP, _,
    isIso_and_epi_homologyMap_map_comp D.compare α (D.restrictComplexCompareIso K) m hα hα₀⟩

/-- A complex of `O_X`-modules is `m`-pseudo-coherent if every point has an open neighbourhood on
which its restriction is. -/
theorem isPseudoCoherentComplexFrom_of_local (K : CochainComplex (OXMod.{u, u} X) ℤ)
    (m : ℤ) (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      IsPseudoCoherentComplexFrom (restrictComplex K U) m) :
    IsPseudoCoherentComplexFrom K m := by
  intro x
  obtain ⟨U, hxU, hU⟩ := h x
  exact exists_local_strictlyPerfect_approximation_of_restrict K m U hU x hxU

/-- The restriction of an `m`-pseudo-coherent complex to an open subspace is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentComplexFrom_restrictComplex
    (K : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ) (hK : IsPseudoCoherentComplexFrom K m)
    (W : Opens X.carrier) : IsPseudoCoherentComplexFrom (restrictComplex K W) m := by
  intro q
  obtain ⟨U, hxU, P, hP, α, hα, hα₀⟩ := hK (show ↥W from q).1
  have hU : U ⊓ W ≤ U := inf_le_left
  let D := CorrespondingOpens.ofBase (X := X) (U := W) (W := U ⊓ W) inf_le_right
  have h := isIso_and_epi_homologyMap_map_comp (restrictModulesOfLE X hU) α
    (restrictComplexOfLEIso X hU K) m hα hα₀
  exact ⟨D.sub, (D.mem_sub_iff (show ↥W from q)).2 ⟨hxU, (show ↥W from q).2⟩, _,
    D.isStrictlyPerfect_compareInverse (isStrictlyPerfect_restrictModulesOfLE hU hP), _,
    isIso_and_epi_homologyMap_map_comp D.compareInverse _ (D.restrictComplexCompareInverseIso K) m
      h.1 h.2⟩

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  [∀ U : Opens X.carrier,
    HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
  (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ)

/-- An object of the derived category of `O_X`-modules is `m`-pseudo-coherent if every point has an
open neighbourhood on which its restriction is. -/
theorem isPseudoCoherentFrom_of_local_restrict
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      IsPseudoCoherentFrom ((derivedRestrictModules X U).obj E) m) :
    IsPseudoCoherentFrom E m := by
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  refine ⟨K, isPseudoCoherentComplexFrom_of_local K m fun x ↦ ?_, ⟨e⟩⟩
  obtain ⟨U, hxU, hU⟩ := h x
  exact ⟨U, hxU, isPseudoCoherentComplexFrom_of_iso _ m hU (restrictComplex K U)
    ((derivedRestrictModulesObjQIso X U K).symm ≪≫ (derivedRestrictModules X U).mapIso e)⟩

/-- The restriction of an `m`-pseudo-coherent object of the derived category to an open subspace is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_derivedRestrictModules (hE : IsPseudoCoherentFrom E m)
    (W : Opens X.carrier) :
    IsPseudoCoherentFrom ((derivedRestrictModules X W).obj E) m := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  exact ⟨restrictComplex K W, isPseudoCoherentComplexFrom_restrictComplex K m hK W,
    ⟨(derivedRestrictModulesObjQIso X W K).symm ≪≫ (derivedRestrictModules X W).mapIso e⟩⟩

end AlgebraicGeometry.RingedSpace

end
