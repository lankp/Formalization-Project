/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/LimitGeneralizations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names; docstrings; proofs.
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter

/-!
# The generalizations of a constructible subset, as a limit

Let $E$ be a constructible subset of a spectral space $X$, and let $W$ be the set of points that
specialize to a point of $E$. Then $W \setminus E$ is a spectral space. If $W$ is the
intersection of a directed family of open subsets $U_i$, then $W \setminus E$ is the limit of the
spaces $U_i \setminus E$.

## Main definitions

* `SpectralSubset.sdiffDiagram`: the diagram of the spaces $U_i \setminus E$.
* `SpectralSubset.generalizationsCone`: the cone $W \setminus E \to U_i \setminus E$.

## Main results

* `SpectralSubset.spectralSpace_generalizationsOf_sdiff`: $W \setminus E$ is a spectral space.
* `SpectralSubset.isLimit_generalizationsCone`: $W \setminus E = \lim_i (U_i \setminus E)$.
* `Topology.IsConstructible.isClosed_constructibleTopology`: a constructible subset of a spectral
  space is closed in the constructible topology.

## References

* [Stacks Project, Tag 0AP0](https://stacks.math.columbia.edu/tag/0AP0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A constructible subset of a spectral space is closed in the constructible topology. -/
theorem Topology.IsConstructible.isClosed_constructibleTopology [SpectralSpace X] {S : Set X}
    (hS : IsConstructible S) : IsClosed[constructibleTopology X] S := by
  rw [constructibleTopology_eq_generateFrom_isConstructible]
  exact @IsClosed.mk X (.generateFrom _) S (.basic _ hS.compl)

namespace SpectralSubset

/-- The set `generalizationsOf E` is stable under generalization. -/
theorem stableUnderGeneralization_generalizationsOf (E : Set X) :
    StableUnderGeneralization (generalizationsOf E) :=
  fun _ _ hxy ⟨e, he, hye⟩ ↦ ⟨e, he, hxy.trans hye⟩

/-- The set `generalizationsOf E` contains `E`. -/
theorem subset_generalizationsOf (E : Set X) : E ⊆ generalizationsOf E :=
  fun e he ↦ ⟨e, he, specializes_rfl⟩

/-- The set of generalizations of the points of a quasi-compact subset is quasi-compact. -/
theorem _root_.IsCompact.generalizationsOf {E : Set X} (hE : IsCompact E) :
    IsCompact (generalizationsOf E) := by
  refine isCompact_of_finite_subcover fun O hO hcover ↦ ?_
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover O hO ((subset_generalizationsOf E).trans hcover)
  exact ⟨t, fun w ⟨e, he, hwe⟩ ↦
    (isOpen_biUnion fun i _ ↦ hO i).stableUnderGeneralization hwe (ht he)⟩

/-- For a constructible subset $E$ of a spectral space, the set of the points outside $E$ that
specialize to a point of $E$ is a spectral space
([Stacks Project, Tag 0AP0](https://stacks.math.columbia.edu/tag/0AP0)). -/
@[stacks 0AP0 "W \\ E is a spectral space"]
theorem spectralSpace_generalizationsOf_sdiff [SpectralSpace X] {E : Set X}
    (hE : IsConstructible E) : SpectralSpace ↥(generalizationsOf E \ E) := by
  have hW : IsStableCompact (generalizationsOf E) :=
    ⟨hE.isClosed_constructibleTopology.isCompact_of_constructibleTopology.generalizationsOf,
      stableUnderGeneralization_generalizationsOf E⟩
  exact spectralSpace_of_isClosed_constructibleTopology _
    (@IsClosed.inter X _ Eᶜ (constructibleTopology X) hW.isClosed_constructibleTopology
      hE.compl.isClosed_constructibleTopology)

variable {I : Type*} [Preorder I] (U : I → Set X) (E : Set X)

/-- The diagram of the subspaces `U i \ E` of `X` with the inclusions, for a monotone family
`U`. -/
noncomputable def sdiffDiagram (hU : Monotone U) : I ⥤ TopCat where
  obj i := TopCat.of ↥(U i \ E)
  map f := TopCat.ofHom ⟨Set.inclusion (Set.sdiff_subset_sdiff_left (hU f.le)),
    continuous_inclusion _⟩

/-- The cone of the inclusions of `generalizationsOf E \ E` in the spaces `U i \ E`. -/
noncomputable def generalizationsCone (hU : Monotone U) (hW : ∀ i, generalizationsOf E ⊆ U i) :
    Cone (sdiffDiagram U E hU) where
  pt := TopCat.of ↥(generalizationsOf E \ E)
  π := { app i := TopCat.ofHom ⟨Set.inclusion (Set.sdiff_subset_sdiff_left (hW i)),
    continuous_inclusion _⟩ }

variable {U E}

/-- The projections of a cone over `sdiffDiagram` to two indices take the same values in `X`. -/
private theorem coe_π_app_eq [IsCodirectedOrder I] {hU : Monotone U}
    (s : Cone (sdiffDiagram U E hU)) (i j : I) (p : s.pt) :
    ((s.π.app i).hom p).1 = ((s.π.app j).hom p).1 := by
  have key {i j : I} (f : i ⟶ j) : ((s.π.app i).hom p).1 = ((s.π.app j).hom p).1 :=
    congrArg (fun g : s.pt ⟶ (sdiffDiagram U E hU).obj j ↦ (g.hom p).1) (s.w f)
  obtain ⟨k, hki, hkj⟩ := exists_le_le i j
  exact (key (homOfLE hki)).symm.trans (key (homOfLE hkj))

/-- If `generalizationsOf E` is the intersection of a directed family `U`, then
`generalizationsOf E \ E` is the limit of the spaces `U i \ E`
([Stacks Project, Tag 0AP0](https://stacks.math.columbia.edu/tag/0AP0)).  The source has $X$
spectral, $E$ constructible and the `U i` quasi-compact and open; this is not needed. -/
@[stacks 0AP0 "W \\ E is the limit of the U_i \\ E"]
theorem isLimit_generalizationsCone [Nonempty I] [IsCodirectedOrder I] (hU : Monotone U)
    (hW : generalizationsOf E = ⋂ i, U i) :
    Nonempty (IsLimit (generalizationsCone U E hU fun i ↦ hW ▸ Set.iInter_subset U i)) := by
  let i₀ : I := Classical.arbitrary I
  have mem (s : Cone (sdiffDiagram U E hU)) (p : s.pt) :
      ((s.π.app i₀).hom p).1 ∈ generalizationsOf E \ E :=
    ⟨hW ▸ Set.mem_iInter.2 fun i ↦ coe_π_app_eq s i₀ i p ▸ ((s.π.app i).hom p).2.1,
      ((s.π.app i₀).hom p).2.2⟩
  refine ⟨.mk (fun s ↦ TopCat.ofHom ⟨fun p ↦ ⟨((s.π.app i₀).hom p).1, mem s p⟩,
    (continuous_subtype_val.comp (s.π.app i₀).hom.continuous).subtype_mk _⟩)
    (fun s j ↦ ?_) fun s m hm ↦ ?_⟩
  · ext p
    exact Subtype.ext (coe_π_app_eq s i₀ j p)
  · ext p
    exact Subtype.ext (congrArg (fun g : s.pt ⟶ (sdiffDiagram U E hU).obj i₀ ↦ (g.hom p).1)
      (hm i₀))

end SpectralSubset
