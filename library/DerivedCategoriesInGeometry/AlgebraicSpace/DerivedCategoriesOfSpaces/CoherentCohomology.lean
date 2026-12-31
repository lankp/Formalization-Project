/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/CoherentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomology of a pseudo-coherent complex on a Noetherian algebraic space

Let `S` be a scheme, `F` a locally Noetherian algebraic space over `S` and `E` an object of
`D_QCoh(𝒪_F)`. If `E` is `m`-pseudo-coherent, then `Hⁱ(E)` is coherent for `i ≥ m`. This is a part
of Stacks 08IK.

## Main results

* `AlgebraicGeometry.Space.isCoherentOnSite_homology_of_isPseudoCoherentFrom`: an
  `m`-pseudo-coherent object of `D(𝒪_F)` over a locally Noetherian algebraic space has coherent
  `Hⁱ` in every degree `i ≥ m` in which `Hⁱ` is quasi-coherent.
* `AlgebraicGeometry.Space.isCoherentOnSite_homology_of_isPseudoCoherentFrom_of_isNoetherian`: the
  same over a Noetherian algebraic space.
* `AlgebraicGeometry.Space.isCoherentOnSite_homology_of_isPseudoCoherent_of_isNoetherian`: a
  pseudo-coherent object of `D(𝒪_F)` over a Noetherian algebraic space has coherent cohomology in
  every degree.
* `DCAG.SheafOfModules.isCoherentOnSite_free_of_unit`,
  `DCAG.SheafOfModules.isCoherentOnSite_of_isDirectSummandOfFiniteFree`,
  `DCAG.SheafOfModules.isCoherentOnSite_homology_of_terms` and
  `DCAG.SheafOfModules.isCoherentOnSite_homology_of_isStrictlyPerfect`: on an arbitrary ringed site
  whose structure sheaf is coherent, a finite free module is coherent, a direct summand of a finite
  free module is coherent, and the cohomology of a complex with coherent terms, in particular of a
  strictly perfect complex, is coherent.

## Implementation notes

The module universe is the universe `u` of the structure rings.

## References

* [Stacks Project, Tag 08IK](https://stacks.math.columbia.edu/tag/08IK)
* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
* [Stacks Project, Tag 08JL](https://stacks.math.columbia.edu/tag/08JL)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03EA](https://stacks.math.columbia.edu/tag/03EA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The `R`-modules whose sections live in the universe of the sections of `R` form an abelian
category.

This is Mathlib's `SheafOfModules.instAbelian`. The raised priority puts it before
`SheafOfModules.instAbelian`, whose universe constraint has no solution here.
-/
noncomputable local instance (priority := high) modules_abelian :
    Abelian (SheafOfModules.{w} R) :=
  SheafOfModules.instAbelian R

/-- **A finite free module on a ringed site with coherent structure sheaf is coherent.** -/
theorem isCoherentOnSite_free_of_unit
    (hR : SheafOfModules.IsCoherentOnSite (SheafOfModules.unit R)) (n : ℕ) :
    SheafOfModules.IsCoherentOnSite (SheafOfModules.free (R := R) (ULift.{w} (Fin n))) :=
  isCoherentOnSite_sigma (fun _ : ULift.{w} (Fin n) ↦ SheafOfModules.unit R) fun _ ↦ hR

/-- **A direct summand of a finite free module on a ringed site with coherent structure sheaf is
coherent.** -/
theorem isCoherentOnSite_of_isDirectSummandOfFiniteFree
    (hR : SheafOfModules.IsCoherentOnSite (SheafOfModules.unit R))
    {M : SheafOfModules.{w} R} (hM : IsDirectSummandOfFiniteFree R M) :
    SheafOfModules.IsCoherentOnSite M := by
  obtain ⟨n, i, r, hir⟩ := (isDirectSummandOfFiniteFree_iff_free R M).1 hM
  have hfree := isCoherentOnSite_free_of_unit hR n
  have : IsSplitMono i := ⟨⟨r, hir⟩⟩
  have : IsSplitEpi r := ⟨⟨i, hir⟩⟩
  exact isCoherentOnSite_of_mono i hfree
    (isFiniteType_of_locallySurjective r.val (exists_cover_preimage_of_epi r) hfree.isFiniteType)

/-- **The cohomology of a cochain complex of coherent modules on a ringed site is coherent.** -/
theorem isCoherentOnSite_homology_of_terms (P : CochainComplex (SheafOfModules.{w} R) ℤ)
    (hP : ∀ j : ℤ, SheafOfModules.IsCoherentOnSite (P.X j)) (i : ℤ) :
    SheafOfModules.IsCoherentOnSite (P.homology i) := by
  have hcyc : SheafOfModules.IsCoherentOnSite (P.cycles i) :=
    isCoherentOnSite_of_iso
      (IsLimit.conePointUniqueUpToIso (kernelIsKernel (P.d i (i + 1)))
        (P.cyclesIsKernel i (i + 1) (by simp)))
      (isCoherentOnSite_kernel (hP i) (hP (i + 1)) (P.d i (i + 1)))
  exact isCoherentOnSite_of_iso
    (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (P.toCycles (i - 1) i))
      (P.homologyIsCokernel (i - 1) i (by simp)))
    (isCoherentOnSite_cokernel (P.toCycles (i - 1) i) (hP (i - 1)) hcyc)

/-- **The cohomology of a strictly perfect complex on a ringed site with coherent structure sheaf is
coherent.** -/
theorem isCoherentOnSite_homology_of_isStrictlyPerfect
    (hR : SheafOfModules.IsCoherentOnSite (SheafOfModules.unit R))
    (P : CochainComplex (SheafOfModules.{w} R) ℤ) (hP : IsStrictlyPerfect R P) (i : ℤ) :
    SheafOfModules.IsCoherentOnSite (P.homology i) :=
  isCoherentOnSite_homology_of_terms P
    (fun j ↦ isCoherentOnSite_of_isDirectSummandOfFiniteFree hR (hP.termDirectSummand j)) i

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The `𝒪_F`-modules on a slice of the small étale site, with sections in the universe of the
schemes, form an abelian category.

The raised priority puts it before the instance whose module universe is the join of the universes
of the site, the rings and a free one. -/
noncomputable local instance (priority := high) modules_over_abelian
    (V : (smallEtaleRingedSite B S hS F hF).C) :
    Abelian (SheafOfModules.{u}
      (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) :=
  SheafOfModules.instAbelian _

/-- **The structure sheaf of a locally Noetherian algebraic space is coherent on every slice of its
small étale site** (compare Stacks 07UB). -/
theorem isCoherentOnSite_unit_over
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (V : (smallEtaleRingedSite B S hS F hF).C) :
    SheafOfModules.IsCoherentOnSite
      (SheafOfModules.unit
        (((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over V)) :=
  DCAG.SheafOfModules.isCoherentOnSite_over
    (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))
    (isCoherent_structureSheaf B S hS F hF).toIsCoherentOnSite V

/-- On a locally Noetherian algebraic space, if a strictly perfect complex `P` on the slice at `V`
maps to the restriction of a complex `K` by an epimorphism on `Hⁱ`, then `Hⁱ(K)|_V` is of finite
type. -/
theorem isFiniteType_over_homology_of_epi_homologyMap
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (K : CochainComplex (Modules.{u, u} B S hS F hF) ℤ) (i : ℤ)
    (V : (smallEtaleRingedSite B S hS F hF).C)
    (P : CochainComplex (SheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).over V)) ℤ)
    (hP : IsStrictlyPerfect _ P)
    (α : P ⟶ (smallEtaleRingedSite B S hS F hF).restrictComplex K V)
    [Epi (HomologicalComplex.homologyMap α i)] :
    PresheafOfModules.IsFiniteType ((smallEtaleRingedSite B S hS F hF).J.over V)
      ((K.homology i).over V).val := by
  let Y := smallEtaleRingedSite B S hS F hF
  have hhom : (SheafOfModules.overFunctor
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) V).PreservesHomology := by
    have : PreservesFiniteLimits (SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) V) :=
      SheafOfModules.preservesFiniteLimits_overFunctor _ _
    have : (SheafOfModules.overFunctor.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) V).PreservesEpimorphisms :=
      DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesEpimorphisms V
    exact Functor.preservesHomology_of_preservesEpis_and_kernels _
  refine DCAG.SheafOfModules.presheaf_isFiniteType_of_iso
    ((SheafOfModules.forget _).mapIso ((K.sc i).mapHomologyIso
      (SheafOfModules.overFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) V))) ?_
  exact DCAG.SheafOfModules.isFiniteType_of_locallySurjective
    (HomologicalComplex.homologyMap α i).val
    (DCAG.SheafOfModules.exists_cover_preimage_of_epi (HomologicalComplex.homologyMap α i))
    (DCAG.SheafOfModules.isCoherentOnSite_homology_of_isStrictlyPerfect
      (isCoherentOnSite_unit_over B S hS F hF V) P hP i).isFiniteType

/-- **The cohomology of an `m`-pseudo-coherent object of `D(𝒪_F)` on a locally Noetherian algebraic
space is of finite type in degrees `≥ m`.** -/
theorem isFiniteType_homology_of_isPseudoCoherentFrom
    [Fact (HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))]
    (E : DerivedCategory (Modules.{u, u} B S hS F hF)) (m i : ℤ)
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E m) (hi : m ≤ i) :
    PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS F hF).J
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E).val := by
  classical
  set Y := smallEtaleRingedSite B S hS F hF with hY
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  choose T hT happrox using hK
  -- The arrows of all the coverings, as a family of objects of the site.
  set A := Σ U : Y.C, Σ V : Y.C, {f : V ⟶ U // T U f} with hA
  set Z : A → Y.C := fun a ↦ a.2.1 with hZ
  have hcover : Y.J.CoversTop Z := by
    intro W
    refine Y.J.superset_covering ?_ (hT W)
    rintro P g ⟨V, h, f, hf, rfl⟩
    exact ⟨⟨W, V, f, hf⟩, ⟨h⟩⟩
  have hft : PresheafOfModules.IsFiniteType Y.J (K.homology i).val := by
    refine DCAG.SheafOfModules.isFiniteType_of_over (K.homology i) Z hcover fun a ↦ ?_
    obtain ⟨P, hP, α, hiso, hepi⟩ := happrox a.1 a.2.2.1 a.2.2.2
    have hepi' : Epi (HomologicalComplex.homologyMap α i) := by
      rcases eq_or_lt_of_le hi with h | h
      · exact h ▸ hepi
      · have := hiso i h
        infer_instance
    exact isFiniteType_over_homology_of_epi_homologyMap B S hS F hF K i (Z a) P hP α
  exact DCAG.SheafOfModules.presheaf_isFiniteType_of_iso
    ((SheafOfModules.forget ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).mapIso
      ((DerivedCategory.homologyFunctorFactors _ i).symm.app K ≪≫
        (DerivedCategory.homologyFunctor _ i).mapIso e)) hft

/-- **The cohomology of an `m`-pseudo-coherent object on a locally Noetherian algebraic space is
coherent.** Let `F` be a locally Noetherian algebraic space over `S`, let `E` be an object of
`D(𝒪_F)` which is `m`-pseudo-coherent and let `i ≥ m` be a degree in which `Hⁱ(E)` is
quasi-coherent. Then `Hⁱ(E)` is a coherent `𝒪_F`-module.

This is one half of [Stacks, Tag 08IK], where `F` is Noetherian and all cohomology sheaves of `E`
are quasi-coherent. -/
theorem isCoherentOnSite_homology_of_isPseudoCoherentFrom
    (hN : HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (E : DerivedCategory (Modules.{u, u} B S hS F hF)) (m i : ℤ)
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E m) (hi : m ≤ i)
    (hqc : ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS F hF) i).obj E).IsQuasicoherentOnSite) :
    SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E) := by
  have := Fact.mk hN
  exact isCoherentOnSite_of_isCartesian_of_isLocallyNoetherian B S hS F hF _
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF _ hqc)
    (isFiniteType_homology_of_isPseudoCoherentFrom B S hS F hF E m i hE hi)

/-- **Coherence of the cohomology on a Noetherian algebraic space.** Let `S` be a scheme, let `F` be
a Noetherian algebraic space over `S` and let `E` be an object of `D(𝒪_F)`. If `E` is
`m`-pseudo-coherent and `i ≥ m` is a degree in which `Hⁱ(E)` is quasi-coherent, then `Hⁱ(E)` is
coherent ([Stacks, Tag 08IK]). -/
@[stacks 08IK "(2) gives the coherence clause of (1)"]
theorem isCoherentOnSite_homology_of_isPseudoCoherentFrom_of_isNoetherian
    (hFN : IsNoetherian B S hS F)
    (E : DerivedCategory (Modules.{u, u} B S hS F hF)) (m i : ℤ)
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E m) (hi : m ≤ i)
    (hqc : ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS F hF) i).obj E).IsQuasicoherentOnSite) :
    SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E) :=
  isCoherentOnSite_homology_of_isPseudoCoherentFrom B S hS F hF hFN.2.2 E m i hE hi hqc

/-- **The cohomology of a pseudo-coherent object on a Noetherian algebraic space is coherent.** Let
`S` be a scheme, let `F` be a Noetherian algebraic space over `S` and let `E` be a pseudo-coherent
object of `D(𝒪_F)`. Then `Hⁱ(E)` is a coherent `𝒪_F`-module in every degree. -/
@[stacks 08IK "pseudo-coherent gives coherent cohomology"]
theorem isCoherentOnSite_homology_of_isPseudoCoherent_of_isNoetherian (hFN : IsNoetherian B S hS F)
    (E : DerivedCategory (Modules.{u, u} B S hS F hF))
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherent E) (i : ℤ) :
    SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  exact isCoherentOnSite_homology_of_isPseudoCoherentFrom_of_isNoetherian B S hS F hF hFN E
    i i ⟨K, hK i, ⟨e⟩⟩ le_rfl
    (derivedCategoryB_of_isPseudoCoherent B S hS F hF E ⟨K, hK, ⟨e⟩⟩ i)

end AlgebraicGeometry.Space

end
