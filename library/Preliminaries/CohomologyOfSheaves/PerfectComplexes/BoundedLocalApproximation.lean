/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/BoundedLocalApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.OpcyclesFiniteFreeSummand
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.OpcyclesFinitePresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RestrictionOfOpcycles
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Restriction
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGEIsoOfCohomologyIsomorphisms
public import Preliminaries.DerivedCategories.Embedding.StupidTruncHomology
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat

/-!
# Perfectness from Tor amplitude and pseudo-coherence

Let `E` be an object of `D(O_X)` with Tor amplitude in `[a, b]` that is `(a - 1)`-pseudo-coherent.
Then `E` is perfect. Locally `E` has a strictly perfect approximation in degrees `[a - 1, b]`. Its
opcycles in degree `a` are flat by the Tor amplitude and of finite presentation, so they are locally
a direct summand of a finite free module, and the canonical truncation of the approximation in
degrees `≥ a` is strictly perfect and represents `E`.

## Main results

* `DCAG.Cohomology.PerfectFromTorAmplitude.isFlat_opcycles_of_isZero_X`: the flatness of the
  opcycles.
* `DCAG.Cohomology.PerfectFromTorAmplitude.exists_isDirectSummandOfFiniteFree_opcycles`: the
  opcycles are locally a direct summand of a finite free module.
* `DCAG.Cohomology.PerfectFromTorAmplitude.isPerfect_of_hasTorAmplitude_of_isPseudoCoherentFrom`:
  the object `E` is perfect.

## References

* [Stacks Project, Tag 08CP](https://stacks.math.columbia.edu/tag/08CP)
* [Stacks Project, Tag 08BL](https://stacks.math.columbia.edu/tag/08BL)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect AlgebraicGeometry.RingedSpace.KFlatDerivedPullback

namespace DCAG.Cohomology.PerfectFromTorAmplitude

universe u d

variable {X : RingedSpace.{u, u}}

section FlatOpcyclesRestated

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

-- `Modules X` and `OXMod X` agree only by unfolding.
attribute [local instance] _root_.DCAG.Cohomology.TorAmplitude.hasDerivedCategoryModules

/-- Let `P` be a complex of flat modules in degrees `≤ b` whose truncation in degrees `≥ a`
has Tor amplitude in `[a, b]`. Then the opcycles of `P` in degree `a` are flat. -/
theorem isFlat_opcycles_of_isZero_X (P : CochainComplex (Modules X) ℤ) (a b : ℤ)
    (hLE : ∀ i : ℤ, b < i → IsZero (P.X i))
    (hflat : ∀ i : ℤ,
      AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) (P.X i))
    (hamp : DCAG.Cohomology.TorAmplitude.HasTorAmplitude X
      (DerivedCategory.Q.obj (P.truncGE a)) a b) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf)
      (HomologicalComplex.opcycles P a) := by
  have hle : CochainComplex.IsStrictlyLE P b := (CochainComplex.isStrictlyLE_iff P b).2 hLE
  exact DCAG.Cohomology.TorAmplitude.isFlat_opcycles_of_hasTorAmplitude_truncGE P a b hflat hamp

end FlatOpcyclesRestated

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]
variable [∀ U : Opens X.carrier,
  HasDerivedCategory.{d} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]


attribute [local instance]
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits

omit [HasDerivedCategory (OXMod X)] in
open DCAG.Cohomology.OpcyclesFiniteFreeSummand
  AlgebraicGeometry.RingedSpace.PseudoCoherence in
/-- Let `Q` be a strictly perfect complex on `X|_U` in degrees `≤ b` whose truncation in degrees
`≥ a` has Tor amplitude in `[a, b]`. Then the opcycles of `Q` in degree `a` are locally a
direct summand of a finite free module. -/
theorem exists_isDirectSummandOfFiniteFree_opcycles (U : Opens X.carrier)
    (Q : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ)
    (hQ : IsStrictlyPerfect Q) (a b : ℤ)
    (hLE : ∀ i : ℤ, b < i → IsZero (Q.X i))
    (hamp : DCAG.Cohomology.TorAmplitude.HasTorAmplitude (X.restrict U.isOpenEmbedding)
      (DerivedCategory.Q.obj (Q.truncGE a)) a b)
    (y : (X.restrict U.isOpenEmbedding).carrier) :
    ∃ V : Opens (X.restrict U.isOpenEmbedding).carrier, y ∈ V ∧
      IsDirectSummandOfFiniteFree
        (HomologicalComplex.opcycles (RingedSpace.restrictComplex Q V) a) := by
  have hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
      (O := (X.restrict U.isOpenEmbedding).sheaf) (Q.X i) := fun i ↦
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isFlat_of_isDirectSummandOfFiniteFree
      _ (hQ.directSummand i)
  have hop := isFlat_opcycles_of_isZero_X Q a b hLE hflat hamp
  have hfp : (HomologicalComplex.opcycles Q a).IsFinitePresentation :=
    DCAG.Cohomology.OpcyclesFinitePresentation.isFinitePresentation_opcycles hQ a
  obtain ⟨V, hyV, hsum⟩ :=
    exists_isDirectSummandOfFiniteFree_restrict_of_isFlat
      (HomologicalComplex.opcycles Q a) hop y
  exact ⟨V, hyV,
    RingedSpace.PseudoCoherence.isDirectSummandOfFiniteFree_opcycles_restrictComplex Q V a hsum⟩

open AlgebraicGeometry.RingedSpace.PseudoCoherence in
/-- Let `C` represent `E`, with no cohomology below `a`, and let `β : T ⟶ C|_U` be an isomorphism on
cohomology in degrees above `a - 1`. If `E` has Tor amplitude in `[a, b]`, then so does the
truncation of `T` in degrees `≥ a`. -/
private theorem hasTorAmplitude_truncGE_of_approximation
    {E : DerivedCategory (OXMod.{u, u} X)} {a b : ℤ}
    (hamp : DCAG.Cohomology.TorAmplitude.HasTorAmplitude X E a b)
    {C : CochainComplex (OXMod.{u, u} X) ℤ} (eC : DerivedCategory.Q.obj C ≅ E)
    (hC : ∀ i : ℤ, i < a → IsZero (C.homology i)) (U : Opens X.carrier)
    {T : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (β : T ⟶ RingedSpace.restrictComplex C U)
    (hβ : ∀ j : ℤ, a - 1 < j → IsIso (HomologicalComplex.homologyMap β j)) :
    DCAG.Cohomology.TorAmplitude.HasTorAmplitude (X.restrict U.isOpenEmbedding)
      (DerivedCategory.Q.obj (T.truncGE a)) a b := by
  have hCU : (DerivedCategory.Q.obj
      (RingedSpace.restrictComplex C U)).IsGE a := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact IsZero.of_iso
      ((RingedSpace.restrictModules X U).map_isZero (hC i hi))
      (((DerivedCategory.homologyFunctorFactors (OXMod.{u, u}
          (X.restrict U.isOpenEmbedding)) i).app
        (RingedSpace.restrictComplex C U)).trans
        ((C.sc i).mapHomologyIso (RingedSpace.restrictModules X U)))
  obtain ⟨etr⟩ := CochainComplex.exists_iso_Q_truncGE_of_isIso_homologyMap a β
    (fun i hi ↦ hβ i (by lia))
  have eCU : DerivedCategory.Q.obj (RingedSpace.restrictComplex C U) ≅
      (RingedSpace.restrictModules.{u, u} X U).mapDerivedCategory.obj E :=
    ((RingedSpace.restrictModules.{u, u} X U).mapDerivedCategoryFactors.app C).symm ≪≫
      (RingedSpace.restrictModules.{u, u} X U).mapDerivedCategory.mapIso eC
  exact DCAG.Cohomology.TorAmplitude.HasTorAmplitude.of_iso
    (DCAG.Cohomology.TorAmplitude.hasTorAmplitude_restrictModules U E a b hamp) (etr ≪≫ eCU)

open AlgebraicGeometry.RingedSpace.PseudoCoherence in
/-- Let `a ≤ b`. An object of `D(O_X)` with Tor amplitude in `[a, b]` that is
`(a - 1)`-pseudo-coherent is perfect. See also [SGA 6, Expose I, 5.8]. -/
@[stacks 08CP]
theorem isPerfect_of_hasTorAmplitude_of_isPseudoCoherentFrom
    (E : DerivedCategory (OXMod.{u, u} X)) (a b : ℤ) (hab : a ≤ b)
    (hamp : DCAG.Cohomology.TorAmplitude.HasTorAmplitude X E a b)
    (hpc : AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom E (a - 1)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect E := by
  have hout : ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj E) := fun i hi ↦
    DCAG.Cohomology.TorAmplitude.isZero_homology_of_hasTorAmplitude
      E a b hamp i (by simp only [Set.mem_Icc]; lia)
  obtain ⟨C, ⟨eC⟩, hloc⟩ :=
    AlgebraicGeometry.RingedSpace.exists_strictlyPerfect_approximation_boundedAbove E (a - 1) b
      (by lia) hpc fun i hi ↦ hout i (.inr hi)
  have hC : ∀ i : ℤ, i < a → IsZero (C.homology i) := fun i hi ↦
    (hout i (.inl hi)).of_iso
      (((DerivedCategory.homologyFunctorFactors (OXMod.{u, u} X) i).app C).symm.trans
        ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).mapIso eC))
  refine DCAG.Cohomology.PerfectCanonicalTruncation.isPerfect_of_local_approximation_of_opcycles
    E a (fun i hi ↦ hout i (.inl hi)) C eC fun x ↦ ?_
  obtain ⟨U, hxU, P, hP, hPzero, α, hα, -⟩ := hloc x
  exact ⟨U, hxU, P, hP, ⟨α, hα⟩, exists_isDirectSummandOfFiniteFree_opcycles U P hP a b hPzero
    (hasTorAmplitude_truncGE_of_approximation hamp eC hC U α hα)⟩

end DCAG.Cohomology.PerfectFromTorAmplitude

end
