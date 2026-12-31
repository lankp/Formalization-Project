/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedLocalPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalIdempotents
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualLocalCoevaluation
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalCohomology
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalHomotopy
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.TensorProduct
import Preliminaries.DerivedCategories.DerivedCategory.MapsInverseUpToHomotopy

/-!
# The local splitting by a tensor pairing in the derived category

Let $P$, $P'$ be strictly perfect complexes on a ringed space $X$ with
$\mathrm{Tot}(P \otimes P') \cong \mathcal O_X[0]$ in $D(\mathcal O_X)$.  Near every point this
isomorphism and its inverse are given by maps of complexes, so the cohomology of $P$ and $P'$ splits
there.

## Main results

* `DCAG.Cohomology.InvertibleDerived.exists_localSplitting_of_derivedPairing`: this statement.

## References

* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal

universe u d d'

namespace DCAG.Cohomology.InvertibleDerived

variable {Y : RingedSpace.{u, u}}

/-- A map of complexes on $U$ which represents the restriction of an isomorphism of
$D(\mathcal O_Y)$ is an isomorphism in $D(\mathcal O_U)$. -/
private theorem isIso_Q_map_of_restrict_factors [HasDerivedCategory.{d} (OXMod.{u, u, u} Y)]
    (U : Opens Y.carrier) [HasDerivedCategory.{d'} (OXMod.{u, u, u} (Y.restrict U.isOpenEmbedding))]
    {K L : CochainComplex (OXMod.{u, u, u} Y) ℤ}
    (γ : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L)
    (a : RingedSpace.restrictComplex K U ⟶ RingedSpace.restrictComplex L U)
    (ha : (RingedSpace.restrictModules.{u, u, u} Y U).mapDerivedCategory.map γ.hom ≫
        (RingedSpace.restrictModules.{u, u, u} Y U).mapDerivedCategoryFactors.hom.app L =
      (RingedSpace.restrictModules.{u, u, u} Y U).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map a) :
    IsIso (DerivedCategory.Q.map a) :=
  Functor.isIso_Q_map_of_factors _ γ.hom a ha

/-- A local splitting of $P|_U$ and $P'|_U$ near a point of $U$ gives one of $P$ and $P'$. -/
private theorem exists_localSplitting_of_restrict (U : Opens Y.carrier)
    {P P' : CochainComplex (OXMod.{u, u} Y) ℤ} (x : (Y.restrict U.isOpenEmbedding).carrier)
    (h : ∃ V : Opens (Y.restrict U.isOpenEmbedding).carrier, x ∈ V ∧
      Nonempty (LocalSplitting (RingedSpace.restrictComplex P U)
        (RingedSpace.restrictComplex P' U) V)) :
    ∃ V : Opens Y.carrier, x.1 ∈ V ∧ Nonempty (LocalSplitting P P' V) := by
  obtain ⟨V, hxV, ⟨A⟩⟩ := h
  exact ⟨U.isOpenEmbedding.functor.obj V, ⟨x, hxV, rfl⟩,
    ⟨LocalSplitting.transport U (fun k ↦ (restrictModulesHomologyIso P U k).symm)
      (fun k ↦ (restrictModulesHomologyIso P' U k).symm) A⟩⟩

/-- Suppose that maps of complexes between the restrictions of $\mathcal O_Y[0]$ and
$\mathrm{Tot}(P \otimes P')$ to an open $V$ of the ringed space $U$ are inverse to each other in the
derived category. Then $P$ and $P'$ have a local splitting near every point of $V$. -/
private theorem exists_localSplitting_of_restrict_chainPairing (U : Opens Y.carrier)
    (V : Opens (Y.restrict U.isOpenEmbedding).carrier)
    [inst : HasDerivedCategory.{d}
      (OXMod.{u, u} ((Y.restrict U.isOpenEmbedding).restrict V.isOpenEmbedding))]
    {P P' : CochainComplex (OXMod.{u, u} Y) ℤ} (hP : IsStrictlyPerfect P)
    (hP' : IsStrictlyPerfect P')
    (a : RingedSpace.restrictComplex (RingedSpace.restrictComplex
        (LeftDualPerfect.unitComplex Y) U) V ⟶
      RingedSpace.restrictComplex (RingedSpace.restrictComplex
        (((DCAG.SheafOfModules.Tensor.tensorComplex Y.sheaf).obj P).obj P') U) V)
    (b : RingedSpace.restrictComplex (RingedSpace.restrictComplex
        (((DCAG.SheafOfModules.Tensor.tensorComplex Y.sheaf).obj P).obj P') U) V ⟶
      RingedSpace.restrictComplex (RingedSpace.restrictComplex
        (LeftDualPerfect.unitComplex Y) U) V)
    (hab : DerivedCategory.Q.map (a ≫ b) = 𝟙 _) (hba : DerivedCategory.Q.map (b ≫ a) = 𝟙 _)
    (x : ((Y.restrict U.isOpenEmbedding).restrict V.isOpenEmbedding).carrier) :
    ∃ W : Opens Y.carrier, x.1.1 ∈ W ∧ Nonempty (LocalSplitting P P' W) := by
  let F := (RingedSpace.restrictModules (Y.restrict U.isOpenEmbedding) V).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let eT := F.mapIso (DCAG.Cohomology.RestrictionTensor.restrictComplexTensorIso Y U P P') ≪≫
    DCAG.Cohomology.RestrictionTensor.restrictComplexTensorIso (Y.restrict U.isOpenEmbedding) V
      (RingedSpace.restrictComplex P U) (RingedSpace.restrictComplex P' U)
  let eU := F.mapIso (restrictUnitComplexIso U) ≪≫ restrictUnitComplexIso V
  let : HasDerivedCategory.{d} (Mod ((Y.restrict U.isOpenEmbedding).restrict
      V.isOpenEmbedding).sheaf) := inst
  exact exists_localSplitting_of_restrict U x.1 (exists_localSplitting_of_restrict V x
    (exists_localSplitting_of_chainPairing _ _ _
      (RingedSpace.isStrictlyPerfect_restrictComplex
        (RingedSpace.isStrictlyPerfect_restrictComplex hP U) V)
      (RingedSpace.isStrictlyPerfect_restrictComplex
        (RingedSpace.isStrictlyPerfect_restrictComplex hP' U) V)
      (eU.inv ≫ a ≫ eT.hom) (eT.inv ≫ b ≫ eU.hom)
      (DerivedCategory.Q_map_conj_eq_id _ _ eU eT hab)
      (DerivedCategory.Q_map_conj_eq_id _ _ eT eU hba) x))

variable (Y) in
/-- If $P$, $P'$ are strictly perfect complexes with
$\mathrm{Tot}(P \otimes P') \cong \mathcal O_Y[0]$ in $D(\mathcal O_Y)$, then they have a local
splitting near every point. -/
theorem exists_localSplitting_of_derivedPairing
    [inst : HasDerivedCategory.{d} (Mod Y.sheaf)]
    (P P' : CochainComplex (OXMod.{u, u} Y) ℤ) (hP : IsStrictlyPerfect P)
    (hP' : IsStrictlyPerfect P')
    (γ : DerivedCategory.Q.obj
        (((DCAG.SheafOfModules.Tensor.tensorComplex Y.sheaf).obj P).obj P') ≅
      DerivedCategory.Q.obj (LeftDualPerfect.unitComplex Y))
    (x : Y.carrier) : ∃ V : Opens Y.carrier, x ∈ V ∧ Nonempty (LocalSplitting P P' V) := by
  let : HasDerivedCategory.{d} (OXMod.{u, u} Y) := inst
  let : ∀ U : Opens Y.carrier,
      HasDerivedCategory (OXMod.{u, u} (Y.restrict U.isOpenEmbedding)) :=
    fun _ ↦ HasDerivedCategory.standard _
  have hT := StrictlyPerfect.isStrictlyPerfect_tensorComplex Y P P' hP hP'
  obtain ⟨U₁, hx₁, a, ha⟩ := RingedSpace.exists_local_complex_map_of_instances
    (LeftDualPerfect.isStrictlyPerfect_unitComplex Y) γ.inv x
  have hQa : IsIso (DerivedCategory.Q.map a) :=
    isIso_Q_map_of_restrict_factors U₁ γ.symm a ha
  let : ∀ U : Opens (Y.restrict U₁.isOpenEmbedding).carrier, HasDerivedCategory
      (OXMod.{u, u} ((Y.restrict U₁.isOpenEmbedding).restrict U.isOpenEmbedding)) :=
    fun _ ↦ HasDerivedCategory.standard _
  obtain ⟨U₂, hx₂, b, hb⟩ := RingedSpace.exists_local_complex_map_of_instances
    (RingedSpace.isStrictlyPerfect_restrictComplex hT U₁)
    (@inv _ _ _ _ (DerivedCategory.Q.map a) hQa)
    (⟨x, hx₁⟩ : (Y.restrict U₁.isOpenEmbedding).carrier)
  obtain ⟨e₁, e₂⟩ := Functor.Q_map_comp_eq_id_of_factors
    (RingedSpace.restrictModules (Y.restrict U₁.isOpenEmbedding) U₂) a b hb
  exact exists_localSplitting_of_restrict_chainPairing U₁ U₂ hP hP' _ b e₁ e₂ ⟨⟨x, hx₁⟩, hx₂⟩

end DCAG.Cohomology.InvertibleDerived

end
