/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedLocalHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalTransport
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LeftDualLocalCoevaluation
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.GlobalSplitting
import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalCohomology
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.TensorProduct
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModulesOfLE
import Preliminaries.DerivedCategories.DerivedCategory.MapsInverseUpToHomotopy

/-!
# The local splitting by a tensor pairing of complexes

Let $P$, $P'$ be strictly perfect complexes on a ringed space $X$ and $a \colon \mathcal O_X[0] \to
\mathrm{Tot}(P \otimes P')$, $b \colon \mathrm{Tot}(P \otimes P') \to \mathcal O_X[0]$ maps of
complexes that are inverse to each other in $D(\mathcal O_X)$.  Near every point $a$ and $b$ are a
homotopy equivalence, so the cohomology of $P$ and $P'$ splits there.

## Main results

* `DCAG.Cohomology.InvertibleDerived.exists_localSplitting_of_chainPairing`: this statement.

## References

* [Stacks Project, Tag 08C9](https://stacks.math.columbia.edu/tag/08C9)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open StrictlyPerfect DCAG.SheafOfModules.DerivedMonoidal

universe u d

namespace DCAG.Cohomology.InvertibleDerived



variable {X : RingedSpace.{u, u}}

/-- A map which is null-homotopic on $U$ is null-homotopic on every open $V \subseteq U$. -/
theorem nonempty_homotopy_zero_of_le {U V : Opens X.carrier} (h : V ≤ U)
    {A B : CochainComplex (OXMod.{u, u} X) ℤ} (f : A ⟶ B)
    (hU : Nonempty (Homotopy (((X.restrictModules U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f) 0)) :
    Nonempty (Homotopy (((X.restrictModules V).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f) 0) := by
  obtain ⟨hU⟩ := hU
  exact ⟨Functor.homotopyZeroOfNatIso (RingedSpace.restrictModulesOfLECompIso X h) f
    (((RingedSpace.restrictModulesOfLE X h).mapHomotopy hU).trans
      (Homotopy.ofEq (Functor.map_zero _ _ _)))⟩

/-- The restriction of $\mathcal O_X[0]$ to $V$ is $\mathcal O_V[0]$. -/
def restrictUnitComplexIso (V : Opens X.carrier) :
    ((X.restrictModules V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (LeftDualPerfect.unitComplex X) ≅
      (HomologicalComplex.single (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (X.restrict V.isOpenEmbedding).sheaf)) (ComplexShape.up ℤ) 0).obj
        (SheafOfModules.unit _) :=
  (HomologicalComplex.singleMapHomologicalComplex (X.restrictModules V) (ComplexShape.up ℤ)
    0).app _ ≪≫ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso (restrictUnitIso V)

/-- The restriction of a complex to $V$, as a complex of sheaves of modules over the ring sheaf of
$V$. It is reducible, being the restricted complex with its type written in another way. -/
abbrev restrictComplexR (V : Opens X.carrier) (P : CochainComplex (OXMod.{u, u} X) ℤ) :
    CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (X.restrict V.isOpenEmbedding).sheaf)) ℤ :=
  RingedSpace.restrictComplex P V

/-- A homotopy equivalence between the restrictions of $\mathrm{Tot}(P \otimes P')$ and
$\mathcal O_X[0]$ to $V$, as one between $\mathrm{Tot}(P|_V \otimes P'|_V)$ and $\mathcal
O_V[0]$. -/
def restrictedPairing (V : Opens X.carrier) (P P' : CochainComplex (OXMod.{u, u} X) ℤ)
    (heq : HomotopyEquiv (RingedSpace.restrictComplex
      (((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj P).obj P') V)
      (((X.restrictModules V).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (LeftDualPerfect.unitComplex X))) :
    HomotopyEquiv (HomologicalComplex.mapBifunctor (restrictComplexR V P) (restrictComplexR V P')
      (DCAG.SheafOfModules.Tensor.sheafTensor (X.restrict V.isOpenEmbedding).sheaf)
      (ComplexShape.up ℤ))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (SheafOfModules.unit _)) :=
  (HomotopyEquiv.ofIso
    (DCAG.Cohomology.RestrictionTensor.restrictComplexTensorIso X V P P').symm).trans
    (heq.trans (HomotopyEquiv.ofIso (restrictUnitComplexIso V)))

variable (X) in
/-- Let $P$, $P'$ be strictly perfect complexes and $a$, $b$ maps of complexes between
$\mathcal O_X[0]$ and $\mathrm{Tot}(P \otimes P')$ that are inverse to each other in
$D(\mathcal O_X)$. Then $P$ and $P'$ have a local splitting near every point. -/
theorem exists_localSplitting_of_chainPairing [inst : HasDerivedCategory.{d} (Mod X.sheaf)]
    (P P' : CochainComplex (OXMod.{u, u} X) ℤ) (hP : IsStrictlyPerfect P)
    (hP' : IsStrictlyPerfect P')
    (a : LeftDualPerfect.unitComplex X ⟶
      ((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj P).obj P')
    (b : ((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj P).obj P' ⟶
      LeftDualPerfect.unitComplex X)
    (hab : DerivedCategory.Q.map (a ≫ b) = 𝟙 _) (hba : DerivedCategory.Q.map (b ≫ a) = 𝟙 _)
    (x : X.carrier) : ∃ V : Opens X.carrier, x ∈ V ∧ Nonempty (LocalSplitting P P' V) := by
  have hT := StrictlyPerfect.isStrictlyPerfect_tensorComplex X P P' hP hP'
  let : HasDerivedCategory.{d} (OXMod.{u, u} X) := inst
  have key := fun {E : CochainComplex (OXMod.{u, u} X) ℤ} (hE : IsStrictlyPerfect E) (e : E ⟶ E)
      (he : DerivedCategory.Q.map e = 𝟙 _) ↦
    RingedSpace.exists_local_homotopy_zero_of_derived_eq_zero (e - 𝟙 _) hE (by simp [he]) x
  obtain ⟨V₁, hx₁, hh₁⟩ := key (LeftDualPerfect.isStrictlyPerfect_unitComplex X) _ hab
  obtain ⟨V₂, hx₂, hh₂⟩ := key hT _ hba
  obtain ⟨k₁⟩ := nonempty_homotopy_zero_of_le (inf_le_left : V₁ ⊓ V₂ ≤ V₁) _
    (RingedSpace.nonempty_homotopy_zero_restrictModules V₁ _ hh₁)
  obtain ⟨k₂⟩ := nonempty_homotopy_zero_of_le (inf_le_right : V₁ ⊓ V₂ ≤ V₂) _
    (RingedSpace.nonempty_homotopy_zero_restrictModules V₂ _ hh₂)
  let V := V₁ ⊓ V₂
  let h := restrictedPairing V P P'
    ((X.restrictModules V).mapHomotopyEquivOfNullHomotopic b a k₂ k₁)
  obtain ⟨a₀, b₀, hz⟩ := P.exists_forall_isZero_X hP.bounded
  obtain ⟨a₀', b₀', hz'⟩ := P'.exists_forall_isZero_X hP'.bounded
  obtain ⟨A⟩ := nonempty_localSplitting_top (X.restrict V.isOpenEmbedding) (restrictComplexR V P)
    (restrictComplexR V P')
    (fun i ↦ RingedSpace.isDirectSummandOfFiniteFree_restrictModules V (hP.directSummand i))
    (fun i ↦ RingedSpace.isDirectSummandOfFiniteFree_restrictModules V (hP'.directSummand i))
    a₀ b₀ a₀' b₀' (fun i hi ↦ (X.restrictModules V).map_isZero (hz i hi))
    (fun i hi ↦ (X.restrictModules V).map_isZero (hz' i hi)) h
  exact ⟨V.isOpenEmbedding.functor.obj ⊤, ⟨⟨x, ⟨hx₁, hx₂⟩⟩, trivial, rfl⟩,
    ⟨LocalSplitting.transport V (fun k ↦ (restrictModulesHomologyIso P V k).symm)
      (fun k ↦ (restrictModulesHomologyIso P' V k).symm) A⟩⟩

end DCAG.Cohomology.InvertibleDerived

end
