/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationAffineMember
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationAmplitudeBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationExtensionByZero
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareGeometry
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquareStep
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
import Preliminaries.Tags.StacksAttribute

/-!
# Approximation by perfect complexes across an elementary distinguished square

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of algebraic spaces over a scheme
`S` with `U` quasi-compact, `V` affine and `U ×_X V` quasi-compact.  **Stacks 08HN**: if
approximation by perfect complexes holds on `U`, it holds on `X`.

## Main results

* `AlgebraicGeometry.Space.approximationByPerfectComplexes_of_isElementaryDistinguishedSquare`:
  approximation by perfect complexes passes from `U` to `X` along an elementary distinguished square
  with `V` affine ([Stacks, Tag 08HN]).

## References

* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
* [Stacks Project, Tag 08HJ](https://stacks.math.columbia.edu/tag/08HJ)
* [Stacks Project, Tag 08HL](https://stacks.math.columbia.edu/tag/08HL)
* [Stacks Project, Tag 08HM](https://stacks.math.columbia.edu/tag/08HM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 10000] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective smallEtaleRingedSite_hasSheafify_over
  smallEtaleRingedSite_wEqualsLocallyBijective_over

attribute [local instance] pointTopology etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-- Let `(U ⊆ W, f : V ⟶ W)` be an elementary distinguished square with `V` affine and `U ×_W V`
quasi-compact, and let `T ⊆ |W|` be closed with quasi-compact open complement.  There is `r` such
that approximation holds for `(T, E, m)` as soon as `Hⁱ(E)` is supported on `|W| ∖ |U|` for
`i ≥ m - r` and, for some `s ≥ r`, `E` is `(m - s)`-pseudo-coherent with `Hⁱ(E)` supported on `T`
for `i ≥ m - s`. -/
theorem exists_approximationHolds_of_supportOfSheaf_subset_compl {W : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor W.1} {f : V ⟶ W.1}
    (hsq' : IsElementaryDistinguishedSquare B S hS W.2 U f) (hVaff : IsAffineSpace B S hS V)
    (hUVqc' : IsQuasiCompactSpace B S hS (edsInter B S hS hsq').1)
    (T : Set (points B S hS W.1)) (hT : IsClosed T)
    (hTqc : IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS W.1 W.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι) :
    ∃ r : ℤ, 0 ≤ r ∧ ∀ s : ℤ, r ≤ s → ∀ (m : ℤ)
      (E : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2),
      IsApproximationObject B S hS W.1 W.2 T s m E →
      (∀ i : ℤ, m - r ≤ i → supportOfSheaf B S hS W.1 ((SheafOfModules.toSheaf
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O)).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS W.1 W.2) i).obj E.obj)) ⊆
          edsComplementPoints B S hS U) →
      ApproximationHolds B S hS W.1 W.2 T E m := by
  obtain ⟨rV, hrV⟩ := exists_approximation_edsEtale B S hS hsq' hVaff hUVqc' T hT hTqc
  refine ⟨max rV 0, le_max_right _ _, fun s hs m E hin hamp ↦ ?_⟩
  have hT'U : T ∩ edsComplementPoints B S hS U ⊆ edsComplementPoints B S hS U :=
    Set.inter_subset_right
  have hsuppT' : ∀ i : ℤ, m - max rV 0 ≤ i →
      supportOfSheaf B S hS W.1 ((SheafOfModules.toSheaf
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS W.1 W.2) i).obj E.obj)) ⊆
      T ∩ edsComplementPoints B S hS U := fun i hi ↦
    Set.subset_inter (hin.2 i (by lia)) (hamp i (by lia))
  have happrox := hrV ((quasicoherentDerivedEtalePullback B S hS (edsEtaleHom B S hS hsq')
      (isEtale_edsEtaleHom B S hS hsq')).obj E) m
    (isPseudoCoherentFrom_of_le B S hS _ _ (isPseudoCoherentFrom_etaleModulePullback B S hS
      (edsEtaleHom B S hS hsq') (isEtale_edsEtaleHom B S hS hsq') E.obj _ hin.1) (by lia))
    (fun i hi p hp ↦ by
      have hp' := (supportOfSheaf_eq_of_iso B S hS (edsEtale B S hS hsq')
        (((edsRestrictEtale B S hS hsq').mapDerivedCategoryHomologyIso i).app E.obj)).le hp
      have hp'' := (Set.ext_iff.1 (supportOfSheaf_toSheaf_etaleModulePullback B S hS
        (edsEtaleHom B S hS hsq') (isEtale_edsEtaleHom B S hS hsq')
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS W.1 W.2) i).obj E.obj)) p).1 hp'
      exact hsuppT' i (by lia) hp'')
  obtain ⟨P, hP, hPs, α, hαi, hαe⟩ := approximationHolds_of_approximationHolds_edsEtale B S hS
    hsq' (T ∩ edsComplementPoints B S hS U) hT'U E m happrox
    (fun i hi ↦ hsuppT' i (by lia))
  exact ⟨P, hP, hPs.mono B S hS W.1 W.2 Set.inter_subset_left, α, hαi, hαe⟩

/-- Stacks 08HN at an algebraic space given as an object of `AlgebraicSpaces`. -/
theorem approximationByPerfectComplexes_of_eds {W : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : Subfunctor W.1} {f : V ⟶ W.1}
    (hsq' : IsElementaryDistinguishedSquare B S hS W.2 U f)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hVaff : IsAffineSpace B S hS V)
    (hUVqc : IsQuasiCompactSpace B S hS (U.preimage f).toFunctor)
    (hU : ApproximationByPerfectComplexes.{u, u} B S hS U.toFunctor hsq'.isOpenSubspace.1) :
    ApproximationByPerfectComplexes.{u, u} B S hS W.1 W.2 := by
  have hUVqc' : IsQuasiCompactSpace B S hS (edsInter B S hS hsq').1 :=
    isQuasiCompactSpace_of_iso B S hS ((Subfunctor.isPullback_preimage f U).isoPullback ≪≫
      (Iso.refl _ : pullback U.ι f ≅ (edsInter B S hS hsq').1)) hUVqc
  refine approximationByPerfectComplexes_of_amplitudeInduction B S hS W.1 W.2
    (edsComplementPoints B S hS U) ?_
  intro T hT hTqc
  have hTU : IsClosed (pointsMap B S hS U.toFunctor U.ι ⁻¹' T) :=
    hT.preimage (continuous_pointsMap B S hS _)
  have hTUqc := isQuasiCompact_openSubspacesOrderIso_symm_preimage B S hS W.2
    hsq'.isOpenSubspace.1 U.ι T hT hTqc hTU
  obtain ⟨rU, hrU⟩ := hU _ hTU hTUqc
  obtain ⟨rV, hrV0, hrV⟩ :=
    exists_approximationHolds_of_supportOfSheaf_subset_compl B S hS hsq' hVaff hUVqc' T hT hTqc
  have hlift := supportedLiftProperty_edsSnd B S hS hsq' hVaff hUVqc' T hT hTqc
  refine ⟨max rU 0 + (rV + 1), rV + 1, ?_, ?_, ?_⟩
  · -- the base case
    intro m E hin hamp
    exact hrV _ (by lia) m E hin fun i hi ↦ hamp i (by lia)
  · -- the step
    intro m t E ht hin hamp
    refine exists_approximation_step B S hS hsq' T hlift (max rU 0) (fun E' m' hpc hs ↦ ?_)
      _ _ le_rfl m t E ht hin hamp
    exact hrU E' m' (isPseudoCoherentFrom_of_le B S hS _ _ hpc (by lia))
      (fun i hi ↦ hs i (by lia))
  · -- the amplitude exists, `U` being quasi-compact
    intro m E hin
    exact exists_cohomologySupportedOnFrom_compl_range B S hS (edsOpenHom B S hS hsq')
      (isEtale_edsOpenHom B S hS hsq') hUqc E _ hin.1

/-- **Stacks 08HN.**  Let `S` be a scheme and let `(U ⊆ X, j : V ⟶ X)` be an elementary
distinguished square of algebraic spaces over `S`, with `U` quasi-compact, `V` affine and
`U ×_X V` quasi-compact.  If approximation by perfect complexes holds on `U`, then approximation
by perfect complexes holds on `X`. -/
@[stacks 08HN]
theorem approximationByPerfectComplexes_of_isElementaryDistinguishedSquare
    {X V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (U : Subfunctor X) (f : V ⟶ X)
    (hsq : IsElementaryDistinguishedSquare B S hS hX U f)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hVaff : IsAffineSpace B S hS V)
    (hUVqc : IsQuasiCompactSpace B S hS (U.preimage f).toFunctor)
    (hU : ApproximationByPerfectComplexes.{u, u} B S hS U.toFunctor hsq.isOpenSubspace.1) :
    ApproximationByPerfectComplexes.{u, u} B S hS X hX :=
  approximationByPerfectComplexes_of_eds B S hS (W := ⟨X, hX⟩) hsq hUqc hVaff hUVqc hU

end AlgebraicGeometry.Space
