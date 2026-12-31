/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/DerivedTensorProductGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a proof through the sieve of
approximations; imports; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactnessGeneral
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.Slice.Sheafification
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Localization.FlatRestrictionFreeModuleUniverse

/-!
# The derived tensor product of pseudo-coherent objects

Let `(C, O)` be a ringed site. The derived tensor product of two pseudo-coherent objects of `D(O)`
is pseudo-coherent (Tag 09J9, part (2)). Locally the two objects are bounded above, and the tensor
product of strictly perfect approximations of them is an approximation of their derived tensor
product.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.exists_isKFlat_restrictComplex`: a K-flat representative
  whose restrictions to all slices are K-flat.
* `DCAG.SheafOfModules.DerivedTensorProduct.isPseudoCoherent_tensor`

## References

* [Stacks Project, Tag 09J9](https://stacks.math.columbia.edu/tag/09J9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor

namespace DCAG.SheafOfModules.DerivedTensorProduct

universe u d

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.ovFunctorLimits RingedSite.ovFunctorColimits
  RingedSite.overMapLimits RingedSite.overMapColimits RingedSite.iterHasSheafify RingedSite.iterWEq
  RingedSite.iterHasSheafifyAll RingedSite.iterWEqAll

/-- If the cohomology of `K|_V` is bounded above by `a`, then so is that of `K|_W` for `W ⟶ V`. -/
theorem isLE_restrictComplex_of_hom {X : AlgebraicGeometry.RingedSite.{u + 1, u, u}}
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{u}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ U : X.C, HasDerivedCategory.{d} (_root_.SheafOfModules.{u} ((ringSheaf X.O).over U))]
    {K : CochainComplex (RingedSite.Modules.{u + 1, u, u} X) ℤ}
    {V W : X.C} (g : W ⟶ V) {a : ℤ} (h : (DerivedCategory.Q.obj (X.restrictComplex K V)).IsLE a) :
    (DerivedCategory.Q.obj (X.restrictComplex K W)).IsLE a := by
  have := h
  have := DCAG.Homology.isLE_mapDerivedCategory_obj
    (_root_.SheafOfModules.overMap.{u} (ringSheaf.{u + 1, u, u} X.O) g)
    (DerivedCategory.Q.obj (X.restrictComplex K V)) a
  exact DerivedCategory.TStructure.t.isLE_of_iso (RingedSite.restrictComplexOverMapIso X K g) a

variable (X : AlgebraicGeometry.RingedSite.{u + 1, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u + 1, u, u} X)]
  [(sheafTensor.{u + 1, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u + 1, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u + 1, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor.{u + 1, u, u, u, u} X.O)
        (ComplexShape.up ℤ)]

/-- Let `α : P ⟶ A` be an approximation in the degrees `≥ n` and `β : Q ⟶ B` one in the degrees
`≥ m`, with `A ∈ D^{≤ a}(O)`, `B ∈ D^{≤ b}(O)` and `n ≤ a`. Then there is a morphism `P ⊗ Q ⟶ A ⊗ B`
that is an approximation in the degrees `≥ max (m + a) (n + b)`. -/
theorem exists_approximation_tensor (T : DerivedTensorProduct.{u + 1, u, u, d} X)
    (P Q A B : RingedSite.DerivedModules.{u + 1, u, u, d} X) (n m a b : ℤ) (hna : n ≤ a)
    (hA : A.IsLE a) (hB : B.IsLE b) (α : P ⟶ A)
    (hα : ∀ j, n < j → IsIso ((DerivedCategory.homologyFunctor _ j).map α))
    (hαn : Epi ((DerivedCategory.homologyFunctor _ n).map α)) (β : Q ⟶ B)
    (hβ : ∀ j, m < j → IsIso ((DerivedCategory.homologyFunctor _ j).map β))
    (hβm : Epi ((DerivedCategory.homologyFunctor _ m).map β)) :
    ∃ γ : (T.tensor.obj P).obj Q ⟶ (T.tensor.obj A).obj B,
      (∀ j, max (m + a) (n + b) < j → IsIso ((DerivedCategory.homologyFunctor _ j).map γ)) ∧
        Epi ((DerivedCategory.homologyFunctor _ (max (m + a) (n + b))).map γ) := by
  have hP : P.IsLE a := (DerivedCategory.isLE_iff P a).2 fun j hj ↦
    have := hα j (by lia)
    (DerivedCategory.isZero_of_isLE A a j hj).of_iso
      (asIso ((DerivedCategory.homologyFunctor _ j).map α))
  have h₁ := DerivedCategory.approximation_of_isLE_functor (T.tensor.obj P) a
    (fun Z c hZ ↦ by
      have := hZ
      have := isLE_tensor_general T P Z a c
      exact DerivedCategory.TStructure.t.isLE_of_le _ (a + c) (c + a) (by lia)) β m hβ hβm
  have h₂ := DerivedCategory.approximation_of_isLE_functor (T.tensor.flip.obj B) b
    (fun Z c hZ ↦ have := hZ; isLE_tensor_general T Z B c b) α n hα hαn
  refine ⟨(T.tensor.obj P).map β ≫ (T.tensor.flip.obj B).map α, fun j hj ↦ ?_, ?_⟩
  · have := h₁.1 j (by lia)
    have := h₂.1 j (by lia)
    rw [Functor.map_comp]
    infer_instance
  · have := DerivedCategory.epi_homologyMap_of_le _ _ _ (le_max_left (m + a) (n + b)) h₁.1 h₁.2
    have := DerivedCategory.epi_homologyMap_of_le _ _ _ (le_max_right (m + a) (n + b)) h₂.1 h₂.2
    rw [Functor.map_comp]
    infer_instance

variable [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{u}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Every object of `D(O)` is represented by a K-flat complex whose restrictions to all slices are
K-flat. -/
theorem exists_isKFlat_restrictComplex (K : RingedSite.DerivedModules.{u + 1, u, u, d} X) :
    ∃ A : CochainComplex (RingedSite.Modules.{u + 1, u, u} X) ℤ, IsKFlat X.O A ∧
      (∀ W : X.C, IsKFlat (X.over W).O (X.restrictComplex A W)) ∧
      Nonempty (DerivedCategory.Q.obj A ≅ K) := by
  obtain ⟨D, f, hD, hflat, hf, -⟩ := KFlatResolution.exists_resolution_colimit X.O
    (DerivedCategory.Q.objPreimage K)
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
  refine ⟨colimit D, KFlatResolution.kFlat_colimit_of_isStrictlyLE_of_isFlat X.O D hD hflat,
    fun W ↦ ?_, ⟨asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso K⟩⟩
  let F := _root_.SheafOfModules.overFunctor.{u} (ringSheaf X.O) W
  have : PreservesColimitsOfSize.{u, u} F :=
    pushforward_preservesColimits.{u + 1, u, u, u + 1, u, u} (J := X.J.over W) (K := X.J)
      (Over.forget W) (𝟙 ((ringSheaf X.O).over W))
  have : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink _
  have := CochainComplex.KFlat.preservesColimit_mapHomologicalComplex D F
  have := KFlatResolution.hasColimitsOfShape_nat (X.over W).O
  refine CochainComplex.KFlatBifunctor.KFlat.of_iso _
    (KFlatResolution.kFlat_colimit_of_isStrictlyLE_of_isFlat (X.over W).O
      (D ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n ↦ ?_) fun n i ↦
        FlatRestriction.FreeModuleUniverse.isFlat_over.{u, u, u, u + 1} X W _ (hflat n i))
    (preservesColimitIso (F.mapHomologicalComplex (ComplexShape.up ℤ)) D).symm
  obtain ⟨b, hb⟩ := hD n
  exact ⟨b, (CochainComplex.isStrictlyLE_iff _ b).2 fun i hi ↦
    F.map_isZero ((D.obj n).isZero_of_isStrictlyLE b i hi)⟩

variable [hSliceDerived : ∀ U : X.C,
    HasDerivedCategory.{d} (RingedSite.Modules.{u + 1, u, u} (X.over U))]

attribute [local instance] RingedSite.sliceHasDerivedCategory sliceDerived

variable [∀ U : X.C, (sheafTensor.{u + 1, u, u, u, u} (X.over U).O).Additive]
  [∀ (U : X.C) M, ((sheafTensor.{u + 1, u, u, u, u} (X.over U).O).obj M).Additive]
  [∀ (U : X.C) (K L : CochainComplex (RingedSite.Modules.{u + 1, u, u} (X.over U)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (sheafTensor.{u + 1, u, u, u, u} (X.over U).O) (ComplexShape.up ℤ)]

attribute [local instance] sliceTensorAdditive sliceTensorObjAdditive sliceHasMapBifunctor

omit [HasDerivedCategory.{d} (RingedSite.Modules.{u + 1, u, u} X)] in
/-- Suppose that `A|_W` and `B|_W` are K-flat with cohomology in the degrees `≤ a` and `≤ b`, and
have strictly perfect approximations in the degrees `≥ n` and `≥ m`, with `n ≤ a`. Then the objects
over which the complex `A ⊗ B` has one in the degrees `≥ max (m + a) (n + b)` cover `W`. -/
theorem approximationSieve_tensorComplex_mem
    (T : ∀ W : X.C, DerivedTensorProduct.{u + 1, u, u, d} (X.over W))
    {A B : CochainComplex (RingedSite.Modules.{u + 1, u, u} X) ℤ} {W : X.C}
    (hAW : IsKFlat (X.over W).O (X.restrictComplex A W))
    (hBW : IsKFlat (X.over W).O (X.restrictComplex B W)) {n m a b : ℤ} (hna : n ≤ a)
    (hA : (DerivedCategory.Q.obj (X.restrictComplex A W)).IsLE a)
    (hB : (DerivedCategory.Q.obj (X.restrictComplex B W)).IsLE b)
    (hAn : X.HasStrictlyPerfectApproximation A n W) (hBm : X.HasStrictlyPerfectApproximation B m
      W) :
    X.approximationSieve (((tensorComplex X.O).obj A).obj B) (max (m + a) (n + b)) W ∈ X.J W := by
  obtain ⟨P, hP, α, hα⟩ := hAn
  obtain ⟨Q, hQ, β, hβ⟩ := hBm
  have hα := (CochainComplex.isApproximation_iff_homologyFunctor_map α n).1 hα
  have hβ := (CochainComplex.isApproximation_iff_homologyFunctor_map β m).1 hβ
  obtain ⟨γ, hγ, hγ'⟩ := exists_approximation_tensor (X.over W) (T W) _ _ _ _ n m a b hna hA hB
    (DerivedCategory.Q.map α) hα.1 hα.2 (DerivedCategory.Q.map β) hβ.1 hβ.2
  have hflat {P : CochainComplex (RingedSite.Modules.{u + 1, u, u} (X.over W)) ℤ}
      (hP : IsStrictlyPerfect (ringSheaf (X.over W).O) P) : IsKFlat (X.over W).O P := by
    obtain ⟨_, r, hr⟩ := hP.exists_isZero_X
    exact kFlat_of_boundedAbove_of_flat (X.over W).O P
      ⟨r, (CochainComplex.isStrictlyLE_iff P r).2 fun i hi ↦ hr i (.inr hi)⟩
      fun i ↦ isFlat_X_of_isStrictlyPerfect (Y := X.over W) hP i
  have h := (X.over W).isPseudoCoherentFrom_of_iso (max (m + a) (n + b))
    ((X.over W).isPseudoCoherentFrom_Q_of_isStrictlyPerfect _
      (isStrictlyPerfect_tensorComplex (X.over W).O P Q hP hQ) _)
    ((T W).comparison P Q (hflat hP) (hflat hQ))
  exact (X.isPseudoCoherentFrom_over_iff _ W (DerivedCategory.Q.mapIso
      (RingedSite.tensorComplexOverIso.{u + 1, u, u} X W A B) ≪≫
        ((T W).comparison _ _ hAW hBW).symm)).1
    ((X.over W).isPseudoCoherentFrom_of_isApproximation h γ hγ hγ')

/-- **Tag 09J9, part (2).**  The derived tensor product of two pseudo-coherent objects of `D(O)` is
pseudo-coherent. -/
@[stacks 09J9 "part (2)", sga "6 I 2.16" "partial", sga "6 III 1.8" "Case X_i = Y_i = S"]
theorem isPseudoCoherent_tensor (T : DerivedTensorProduct.{u + 1, u, u, d} X)
    (TT : ∀ W : X.C, DerivedTensorProduct.{u + 1, u, u, d} (X.over W))
    (K L : RingedSite.DerivedModules.{u + 1, u, u, d} X) (hK : X.IsPseudoCoherent K)
    (hL : X.IsPseudoCoherent L) : X.IsPseudoCoherent ((T.tensor.obj K).obj L) := by
  obtain ⟨A, hA, hAW, ⟨eA⟩⟩ := exists_isKFlat_restrictComplex X K
  obtain ⟨B, hB, hBW, ⟨eB⟩⟩ := exists_isKFlat_restrictComplex X L
  have h {E : RingedSite.DerivedModules.{u + 1, u, u, d} X} (hE : X.IsPseudoCoherent E)
      {M : CochainComplex (RingedSite.Modules.{u + 1, u, u} X) ℤ} (e : DerivedCategory.Q.obj M ≅ E)
      (q : ℤ) (U : X.C) : X.approximationSieve M q U ∈ X.J U :=
    (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem M q).1
      (X.isPseudoCoherentComplexFrom_of_iso
      E q ((X.isPseudoCoherent_iff_forall_isPseudoCoherentFrom E).1 hE q) M e) U
  have hle {M : CochainComplex (RingedSite.Modules.{u + 1, u, u} X) ℤ} {V : X.C}
      (h : X.HasStrictlyPerfectApproximation M 0 V) :
      ∃ c : ℤ, (DerivedCategory.Q.obj (X.restrictComplex M V)).IsLE c := by
    obtain ⟨P, hP, α, hα⟩ := h
    obtain ⟨_, c, hc⟩ := hP.exists_isZero_X
    exact ⟨max 0 c, DerivedCategory.isLE_Q_obj_of_approximation 0 c (fun i hi ↦ hc i (.inr hi))
      (DerivedCategory.Q.map α) ((CochainComplex.isApproximation_iff_homologyFunctor_map α 0).1
        hα).1⟩
  refine ⟨((tensorComplex X.O).obj A).obj B, fun q ↦
    (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem _ q).2 fun U ↦ ?_,
    ⟨(T.comparison A B hA hB).symm ≪≫ (T.tensor.mapIso eA).app _ ≪≫ (T.tensor.obj K).mapIso eB⟩⟩
  refine X.approximationSieve_mem_of_locally _ q _ (X.J.intersection_covering (h hK eA 0 U)
      (h hL eB 0 U))
    fun V g hg ↦ ?_
  obtain ⟨a, ha⟩ := hle hg.1
  obtain ⟨b, hb⟩ := hle hg.2
  refine X.approximationSieve_mem_of_locally _ q _ (X.J.intersection_covering
    (h hK eA (min (q - b) a) V) (h hL eB (q - a) V)) fun W f hf ↦ X.J.superset_covering ?_
      (approximationSieve_tensorComplex_mem X TT (hAW W) (hBW W) (min_le_right _ _)
        (isLE_restrictComplex_of_hom f ha) (isLE_restrictComplex_of_hom f hb) hf.1 hf.2)
  exact X.approximationSieve_mono _ (by lia) W

end DCAG.SheafOfModules.DerivedTensorProduct

end
