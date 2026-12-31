/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/FlatRepresentative.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/FlatCokernel.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/BoundedBelowFlatRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one proof for bounded and for
unbounded tor-amplitude; docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatnessAndRightExactness
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.KFlat.TwoOutOfThreeShortExact
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatCoverTensorExactness
import Preliminaries.Tags.StacksAttribute

/-!
# Tor-amplitude and complexes of flat modules

Let `(C, O)` be a ringed site. An object of `D(O)` has tor-amplitude in `[a, b]` if and only if it
is represented by a complex of flat modules with terms in the degrees `a, …, b`. It has
tor-amplitude in `[a, ∞)` if and only if it is represented by a K-flat complex of flat modules with
terms in the degrees `≥ a`.

The step is Tag 08G0: let `P` be a K-flat complex of flat modules with tor-amplitude in `[a, ∞)`.
Then `coker(P^{a-1} ⟶ P^a)` is flat, so the terms of the truncation `τ_{≥a} P` are flat.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_flatRepresentative`,
  `DCAG.SheafOfModules.DerivedTensorProduct.exists_flatRepresentative_of_hasTorAmplitude`: the
  bounded case.
* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitudeGE_iff_exists_kFlatRepresentative`: the
  case of `[a, ∞)`.
* `DCAG.SheafOfModules.DerivedTensorProduct.isFlat_cokernel_of_hasTorAmplitudeGE`: the cokernel.

## References

* [Stacks Project, Tag 08G0](https://stacks.math.columbia.edu/tag/08G0)
* [Stacks Project, Tag 08G1](https://stacks.math.columbia.edu/tag/08G1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor tensorComplex)
open scoped ZeroObject

universe u v w d

namespace CochainComplex

variable {A : Type*} [Category* A] [Abelian A] (K : CochainComplex A ℤ) (a : ℤ)

/-- The kernel sequence of the projection `K ⟶ τ_{≥a} K` is exact. -/
theorem shortExact_kernelSequence_πTruncGE :
    (ShortComplex.kernelSequence (K.πTruncGE a)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _) inferInstance
    (inferInstanceAs (Epi (HomologicalComplex.πTruncGE K (ComplexShape.embeddingUpIntGE a))))

/-- The kernel of the projection `K ⟶ τ_{≥a} K` has no terms in the degrees `> a`. -/
theorem isStrictlyLE_kernelSequence_πTruncGE :
    (ShortComplex.kernelSequence (K.πTruncGE a)).X₁.IsStrictlyLE a := by
  rw [isStrictlyLE_iff]
  intro i hi
  have : IsIso ((K.πTruncGE a).f i) := K.isIso_πTruncGE_f _
    (show (ComplexShape.embeddingUpIntGE a).f (i - a).natAbs = i by
      rw [ComplexShape.embeddingUpIntGE_f, Int.natAbs_of_nonneg (by lia)]
      lia)
    (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff, Int.natAbs_eq_zero]; lia)
  have h := (K.shortExact_kernelSequence_πTruncGE a).map_of_exact
    (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)
  have := h.mono_f
  exact IsZero.of_mono_eq_zero _
    (h.exact.mono_g_iff.1 (inferInstanceAs (Mono ((K.πTruncGE a).f i))))

/-- The object `P^a / d(P^{a-1})` is the cokernel of the differential. -/
def opcyclesIsoCokernelD : K.opcycles a ≅ cokernel (K.d (a - 1) a) :=
  IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel (a - 1) a (by simp))
      (colimit.isColimit _)

end CochainComplex

namespace DCAG.SheafOfModules.DerivedTensorProduct

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, v, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

/-! ### Complexes of flat modules give bounds for the tor-amplitude -/

/-- For a K-flat complex `K` the cohomology of `K ⊗^L L` is that of the total complex. -/
private def homologyTensorIso (T : DerivedTensorProduct.{u, v, w, d} X)
    (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ)
    (hK : IsKFlat X.O K) (i : ℤ) :
    (DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) i).obj
      ((T.tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L)) ≅
    (((tensorComplex X.O).obj K).obj L).homology i :=
  (DerivedCategory.homologyFunctor _ i).mapIso (T.comparisonLeft K L hK) ≪≫
    (DerivedCategory.homologyFunctorFactors _ i).app _

/-- If `K` is K-flat and `K^i = 0`, then `H^i(K ⊗^L F) = 0` for every module `F`. -/
private theorem isZero_homology_tensor (T : DerivedTensorProduct.{u, v, w, d} X)
    {E : RingedSite.DerivedModules.{u, v, w, d} X}
    {K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ} (hK : IsKFlat X.O K)
        (e : DerivedCategory.Q.obj K ≅ E)
    (F : RingedSite.Modules.{u, v, w} X) {i : ℤ} (hi : IsZero (K.X i)) :
    IsZero ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) i).obj
      ((T.tensor.obj E).obj ((DerivedCategory.singleFunctor _ 0).obj F))) :=
  ((CochainComplex.KFlatBifunctor.isZero_homology_mapBifunctor_single (sheafTensor X.O) K F i
    hi).of_iso (homologyTensorIso T K _ hK i)).of_iso
      ((T.tensorModule F ⋙ DerivedCategory.homologyFunctor _ i).mapIso e.symm)

/-- An object that is represented by a K-flat complex without terms below `a` has tor-amplitude in
`[a, ∞)`. -/
theorem hasTorAmplitudeGE_of_kFlatRepresentative (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a : ℤ)
    (K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ)
    (hKflat : IsKFlat X.O K) (hzero : ∀ i : ℤ, i < a → IsZero (K.X i))
    (e : DerivedCategory.Q.obj K ≅ E) : HasTorAmplitudeGE T E a :=
  fun F i hi ↦ isZero_homology_tensor T hKflat e F (hzero i hi)

/-- **Tag 08G1, (2) ⇒ (1).** An object that is represented by a complex of flat modules with terms
in the degrees `a, …, b` has tor-amplitude in `[a, b]`. -/
@[stacks 08G1 "(2) ⇒ (1)"]
theorem hasTorAmplitude_of_flatRepresentative (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ)
    (K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (K.X i))
    (hzero : ∀ i : ℤ, i ∉ Set.Icc a b → IsZero (K.X i)) (e : DerivedCategory.Q.obj K ≅ E) :
    HasTorAmplitude T E a b :=
  fun F i hi ↦ isZero_homology_tensor T (kFlat_of_boundedAbove_of_flat X.O K
    ⟨b, (CochainComplex.isStrictlyLE_iff _ _).2 fun j hj ↦ hzero j (Set.notMem_Icc_of_gt hj)⟩
      hflat) e F (hzero i hi)

/-! ### The cokernel -/

/-- Let `K` be K-flat with tor-amplitude in `[a, ∞)`. Then the complex `K ⊗ F` is exact in the
degrees `< a` for every module `F`. -/
theorem exactAt_rowComplex_of_hasTorAmplitudeGE (T : DerivedTensorProduct.{u, v, w, d} X)
    (K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ) (a i : ℤ) (hKflat : IsKFlat X.O K)
    (hamp : HasTorAmplitudeGE T (DerivedCategory.Q.obj K) a)
    (F : RingedSite.Modules.{u, v, w} X) (hi : i < a) :
    (CochainComplex.KFlatBifunctor.rowComplex (sheafTensor.{u, v, w, w, w} X.O) K F).ExactAt i :=
  ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    ((hamp F i hi).of_iso (homologyTensorIso T K _ hKflat i).symm)).of_iso
      (CochainComplex.KFlatBifunctor.totalSingleIso (sheafTensor.{u, v, w, w, w} X.O) K F)

/-- Let `K` be a K-flat complex of flat modules with tor-amplitude in `[a, ∞)`. Then the cokernel of
`K^{a-1} ⟶ K^a` is flat. -/
theorem isFlat_cokernel_of_hasTorAmplitudeGE (T : DerivedTensorProduct.{u, v, w, d} X)
    (K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ) (a : ℤ) (hKflat : IsKFlat X.O K)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (K.X i))
    (hamp : HasTorAmplitudeGE T (DerivedCategory.Q.obj K) a) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (cokernel (K.d (a - 1) a)) := by
  let T' := sheafTensor.{u, v, w, w, w} X.O
  let S := K.sc' (a - 2) (a - 1) a
  have := preservesFiniteColimits_sheafTensorObj X.O
  have := preservesFiniteColimits_sheafTensorFlipObj X.O
  have : PreservesFiniteLimits (T'.obj S.X₂) := (exact_sheafTensorObj_of_isFlat X.O (hflat _)).1
  have : PreservesFiniteLimits (T'.obj S.X₃) := (exact_sheafTensorObj_of_isFlat X.O (hflat a)).1
  have hS (M : RingedSite.Modules.{u, v, w} X) : (S.map (T'.flip.obj M)).Exact :=
    (HomologicalComplex.exactAt_iff' _ (a - 2) (a - 1) a
      ((ComplexShape.up ℤ).prev_eq' (show a - 2 + 1 = a - 1 by lia))
      ((ComplexShape.up ℤ).next_eq' (show a - 1 + 1 = a by lia))).1
        (exactAt_rowComplex_of_hasTorAmplitudeGE T K a (a - 1) hKflat hamp M (by lia))
  have := DCAG.Cohomology.TorAmplitude.FlatCokernel.preservesMonomorphisms_tensor_cokernel T' S hS
  have {M N : RingedSite.Modules.{u, v, w} X} (f : M ⟶ N) :
      PreservesColimit (parallelPair f 0) (T'.obj (cokernel S.g)) :=
    ((preservesFiniteColimits_sheafTensorObj X.O
      (cokernel S.g)).preservesFiniteColimits WalkingParallelPair).preservesColimit
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels (T'.obj (cokernel S.g))
  have {M N : RingedSite.Modules.{u, v, w} X} (f : M ⟶ N) :
      PreservesLimit (parallelPair f 0) (T'.obj (cokernel S.g)) :=
    Functor.PreservesHomology.preservesKernel _ f
  exact isFlat_of_exactFunctor_sheafTensorFlip X.O _ ((exactFunctor _ _).prop_of_iso
    ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).app (cokernel S.g))
      ((exactFunctor_iff _).2 ⟨Functor.preservesFiniteLimits_of_preservesKernels _, inferInstance⟩))

/-- **Tag 08G0.** Let `K` be a complex of flat modules that is bounded above and has tor-amplitude
in `[a, b]`. Then the cokernel of `K^{a-1} ⟶ K^a` is flat. -/
@[stacks 08G0 "for a given derived tensor product `T`"]
theorem isFlat_cokernel_of_hasTorAmplitude (T : DerivedTensorProduct.{u, v, w, d} X)
    (K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ) (a b : ℤ)
    (hbound : ∃ n : ℤ, K.IsStrictlyLE n)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (K.X i))
    (hamp : HasTorAmplitude T (DerivedCategory.Q.obj K) a b) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (cokernel (K.d (a - 1) a)) :=
  isFlat_cokernel_of_hasTorAmplitudeGE T K a (kFlat_of_boundedAbove_of_flat X.O K hbound hflat)
      hflat
    (hasTorAmplitudeGE_of_hasTorAmplitude T _ a b hamp)

/-! ### Flat modules and truncations -/

section

variable {P : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ} {a : ℤ}
  (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (P.X i))
  (hcoker : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O)
    (cokernel (P.d (a - 1) a)))
include hflat hcoker

omit [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)] in
/-- If the terms of `P` and the cokernel of `P^{a-1} ⟶ P^a` are flat, then so are the terms of
`τ_{≥a} P`. -/
theorem isFlat_truncGE_X (i : ℤ) : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O)
    ((P.truncGE a).X i) := by
  obtain h | rfl | h := lt_trichotomy i a
  · exact isFlat_of_isZero X.O ((P.truncGE a).isZero_of_isStrictlyGE a i h)
  · exact FlatRetract.isFlat_of_iso X.O
      ((P.opcyclesIsoCokernelD i).symm ≪≫ (P.truncGEXIsoOpcycles i).symm) hcoker
  · exact FlatRetract.isFlat_of_iso X.O (P.truncGEXIso a i h).symm (hflat i)

omit [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)] in
/-- If moreover `P` is K-flat, then so is `τ_{≥a} P`. -/
theorem isKFlat_truncGE (hP : IsKFlat X.O P) : IsKFlat X.O (P.truncGE a) := by
  let S := ShortComplex.kernelSequence (P.πTruncGE a)
  have hS : S.ShortExact := P.shortExact_kernelSequence_πTruncGE a
  have ht := isFlat_truncGE_X hflat hcoker
  have hk (i : ℤ) : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (S.X₁.X i) :=
    FlatTwoOutOfThree.isFlat_left_of_shortExact X.O
      (S.map (HomologicalComplex.eval _ (ComplexShape.up ℤ) i))
      (hS.map_of_exact (HomologicalComplex.eval _ (ComplexShape.up ℤ) i)) (hflat i) (ht i)
  exact KFlatTwoOutOfThree.kFlat_right_of_shortExact X.O S hS ht
    (kFlat_of_boundedAbove_of_flat X.O _ ⟨a, P.isStrictlyLE_kernelSequence_πTruncGE a⟩ hk) hP

/-- Let `P` be a K-flat complex of flat modules without cohomology below `a` such that the cokernel
of `P^{a-1} ⟶ P^a` is flat. Then `P` has tor-amplitude in `[a, ∞)`. -/
theorem hasTorAmplitudeGE_of_isFlat_cokernel (T : DerivedTensorProduct.{u, v, w, d} X)
    (hP : IsKFlat X.O P) [P.IsGE a] : HasTorAmplitudeGE T (DerivedCategory.Q.obj P) a :=
  hasTorAmplitudeGE_of_kFlatRepresentative T _ a (P.truncGE a) (isKFlat_truncGE hflat hcoker hP)
    (fun i hi ↦ (P.truncGE a).isZero_of_isStrictlyGE a i hi)
    (asIso (DerivedCategory.Q.map (P.πTruncGE a))).symm

end

/-! ### The cohomology of an object with bounded tor-amplitude -/

/-- If `E` has tor-amplitude in `[a, ∞)`, then `H^i(E) = 0` for `i < a`. -/
theorem isGE_of_hasTorAmplitudeGE (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a : ℤ) (hE : HasTorAmplitudeGE T E a) :
      E.IsGE a :=
  (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ (hE (_root_.SheafOfModules.unit (ringSheaf X.O)) i
    hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso (T.unitIso E).symm)

/-- If `E` has tor-amplitude in `[a, b]`, then `H^i(E) = 0` for `i ∉ [a, b]`. -/
theorem isZero_homology_of_hasTorAmplitude (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) {a b i : ℤ} (hamp : HasTorAmplitude T E a b)
    (hi : i ∉ Set.Icc a b) :
    IsZero ((DerivedCategory.homologyFunctor (RingedSite.Modules.{u, v, w} X) i).obj E) :=
  (hamp (_root_.SheafOfModules.unit (ringSheaf X.O)) i hi).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso (T.unitIso E).symm)

/-- If `E` has tor-amplitude in `[a, b]`, then `H^i(E) = 0` for `i < a`. -/
theorem isGE_of_hasTorAmplitude (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) {a b : ℤ} (hamp : HasTorAmplitude T E a b) :
      E.IsGE a :=
  isGE_of_hasTorAmplitudeGE T E a (hasTorAmplitudeGE_of_hasTorAmplitude T E a b hamp)

/-- If `E` has tor-amplitude in `[a, b]`, then `H^i(E) = 0` for `i > b`. -/
theorem isLE_of_hasTorAmplitude (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) {a b : ℤ} (hamp : HasTorAmplitude T E a b) :
      E.IsLE b :=
  (DerivedCategory.isLE_iff _ _).2 fun _ hi ↦
    isZero_homology_of_hasTorAmplitude T E hamp (Set.notMem_Icc_of_gt hi)

/-! ### Representatives -/

omit [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)] in
/-- An object without cohomology above `b` is represented by a complex of flat modules without terms
above `b`. -/
theorem exists_flat_isStrictlyLE (E : RingedSite.DerivedModules.{u, v, w, d} X) (b : ℤ) [E.IsLE b] :
    ∃ P : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ,
        (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (P.X i)) ∧
      P.IsStrictlyLE b ∧ Nonempty (DerivedCategory.Q.obj P ≅ E) := by
  obtain ⟨M, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE E b
  let F : ObjectProperty (RingedSite.Modules.{u, v, w} X) := fun G ↦
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) G
  have : F.ContainsZero := ⟨⟨_, isZero_kernel_of_mono (𝟙 (_root_.SheafOfModules.unit
    (ringSheaf X.O))), isFlat_of_isZero X.O (isZero_kernel_of_mono _)⟩⟩
  obtain ⟨P, f, -, hf, hP, hPLE⟩ := (CochainComplex.exists_quasiIso_prop F (fun G ↦
    have ⟨G', f, hG', hf⟩ := FlatCover.exists_epi_from_isFlat X.O G
    ⟨G', hG', f, hf⟩) b).1 M
  exact ⟨P, hP, hPLE, ⟨asIso (DerivedCategory.Q.map f) ≪≫ e.symm⟩⟩

omit [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)] in
/-- Let `P` be a complex of flat modules without terms above `b ≥ a` and without cohomology below
`a`, such that the cokernel of `P^{a-1} ⟶ P^a` is flat. Then `τ_{≥a} P` is a complex of flat modules
with terms in the degrees `a, …, b`, and it is isomorphic to `P` in the derived category. -/
theorem exists_flatRepresentative_of_isFlat_cokernel
    (P : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ) {a b : ℤ} (hab : a ≤ b)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (P.X i))
    (hcoker : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O)
      (cokernel (P.d (a - 1) a)))
    [P.IsStrictlyLE b] [P.IsGE a] :
    ∃ K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ,
      (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (K.X i)) ∧
      (∀ i : ℤ, i ∉ Set.Icc a b → IsZero (K.X i)) ∧
      Nonempty (DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj P) := by
  refine ⟨P.truncGE a, isFlat_truncGE_X hflat hcoker, fun i hi ↦ ?_,
    ⟨(asIso (DerivedCategory.Q.map (P.πTruncGE a))).symm⟩⟩
  obtain h | h : i < a ∨ b < i := by simpa only [Set.mem_Icc, not_and_or, not_le] using hi
  · exact (P.truncGE a).isZero_of_isStrictlyGE a i h
  · exact (P.isZero_of_isStrictlyLE b i h).of_iso (P.truncGEXIso a i (by lia))

/-- An object with tor-amplitude in `[a, ∞)` and without cohomology above `b ≥ a` is represented by
a complex of flat modules with terms in the degrees `a, …, b`. -/
theorem exists_flatRepresentative_of_hasTorAmplitudeGE (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) (hab : a ≤ b)
    (hE : HasTorAmplitudeGE T E a) [E.IsLE b] :
    ∃ K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ,
      (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (K.X i)) ∧
      (∀ i : ℤ, i ∉ Set.Icc a b → IsZero (K.X i)) ∧
      Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  obtain ⟨P, hP, _, ⟨e⟩⟩ := exists_flat_isStrictlyLE E b
  have hPE := hE.of_iso e
  have : P.IsGE a := (DerivedCategory.isGE_Q_obj_iff P a).1 (isGE_of_hasTorAmplitudeGE T _ a hPE)
  obtain ⟨K, hK, hK', ⟨e'⟩⟩ := exists_flatRepresentative_of_isFlat_cokernel P hab hP
    (isFlat_cokernel_of_hasTorAmplitudeGE T P a
      (kFlat_of_boundedAbove_of_flat X.O P ⟨b, inferInstance⟩ hP) hP hPE)
  exact ⟨K, hK, hK', ⟨e' ≪≫ e⟩⟩

/-- **Tag 08G1, (1) ⇒ (2).** An object with tor-amplitude in `[a, b]` is represented by a complex
of flat modules with terms in the degrees `a, …, b`. -/
@[stacks 08G1 "(1) ⇒ (2)"]
theorem exists_flatRepresentative_of_hasTorAmplitude (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) (hamp : HasTorAmplitude T E a b) :
    ∃ K : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ,
      (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (K.X i)) ∧
      (∀ i : ℤ, i ∉ Set.Icc a b → IsZero (K.X i)) ∧
      Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  have := isLE_of_hasTorAmplitude T E hamp
  obtain hab | hab := le_or_gt a b
  · exact exists_flatRepresentative_of_hasTorAmplitudeGE T E a b hab
      (hasTorAmplitudeGE_of_hasTorAmplitude T E a b hamp)
  · have := isGE_of_hasTorAmplitude T E hamp
    have h (i : ℤ) : IsZero ((0 : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ).X i) :=
      (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
    exact ⟨0, fun i ↦ isFlat_of_isZero X.O (h i), fun i _ ↦ h i,
      ⟨(DerivedCategory.Q.map_isZero (isZero_zero _)).iso
        (DerivedCategory.TStructure.t.isZero E b a hab)⟩⟩

/-- An object has tor-amplitude in `[a, b]` if it has tor-amplitude in `[a, ∞)` and no cohomology
above `b`. -/
theorem hasTorAmplitude_of_hasTorAmplitudeGE (T : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u, v, w, d} X) (a b : ℤ) (hE : HasTorAmplitudeGE T E a)
      [E.IsLE b] :
    HasTorAmplitude T E a b := by
  obtain hab | hab := le_or_gt a b
  · obtain ⟨K, hK, hK', ⟨e⟩⟩ := exists_flatRepresentative_of_hasTorAmplitudeGE T E a b hab hE
    exact hasTorAmplitude_of_flatRepresentative T E a b K hK hK' e
  · have := isGE_of_hasTorAmplitudeGE T E a hE
    exact fun F i _ ↦ Functor.map_isZero (T.tensorModule F ⋙ DerivedCategory.homologyFunctor _ i)
      (DerivedCategory.TStructure.t.isZero E b a hab)

end DCAG.SheafOfModules.DerivedTensorProduct

namespace DCAG.SheafOfModules.DerivedTensorProduct

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, u, u}} [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} X)]
  [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- An object with tor-amplitude in `[a, ∞)` is represented by a K-flat complex of flat modules
without terms below `a`. -/
theorem exists_kFlatRepresentative_of_hasTorAmplitudeGE (T : DerivedTensorProduct.{u, u, u, d} X)
    (E : RingedSite.DerivedModules.{u, u, u, d} X) (a : ℤ) (hE : HasTorAmplitudeGE T E a) :
    ∃ K : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ, IsKFlat X.O K ∧
      (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.O) (K.X i)) ∧
      (∀ i : ℤ, i < a → IsZero (K.X i)) ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) := by
  obtain ⟨P, p, hPK, hP, hp, -⟩ :=
    KFlatResolution.exists_kFlatResolution X.O (DerivedCategory.Q.objPreimage E)
  let e : DerivedCategory.Q.obj P ≅ E :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso E
  have hPE := hE.of_iso e
  have : P.IsGE a := (DerivedCategory.isGE_Q_obj_iff P a).1 (isGE_of_hasTorAmplitudeGE T _ a hPE)
  have hc := isFlat_cokernel_of_hasTorAmplitudeGE T P a hPK hP hPE
  exact ⟨P.truncGE a, isKFlat_truncGE hP hc hPK, isFlat_truncGE_X hP hc,
    fun i hi ↦ (P.truncGE a).isZero_of_isStrictlyGE a i hi,
    ⟨(asIso (DerivedCategory.Q.map (P.πTruncGE a))).symm ≪≫ e⟩⟩

/-- An object has tor-amplitude in `[a, ∞)` if and only if it is represented by a K-flat complex of
flat modules without terms below `a`. -/
theorem hasTorAmplitudeGE_iff_exists_kFlatRepresentative (T : DerivedTensorProduct.{u, u, u, d} X)
    (E : RingedSite.DerivedModules.{u, u, u, d} X) (a : ℤ) :
    HasTorAmplitudeGE T E a ↔
      ∃ K : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ, IsKFlat X.O K ∧
        (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.O) (K.X i)) ∧
        (∀ i : ℤ, i < a → IsZero (K.X i)) ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) :=
  ⟨exists_kFlatRepresentative_of_hasTorAmplitudeGE T E a, fun ⟨K, hK, _, h, ⟨e⟩⟩ ↦
    hasTorAmplitudeGE_of_kFlatRepresentative T E a K hK h e⟩

end DCAG.SheafOfModules.DerivedTensorProduct

end
