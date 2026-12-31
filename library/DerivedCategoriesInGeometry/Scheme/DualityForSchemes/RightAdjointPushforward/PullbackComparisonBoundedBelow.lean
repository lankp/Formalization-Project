/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparisonBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.QuasiCompactQuasiSeparated
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentPushforwardLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackBraided
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensorTriangulated
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentPerfectDual
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ProjectionFormulaQuasiCoherent
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomTriangulated
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.KFlat.ChosenResolution
public import Preliminaries.DerivedCategories.HomotopyColimitCoprojections
public import Preliminaries.DerivedCategories.TensorDiagonalApproximation
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleCoproduct
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroShift
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFullyFaithful
public import Preliminaries.DifferentialGradedAlgebra.Module.WeakGeneratorIsoCriterion
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# The map `Lf^*J ⊗ᴸ a(K) ⟶ a(J ⊗ᴸ K)` for `K` bounded below

Let `f : X ⟶ Y` be a proper morphism with `Y` Noetherian, and `a` the right adjoint of
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.  The map `Lf^*J ⊗ᴸ a(K) ⟶ a(J ⊗ᴸ K)` is invertible for `K`
bounded below and `J` of Tor amplitude bounded below.  It suffices to test it on compact objects `P`
of `D_QCoh(𝒪_X)`, which have duals.  The object `Rf_*P` is pseudo-coherent, so it is approximated by
perfect objects of `D_QCoh(𝒪_Y)`.

## Main definitions

* `DCAG.Duality.QuasiCoherentIsLE`, `DCAG.Duality.QuasiCoherentIsGE`: an object of `D_QCoh(𝒪_Z)` is
  concentrated in degrees `≤ p`, or `≥ q`.

## Main results

* `DCAG.Duality.exists_approximation_of_isPseudoCoherent`: a pseudo-coherent object is approximated
  by perfect ones.
* `DCAG.Duality.isIso_comparisonMap_of_isGE`: the map `Lf^*J ⊗ᴸ a(K) ⟶ a(J ⊗ᴸ K)` is invertible.

## References

* [Stacks Project, Tag 08ES](https://stacks.math.columbia.edu/tag/08ES)
* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
* [Stacks Project, Tag 0AA8](https://stacks.math.columbia.edu/tag/0AA8)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  MonoidalCategory

universe u

namespace DCAG.Duality

/-! ### Cohomological degrees on `D_QCoh` -/

section Degrees

variable {Z : Scheme.{u}}

/-- The object `E` of `D_QCoh(𝒪_Z)` is concentrated in degrees `≤ p`. -/
abbrev QuasiCoherentIsLE (p : ℤ) (E : quasiCoherentDerivedCategory Z) : Prop := E.obj.IsLE p

/-- The object `E` of `D_QCoh(𝒪_Z)` is concentrated in degrees `≥ q`. -/
abbrev QuasiCoherentIsGE (q : ℤ) (E : quasiCoherentDerivedCategory Z) : Prop := E.obj.IsGE q

/-- If `E` is concentrated in degrees `≤ p`, then `E[-1]` is concentrated in degrees `≤ p + 1`. -/
theorem quasiCoherentIsLE_shift (p : ℤ) (E : quasiCoherentDerivedCategory Z)
    (h : QuasiCoherentIsLE p E) :
    QuasiCoherentIsLE (p + 1) (E⟦(-1 : ℤ)⟧) := by
  have : E.obj.IsLE p := h
  have : DerivedCategory.TStructure.t.IsLE
      (((ObjectProperty.ι _) ⋙ shiftFunctor (DerivedCategory Z.Modules) (-1 : ℤ)).obj E)
      (p + 1) :=
    DerivedCategory.TStructure.t.isLE_shift E.obj p (-1) (p + 1) (by ring)
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (((ObjectProperty.ι _).commShiftIso (-1 : ℤ)).app E).symm (p + 1)

/-- If `E` is concentrated in degrees `≥ q`, then `E[-1]` is concentrated in degrees `≥ q + 1`. -/
theorem quasiCoherentIsGE_shift (q : ℤ) (E : quasiCoherentDerivedCategory Z)
    (h : QuasiCoherentIsGE q E) :
    QuasiCoherentIsGE (q + 1) (E⟦(-1 : ℤ)⟧) := by
  have : E.obj.IsGE q := h
  have : DerivedCategory.TStructure.t.IsGE
      (((ObjectProperty.ι _) ⋙ shiftFunctor (DerivedCategory Z.Modules) (-1 : ℤ)).obj E)
      (q + 1) :=
    DerivedCategory.TStructure.t.isGE_shift E.obj q (-1) (q + 1) (by ring)
  exact DerivedCategory.TStructure.t.isGE_of_iso
    (((ObjectProperty.ι _).commShiftIso (-1 : ℤ)).app E).symm (q + 1)

/-- If `E` is concentrated in degrees `≤ p` and `F` in degrees `≤ q`, then `E ⊗ F` is concentrated
in degrees `≤ p + q`. -/
theorem quasiCoherentIsLE_tensor (p q : ℤ) (E F : quasiCoherentDerivedCategory Z)
    (hE : QuasiCoherentIsLE p E) (hF : QuasiCoherentIsLE q F) :
      QuasiCoherentIsLE (p + q) (E ⊗ F) := by
  have h := @DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProduct _ _ _ Z.sheaf _ _ _ _ _ _
    (DCAG.Cohomology.TorAmplitude.derTensor Z.toRingedSpace) E.obj F.obj p q hE hF
  change (((@curriedTensor (DerivedCategory Z.Modules) _
    (Scheme.Modules.canonicalDerivedMonoidal Z)).obj E.obj).obj F.obj).IsLE (p + q)
  rw [curriedTensor_canonicalDerivedMonoidal_eq]
  exact h

/-- The monoidal unit of `D_QCoh(𝒪_Z)` is concentrated in degrees `≤ 0`. -/
theorem quasiCoherentIsLE_unit : QuasiCoherentIsLE 0 (𝟙_ (quasiCoherentDerivedCategory Z)) := by
  rw [tensorUnit_quasiCoherentDerivedCategory]
  have h : ∀ M : Z.Modules, ((DerivedCategory.singleFunctor Z.Modules 0).obj M).IsLE 0 :=
    fun _ ↦ inferInstance
  exact h _

/-- A morphism from an object concentrated in degrees `≤ p` to one concentrated in degrees `≥ q` is
zero if `p < q`. -/
theorem hom_eq_zero_of_quasiCoherentIsLE_of_quasiCoherentIsGE (p q : ℤ)
    (E F : quasiCoherentDerivedCategory Z) (hpq : p < q)
    (hE : QuasiCoherentIsLE p E) (hF : QuasiCoherentIsGE q F) (φ : E ⟶ F) : φ = 0 := by
  refine ObjectProperty.hom_ext _ ?_
  exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE φ.hom p q hpq hE hF

/-- An object `E` of `D_QCoh(𝒪_Z)` is concentrated in degrees `≥ m` if every morphism to `E` from an
object of `D_QCoh(𝒪_Z)` concentrated in degrees `≤ m - 1` is zero. -/
theorem quasiCoherentIsGE_of_forall_hom_eq_zero (m : ℤ) (E : quasiCoherentDerivedCategory Z)
    (h : ∀ T : quasiCoherentDerivedCategory Z, QuasiCoherentIsLE (m - 1) T → ∀ φ : T ⟶ E, φ = 0) :
    QuasiCoherentIsGE m E := by
  obtain ⟨d, rfl⟩ : ∃ d : ℤ, m = d + 1 := ⟨m - 1, (sub_add_cancel m 1).symm⟩
  let T : quasiCoherentDerivedCategory Z :=
    ⟨(DerivedCategory.TStructure.t.truncLE d).obj E.obj,
      fun i ↦ isQuasicoherent_homology_truncLE _ E.property d i⟩
  have hT : QuasiCoherentIsLE (d + 1 - 1) T := by
    rw [add_sub_cancel_right]
    change ((DerivedCategory.TStructure.t.truncLE d).obj E.obj).IsLE d
    infer_instance
  have h0 := h T hT
    (ObjectProperty.homMk ((DerivedCategory.TStructure.t.truncLEι d).app E.obj))
  have hι : (DerivedCategory.TStructure.t.truncLTι (d + 1)).app E.obj = 0 :=
    congrArg InducedCategory.Hom.hom h0
  refine (DerivedCategory.TStructure.t.isGE_iff_orthogonal d (d + 1) rfl _).2 fun W g hW ↦ ?_
  have := hW
  rw [← DerivedCategory.TStructure.t.liftTruncLT_ι g d (d + 1) rfl, hι, comp_zero]

end Degrees

/-! ### Tensoring on `D_QCoh` -/

section Tensor

variable {Z : Scheme.{u}}

/-- The functor `- ⊗ᴸ T` on `D_QCoh(𝒪_Z)` is tensoring on the right with `T` in the monoidal
category `D_QCoh(𝒪_Z)`. -/
def tensorRightIsoQuasiCoherentDerivedTensor (T : quasiCoherentDerivedCategory Z) :
    (quasiCoherentDerivedTensor Z).flip.obj T ≅ MonoidalCategory.tensorRight T :=
  ((flipFunctor _ _ _).mapIso (quasiCoherentDerivedTensorIsoCurriedTensor Z)).app T

/-- Tensoring on the right with an object of `D_QCoh(𝒪_Z)` preserves zero morphisms. -/
instance preservesZeroMorphisms_tensorRight (T : quasiCoherentDerivedCategory Z) :
    (MonoidalCategory.tensorRight T).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (tensorRightIsoQuasiCoherentDerivedTensor T)

/-- Tensoring on the left with an object of `D_QCoh(𝒪_Z)` carries distinguished triangles to
distinguished triangles. -/
theorem exists_distTriang_whiskerLeft (T : quasiCoherentDerivedCategory Z)
    (Tr : Triangle (quasiCoherentDerivedCategory Z)) (hTr : Tr ∈ distTriang _) :
    ∃ w : T ⊗ Tr.obj₃ ⟶ (T ⊗ Tr.obj₁)⟦(1 : ℤ)⟧,
      Triangle.mk (T ◁ Tr.mor₁) (T ◁ Tr.mor₂) w ∈ distTriang _ := by
  let e := tensorRightIsoQuasiCoherentDerivedTensor T ≪≫
    (BraidedCategory.tensorLeftIsoTensorRight T).symm
  let : (MonoidalCategory.tensorLeft T).CommShift ℤ := Functor.CommShift.ofIso e ℤ
  have := Functor.CommShift.ofIso_compatibility e ℤ
  have : (MonoidalCategory.tensorLeft T).IsTriangulated := Functor.isTriangulated_of_iso e
  exact ⟨_, (MonoidalCategory.tensorLeft T).map_distinguished Tr hTr⟩

end Tensor

/-! ### Approximation by perfect objects in `D_QCoh` -/

section Approximation

variable {Z : Scheme.{u}} [CompactSpace Z] [QuasiSeparatedSpace Z]

/-- **A pseudo-coherent object `Q` of `D_QCoh(𝒪_Z)` is approximated by perfect ones**: for every `N`
there is a distinguished triangle `Q' ⟶ Q ⟶ C ⟶ Q'[1]` in `D_QCoh(𝒪_Z)` such that `Q'` has a dual
and `C` is concentrated in degrees `≤ -N`.  See also [Stacks, Tag 08ES]. -/
theorem exists_approximation_of_isPseudoCoherent (Q : quasiCoherentDerivedCategory Z)
    (hQ : RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace) Q.obj) (N : ℤ) :
    ∃ (Q' Q'' C : quasiCoherentDerivedCategory Z) (_ : ExactPairing Q' Q'') (u : Q' ⟶ Q)
      (v : Q ⟶ C) (w : C ⟶ Q'⟦(1 : ℤ)⟧), Triangle.mk u v w ∈ distTriang _ ∧
        QuasiCoherentIsLE (-N) C := by
  obtain ⟨r, hr⟩ := (PerfectApproximation.hasApproximationByPerfectComplexes_iff_locallySmall Z).1
    (PerfectApproximation.hasApproximationByPerfectComplexes Z) Set.univ isClosed_univ
    (by rw [Set.compl_univ]; exact IsRetrocompact.empty)
  obtain ⟨K, hK, ⟨e⟩⟩ := hQ
  obtain ⟨P, hP, -, α, hα⟩ := hr Q.obj (-N + 1) Q.property ⟨K, hK (-N + 1 - r), ⟨e⟩⟩
    (fun i x _ hx ↦ absurd (Set.mem_univ x) hx)
  let Q' : quasiCoherentDerivedCategory Z :=
    ⟨P, fun i ↦ isQuasicoherentDerived_of_isPseudoCoherent.{u, u} Z P
      (((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace
        (X := Z.toRingedSpace) P).1 hP).isPseudoCoherent) i⟩
  let u : Q' ⟶ Q := ObjectProperty.homMk α
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle u
  refine ⟨Q', perfectDual Q' hP, C, exactPairingPerfectDual Q' hP,
    u, v, w, hT, ?_⟩
  have hT' := (ObjectProperty.ι _).map_distinguished _ hT
  have hz := (DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃ _ hT' (-N + 1)).1 hα
  refine (DerivedCategory.isLE_iff _ (-N)).2 fun i hi ↦ hz i (Int.add_one_le_of_lt hi)

end Approximation

/-! ### The map `Lf^*J ⊗ᴸ a(K) ⟶ a(J ⊗ᴸ K)` -/

section Comparison

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X]
  [QuasiSeparatedSpace Y] [IsNoetherian Y] [IsProper f]

/-- **The map `Lf^*J ⊗ᴸ a(K) ⟶ a(J ⊗ᴸ K)` is invertible for `f : X ⟶ Y` proper with `Y`
Noetherian**, if `K` is concentrated in degrees `≥ b` and `J ⊗ᴸ -` carries objects concentrated in
degrees `≥ m` to objects concentrated in degrees `≥ m + a`, for every `m`.  See also
[Stacks, Tags 0A9S and 0AA8]. -/
theorem isIso_comparisonMap_of_isGE (J K : quasiCoherentDerivedCategory Y) (a b : ℤ)
    (hJ : ∀ (m : ℤ) (E : quasiCoherentDerivedCategory Y), QuasiCoherentIsGE m E →
      QuasiCoherentIsGE (m + a) (J ⊗ E))
    (hK : QuasiCoherentIsGE b K) :
    IsIso ((quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).comparisonMap
      (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        J K) := by
  let adj := quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
  let adj₂ := twistedInverseImageAdjunction f
    (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
  obtain ⟨ι, E, hEc, hE⟩ := QcqsGeneration.isCompactlyGenerated_quasiCoherentDerivedCategory X
  refine hE.isIso_of_bijective_comp _ fun P hP ↦ ?_
  obtain ⟨E', n, e, ⟨i⟩⟩ := hP
  have hPc : IsCompactObject.{u} P :=
    isCompactObject_of_iso e (isCompactObject_shift (hEc i) n)
  have hPp := isPerfect_of_isCompactObject P hPc
  let := exactPairingPerfectDual P hPp
  rw [adj.bijective_comp_comparisonMap_iff adj₂ P (perfectDual P hPp) J K]
  refine Adjunction.bijective_comp_tensorRightDiagonal_of_approximation
    (adj.dualTestAdjunction adj₂ P (perfectDual P hPp)) QuasiCoherentIsLE QuasiCoherentIsGE
    quasiCoherentIsLE_shift quasiCoherentIsLE_tensor quasiCoherentIsLE_unit quasiCoherentIsGE_shift
    hom_eq_zero_of_quasiCoherentIsLE_of_quasiCoherentIsGE quasiCoherentIsGE_of_forall_hom_eq_zero
    exists_distTriang_whiskerLeft
    (exists_approximation_of_isPseudoCoherent _ ?_) J K a b hJ hK
  exact
    DCAG.AlgebraicGeometry.ProperSupportCoherent.isPseudoCoherent_derivedPushforward_of_isProper
      f P.obj
      (((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace
        (X := X.toRingedSpace) P.obj).1 hPp).isPseudoCoherent)

end Comparison

end DCAG.Duality

end
