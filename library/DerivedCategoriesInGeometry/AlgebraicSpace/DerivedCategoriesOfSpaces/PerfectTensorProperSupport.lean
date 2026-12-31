/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectTensorProperSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTensorInstances
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModuleShriekSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StrictlyPerfectTensorCoherent
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexBoundedBelow
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.PseudoCoherent.StrictlyPerfectApproximations
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernelsOfSize
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorMixed
public import SchemeTheory.Descent.LocalProperties.Regular

/-!
# Proper support of the cohomology of a tensor product

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `E` a perfect object of `D(𝒪_X)` and `𝒢^•` a
bounded complex of `𝒪_X`-modules. The support of `Hⁱ(E ⊗^L 𝒢^•)` lies in the union of the supports
of the `𝒢ⁿ`; it is proper over `Y` if those are, for coherent `𝒢ⁿ` on a locally Noetherian `X`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The pullback of a coherent module `𝓕` along `j : W ⟶ X` is zero exactly when no point of `W`
maps into the support of `𝓕`. -/
theorem isZero_modulePullback_iff_forall_notMem_supportOfSheaf {W : AlgebraicSpaces B S hS}
    (j : W ⟶ X) {M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)}
    (hM : IsCoherent B S hS X.1 X.2 M) :
    IsZero ((modulePullback B S hS j).obj M) ↔ ∀ w, pointsMap B S hS W.1 j.hom w ∉
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) := by
  have := hM.toIsCoherentOnSite
  rw [← supportOfSheaf_eq_empty_iff_isZero B S hS W, supportOfSheaf_modulePullback_eq B S hS j M
    hM.toIsQuasicoherentOnSite (isFiniteTypeOnSite_of_isCoherentOnSite B S hS X M),
    Set.eq_empty_iff_forall_notMem]
  exact Iff.rfl

/-- For an étale `j : W ⟶ X`, `Lj^*(E ⊗^L 𝒢^•) = 0` if the terms of `𝒢^•` pull back to zero. -/
theorem isZero_smallEtaleDerivedModulePullback_tensor {W : AlgebraicSpaces B S hS} (j : W ⟶ X)
    (hj : IsEtale B S hS j.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hG : ∀ n, IsZero ((modulePullback B S hS j).obj (G.X n))) :
    IsZero ((smallEtaleDerivedModulePullback B S hS j).obj
      (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))) := by
  have hQ : IsZero ((smallEtaleDerivedModulePullback B S hS j).obj (DerivedCategory.Q.obj G)) := by
    refine IsZero.of_iso ?_ (smallEtaleDerivedModulePullbackObjQIsoOfIsEtale j hj G)
    refine DerivedCategory.Q.map_isZero ?_
    refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
    exact (hG n).eq_of_src _ _
  let := (smallEtaleDerivedTensorProduct B S hS W).commShift_right
    ((smallEtaleDerivedModulePullback B S hS j).obj E)
  have := (smallEtaleDerivedTensorProduct B S hS W).exact_right
    ((smallEtaleDerivedModulePullback B S hS j).obj E)
  exact (Functor.map_isZero ((smallEtaleDerivedTensorProduct B S hS W).tensor.obj
    ((smallEtaleDerivedModulePullback B S hS j).obj E)) hQ).of_iso
      ((smallEtaleDerivedPullbackTensorIso j).app (E, DerivedCategory.Q.obj G))

/-- **The support of `Hⁱ(E ⊗^L 𝒢^•)` lies in the union of the supports of the `𝒢ⁿ`.** -/
theorem supportOfSheaf_homology_tensor_subset
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (hG : ∀ n, IsCoherent B S hS X.1 X.2 (G.X n))
    (i : ℤ) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
          (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)))) ⊆
      ⋃ n ∈ hGb.toFinset, supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj (G.X n)) := by
  set M := ((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)
  set T := ⋃ n ∈ hGb.toFinset, supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj (G.X n))
  have hTcl : IsClosed T := by
    refine hGb.toFinset.finite_toSet.isClosed_biUnion fun n _ ↦ ?_
    have := (hG n).toIsCoherentOnSite
    exact @isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2 (G.X n)
      (isFiniteTypeOnSite_of_isCoherentOnSite B S hS X (G.X n))
  obtain ⟨V, hV, hrange⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS X.2 Tᶜ hTcl.isOpen_compl
  let W : AlgebraicSpaces B S hS := ⟨V.toFunctor, hV.1⟩
  let j : W ⟶ X := ObjectProperty.homMk V.ι
  have hj : IsEtale B S hS j.hom := isEtale_ι_of_isOpenSubspace hV
  have := modulePullback_additive j
  have hGW : ∀ n, IsZero ((modulePullback B S hS j).obj (G.X n)) := fun n ↦ by
    by_cases hn : IsZero (G.X n)
    · exact (modulePullback B S hS j).map_isZero hn
    · refine (isZero_modulePullback_iff_forall_notMem_supportOfSheaf j (hG n)).2 fun w hw ↦ ?_
      have hwT : pointsMap B S hS W.1 j.hom w ∈ Tᶜ := by
        rw [← hrange]
        exact ⟨w, rfl⟩
      exact hwT (Set.mem_biUnion (hGb.mem_toFinset.2 hn) hw)
  have hHW : IsZero ((modulePullback B S hS j).obj
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj M)) :=
    ((DerivedCategory.homologyFunctor _ i).map_isZero
      (isZero_smallEtaleDerivedModulePullback_tensor j hj E G hGW)).of_iso
      (smallEtaleDerivedModulePullbackHomologyIsoOfIsEtale j hj M i).symm
  have hcoh := derivedCategoryB_isCoherent_tensor_of_isPerfect hN E hE G hGb hG i
  intro x hx
  by_contra hxT
  obtain ⟨w, rfl⟩ : x ∈ Set.range (pointsMap B S hS V.toFunctor V.ι) := by rwa [hrange]
  exact (isZero_modulePullback_iff_forall_notMem_supportOfSheaf j hcoh).1 hHW w hx

/-- **The cohomology sheaves of `E ⊗^L 𝒢^•` have support proper over `Y`** when the terms of
`𝒢^•` do, on a locally Noetherian algebraic space, for `E` perfect and `𝒢^•` a bounded complex
of coherent modules. -/
theorem hasProperSupport_homology_tensor
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (f : X ⟶ Y) (hft : IsLocallyOfFiniteType B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (hG : ∀ n, IsCoherent B S hS X.1 X.2 (G.X n))
    (hsupp : ∀ n, HasProperSupport B S hS X.2 Y.2 f.hom hft
      ((SheafOfModules.toSheaf _).obj (G.X n))) (i : ℤ) :
    HasProperSupport B S hS X.2 Y.2 f.hom hft ((SheafOfModules.toSheaf _).obj
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS X.1 X.2) i).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)))) := by
  have hcoh := derivedCategoryB_isCoherent_tensor_of_isPerfect hN E hE G hGb hG i
  have hcl := @isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2 _
    (@isFiniteTypeOnSite_of_isCoherentOnSite B S hS X _ hcoh.toIsCoherentOnSite)
  let ι := {n : ℤ // n ∈ hGb.toFinset}
  let T : ι → Set (points B S hS X.1) := fun n ↦
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj (G.X n.1))
  have hT : ∀ n, IsClosed (T n) := fun n ↦ (hsupp n.1).1
  refine ⟨hcl, isProperOver_of_subset B S hS X.2 Y.2 f.hom hft _ _ hcl
    (isClosed_iUnion_of_finite hT) ?_
    (isProperOver_iUnion B S hS X.2 Y.2 f.hom hft T hT fun n ↦ (hsupp n.1).2)⟩
  intro x hx
  obtain ⟨n, hn, hxn⟩ :=
    Set.mem_iUnion₂.1 (supportOfSheaf_homology_tensor_subset hN E hE G hGb hG i hx)
  exact Set.mem_iUnion.2 ⟨⟨n, hn⟩, hxn⟩

end AlgebraicGeometry.Space

end
