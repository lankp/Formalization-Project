/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionIdealCorrespondence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspaceAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.Tags.StacksAttribute

/-!
# Closed immersions of algebraic spaces and quasi-coherent sheaves of ideals

## Main results

* `AlgebraicGeometry.Space.closedImmersion_quasicoherentIdeal_correspondence`: the closed subspaces
  of an algebraic space correspond to the quasi-coherent sheaves of ideals.
* `AlgebraicGeometry.Space.exists_comp_eq_iff_definingIdealSheaf_le_kernelIdealSheaf`,
  `AlgebraicGeometry.Space.exists_comp_eq_iff_modulePullback_map_comp_eq_zero`: a morphism `h`
  factors through a closed subspace with ideal `I` if and only if `I` is contained in the kernel of
  the structure map, or if and only if the map from $h^*I$ to $\mathcal{O}_Y$ is zero.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS} (h : Y ⟶ X)

/-- Under the adjunction of $h^*$ and $h_*$, the isomorphism from $h^*\mathcal{O}_X$ to
$\mathcal{O}_Y$ corresponds to the structure map from $\mathcal{O}_X$ to $h_*\mathcal{O}_Y$. -/
theorem homEquiv_modulePullbackUnitIso_hom :
    (modulePullbackAdjunction B S hS h).homEquiv _ _ (modulePullbackUnitIso B S hS h).hom =
      pushforwardStructureProjection B S hS h := by
  apply (modulePushforwardHomEquiv B S hS h _ _).injective
  refine ModuleFMap.ext B S hS (funext fun d ↦ funext fun s ↦ ?_)
  let ξ := modulePullbackHomFMap B S hS h
    (SheafOfModules.unit (structureRingSheaf B S hS X))
    (SheafOfModules.unit (structureRingSheaf B S hS Y)) (modulePullbackUnitIso B S hS h).hom
  have h1 : ξ.app d (1 : (structureRingSheaf B S hS X).obj.obj (op d.V)) =
      (1 : (structureRingSheaf B S hS Y).obj.obj (op d.U)) :=
    (modulePullbackHomFMap_app B S hS h _ _ _ d _).trans
      ((congrArg (fun z ↦ (modulePullbackUnitIso B S hS h).hom.val.app (op d.U) z)
        (modulePullbackUnitSection_eq_modulePullbackChartSection B S hS h _ d _)).trans
      (modulePullbackUnitIso_hom_val_app_modulePullbackChartSection B S hS h d))
  let r : (structureRingSheaf B S hS X).obj.obj (op d.V) := s
  let one : (SheafOfModules.unit (structureRingSheaf B S hS X)).val.obj (op d.V) :=
    (1 : (structureRingSheaf B S hS X).obj.obj (op d.V))
  have hr : r • one = s := mul_one r
  have h2 : ξ.app d s = chartDiagramPullback B S hS h d r :=
    (congrArg (ξ.app d) hr.symm).trans ((ξ.map_smul d r one).trans
      ((congrArg (fun z ↦ chartDiagramPullback B S hS h d r • z) h1).trans
        (mul_one ((chartDiagramPullback B S hS h d).hom r))))
  exact h2.trans ((moduleChartProjection_app_structureSharp B S hS h d.V _ r).trans
    (chartPullback_indexOfChartDiagram B S hS h d r)).symm

/-- A morphism `φ` of modules to $\mathcal{O}_X$ has zero pullback along `h` if and only if its
composite with the structure map from $\mathcal{O}_X$ to $h_*\mathcal{O}_Y$ is zero. -/
theorem modulePullback_map_comp_modulePullbackUnitIso_hom_eq_zero_iff
    {M : Modules.{u, u} B S hS X.1 X.2}
    (φ : M ⟶ SheafOfModules.unit (structureRingSheaf B S hS X)) :
    (modulePullback B S hS h).map φ ≫ (modulePullbackUnitIso B S hS h).hom = 0 ↔
      φ ≫ pushforwardStructureProjection B S hS h = 0 := by
  let N : Modules.{u, u} B S hS Y.1 Y.2 := SheafOfModules.unit (structureRingSheaf B S hS Y)
  let e := (modulePullbackAdjunction B S hS h).homEquiv M N
  have h0 : (modulePullbackAdjunction B S hS h).homEquiv M N 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have hn := (Adjunction.homEquiv_naturality_left (modulePullbackAdjunction B S hS h) φ
    (modulePullbackUnitIso B S hS h).hom).trans
    (congrArg (fun t ↦ φ ≫ t) (homEquiv_modulePullbackUnitIso_hom B S hS h))
  exact ⟨fun H ↦ hn.symm.trans ((congrArg e H).trans h0),
    fun H ↦ e.injective (hn.trans (H.trans h0.symm))⟩

/-- A morphism `φ` of modules to $\mathcal{O}_X$ has zero pullback along `h` if and only if the
structure map kills its values on the sections over every étale chart. -/
theorem modulePullback_map_comp_modulePullbackUnitIso_hom_eq_zero_iff_forall
    {M : Modules.{u, u} B S hS X.1 X.2}
    (φ : M ⟶ SheafOfModules.unit (structureRingSheaf B S hS X)) :
    (modulePullback B S hS h).map φ ≫ (modulePullbackUnitIso B S hS h).hom = 0 ↔
      ∀ (U : (SmallEtale B S hS X.1)ᵒᵖ) (x : M.val.obj U),
        (structureSharp B S hS h).hom.app U (φ.val.app U x) = 0 := by
  rw [modulePullback_map_comp_modulePullbackUnitIso_hom_eq_zero_iff]
  exact ⟨fun H U x ↦
    (congrArg (fun m : M ⟶ structureSheafPushforward B S hS h ↦ m.val.app U x) H).trans rfl,
    fun H ↦ by ext U x; exact H U x⟩

variable (X : AlgebraicSpaces B S hS)

/-- A morphism to `X` factors through a closed subspace if and only if the ideal sheaf of the
subspace is contained in the kernel of the structure map of the morphism. -/
theorem exists_comp_eq_iff_definingIdealSheaf_le_kernelIdealSheaf
    (Z : ClosedSubspaces B S hS X.1) {Y : AlgebraicSpaces B S hS} (h : Y ⟶ X) :
    (∃ g : Y ⟶ (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS),
        g ≫ ObjectProperty.homMk Z.1.ι = h) ↔
      definingIdealSheaf B S hS X Z ≤ kernelIdealSheaf B S hS h := by
  refine ⟨fun ⟨g, hg⟩ ↦ definingIdealSheaf_le_kernelIdealSheaf_of_comp_eq B S hS h Z g hg,
    fun hle ↦ (exists_comp_eq_iff_forall_isAffine_definingIdealAt_le B S hS X Y Z h).2 ?_⟩
  intro U _ a k y hy s hs
  rw [← definingIdealSheaf_obj] at hs
  exact kernelIdealSheaf_le_ker_of_lift B S hS h U k y hy (hle _ hs)

/-- A morphism `h : Y ⟶ X` factors through a closed subspace with ideal sheaf `I` if and only if the
map from $h^*I$ to $\mathcal{O}_Y$ is zero. -/
theorem exists_comp_eq_iff_modulePullback_map_comp_eq_zero
    (Z : ClosedSubspaces B S hS X.1) {Y : AlgebraicSpaces B S hS} (h : Y ⟶ X) :
    (∃ g : Y ⟶ (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS),
        g ≫ ObjectProperty.homMk Z.1.ι = h) ↔
      (modulePullback B S hS h).map (definingIdealSheaf B S hS X Z).ι ≫
        (modulePullbackUnitIso B S hS h).hom = 0 := by
  refine (exists_comp_eq_iff_definingIdealSheaf_le_kernelIdealSheaf B S hS X Z h).trans
    (Iff.trans ?_ (modulePullback_map_comp_modulePullbackUnitIso_hom_eq_zero_iff_forall B S hS h
      (M := (definingIdealSheaf B S hS X Z).toSheafOfModules)
      (definingIdealSheaf B S hS X Z).ι).symm)
  exact ⟨fun hle U x ↦ hle U x.2, fun H U s hs ↦ H U ⟨s, hs⟩⟩

/-- Let `X` be an algebraic space over `S`.

1. For a closed immersion $i \colon Z \to X$, the direct image $i_*\mathcal{O}_Z$ is quasi-coherent,
  the map from $\mathcal{O}_X$ to $i_*\mathcal{O}_Z$ is surjective, and its kernel is a
  quasi-coherent sheaf of ideals.
2. Sending a closed subspace to this kernel is an inclusion-reversing bijection from the closed
  subspaces of `X` to the quasi-coherent sheaves of ideals.
3. A morphism $h \colon Y \to X$ factors through the closed subspace with ideal sheaf `I` if and
  only if the map from $h^*I$ to $\mathcal{O}_Y$ is zero. -/
@[stacks 03MB]
theorem closedImmersion_quasicoherentIdeal_correspondence :
    (∀ {Z : AlgebraicSpaces B S hS} (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
      (structureSheafPushforward B S hS i).IsQuasicoherentOnSite ∧
        Sheaf.IsLocallySurjective (structureSharp B S hS i) ∧
        Epi (pushforwardStructureProjection B S hS i) ∧
        (SheafOfModules.Submodule.ker
          (pushforwardStructureProjection B S hS i)).toSheafOfModules.IsQuasicoherentOnSite) ∧
    (∀ Z : ClosedSubspaces B S hS X.1,
      definingIdealSheaf B S hS X Z = SheafOfModules.Submodule.ker
        (pushforwardStructureProjection B S hS (ObjectProperty.homMk Z.1.ι :
          (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X))) ∧
    Set.BijOn (definingIdealSheaf B S hS X) Set.univ
      {I | I.toSheafOfModules.IsQuasicoherentOnSite} ∧
    (∀ Z W : ClosedSubspaces B S hS X.1,
      Z ≤ W ↔ definingIdealSheaf B S hS X W ≤ definingIdealSheaf B S hS X Z) ∧
    ∀ (Z : ClosedSubspaces B S hS X.1) {Y : AlgebraicSpaces B S hS} (h : Y ⟶ X),
      (∃ g : Y ⟶ (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS),
          g ≫ ObjectProperty.homMk Z.1.ι = h) ↔
        (modulePullback B S hS h).map (definingIdealSheaf B S hS X Z).ι ≫
          (modulePullbackUnitIso B S hS h).hom = 0 := by
  refine ⟨fun i hi ↦ ⟨isQuasicoherentOnSite_structureSheafPushforward B S hS i hi,
      isLocallySurjective_structureSharp B S hS i hi,
      epi_pushforwardStructureProjection B S hS i hi,
      ?_⟩, fun Z ↦ (ker_pushforwardStructureProjection B S hS _).symm,
    ⟨fun Z _ ↦ isQuasicoherentOnSite_definingIdealSheaf B S hS X Z,
      fun Z _ W _ hZW ↦ definingIdealSheaf_injective B S hS X hZW,
      fun I hI ↦ (exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS X I hI).imp
        fun Z hZ ↦ ⟨Set.mem_univ Z, hZ⟩⟩,
    fun Z W ↦ ⟨fun hZW ↦ definingIdealSheaf_antitone B S hS X Z W (Subtype.coe_le_coe.2 hZW),
      fun hle ↦ Subtype.coe_le_coe.1 (le_of_definingIdealSheaf_le B S hS X Z W hle)⟩,
    fun Z _ h ↦ exists_comp_eq_iff_modulePullback_map_comp_eq_zero B S hS X Z h⟩
  rw [ker_pushforwardStructureProjection]
  exact isQuasicoherentOnSite_kernelIdealSheaf B S hS i
    (isQuasiCompact_of_isClosedImmersion' B S hS hi)

end AlgebraicGeometry.Space
