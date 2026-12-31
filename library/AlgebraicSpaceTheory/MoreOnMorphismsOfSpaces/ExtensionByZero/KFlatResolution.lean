/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/ExtensionByZeroKFlatResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ExtensionByZero.DerivedAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.Sheaf.FreeSigmaYonedaFlat
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# K-flat resolutions and extension by zero

## Main results

* `exists_quasiIso_isKFlat_extensionByZero`: for an étale morphism `u : U ⟶ W` of algebraic spaces,
  each complex of `𝒪_U`-modules has a K-flat resolution whose extension by zero is K-flat.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DJ, 06YF
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
attribute [local instance] DCAG.SheafOfModules.KFlatResolution.hasTotal
attribute [local instance 2000] abelianSmallEtaleModules

variable {U W : AlgebraicSpaces B S hS} (u : U ⟶ W) (hu : IsEtale B S hS u.hom)

/-- The flat `𝒪_U`-modules whose extension by zero along `u` is flat. -/
def IsFlatAndExtensionByZeroFlat :
    ObjectProperty (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U)) := fun F ↦
  AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u} (O := (smallEtaleRingedTopos B S hS U).O)
      F ∧
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS W).O) ((etaleExtensionByZero B S hS u hu).obj F)

/-- A module isomorphic to a flat module is flat. -/
private theorem isFlat_of_iso {V : AlgebraicSpaces B S hS}
    {M N : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS V)} (e : M ≅ N)
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS V).O) M) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS V).O) N :=
  DCAG.SheafOfModules.FlatRetract.isFlat_of_iso.{u, u + 1, u} _ e hM

/-- Each `𝒪_U`-module is a quotient of a flat module whose extension by zero is flat. -/
theorem exists_epi_isFlatAndExtensionByZeroFlat
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U)) :
    ∃ (Y : _) (_ : IsFlatAndExtensionByZeroFlat u hu Y) (p : Y ⟶ F), Epi p := by
  obtain ⟨ι, V, p, hp⟩ :=
    DCAG.SheafOfModules.SigmaYoneda.exists_epi_freeSigmaYoneda
      (ringedToposStructureRingSheaf B S hS U) F
  refine ⟨_, ⟨DCAG.SheafOfModules.SigmaYoneda.isFlat_freeSigmaYoneda _ V, ?_⟩, p, hp⟩
  exact isFlat_of_iso
    (DCAG.SheafOfModules.SigmaYoneda.leftAdjointObjFreeSigmaYonedaIso _
      (etaleModuleLowerShriekAdjunction B S hS u hu) V).symm
    (DCAG.SheafOfModules.SigmaYoneda.isFlat_freeSigmaYoneda _ _)

/-- Extension by zero along an étale morphism preserves colimits. -/
instance preservesColimitsOfSize_etaleExtensionByZero :
    PreservesColimitsOfSize.{0, 0} (etaleExtensionByZero B S hS u hu) :=
  (etaleModuleLowerShriekAdjunction B S hS u hu).leftAdjoint_preservesColimits

/-- The zero module is flat with flat extension by zero. -/
theorem containsZero_isFlatAndExtensionByZeroFlat :
    (IsFlatAndExtensionByZeroFlat u hu).ContainsZero := by
  obtain ⟨Z, hZ, hflat⟩ :=
    (DCAG.SheafOfModules.FlatCoproduct.containsZero_isFlat_ofSize.{u, u + 1, u}
      (smallEtaleRingedTopos B S hS U).O).exists_zero
  obtain ⟨Z', hZ', hflat'⟩ :=
    (DCAG.SheafOfModules.FlatCoproduct.containsZero_isFlat_ofSize.{u, u + 1, u}
      (smallEtaleRingedTopos B S hS W).O).exists_zero
  exact ⟨⟨Z, hZ, hflat, isFlat_of_iso
    (hZ'.iso (Functor.map_isZero _ hZ)) hflat'⟩⟩

/-- If `X` and `Y` are flat with flat extension by zero, then so is `X ⊞ Y`. -/
theorem isFlatAndExtensionByZeroFlat_biprod
    (X Y : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U))
    (hX : IsFlatAndExtensionByZeroFlat u hu X) (hY : IsFlatAndExtensionByZeroFlat u hu Y) :
    IsFlatAndExtensionByZeroFlat u hu (X ⊞ Y) :=
  have := preservesBinaryBiproduct_of_preservesBinaryCoproduct
    (F := etaleExtensionByZero B S hS u hu) (X := X) (Y := Y)
  ⟨DCAG.SheafOfModules.FlatCoproduct.isFlat_biprod_ofSize _ X Y hX.1 hY.1,
    isFlat_of_iso ((etaleExtensionByZero B S hS u hu).mapBiprod X Y).symm
      (DCAG.SheafOfModules.FlatCoproduct.isFlat_biprod_ofSize.{u, u + 1, u}
        (smallEtaleRingedTopos B S hS W).O _ _ hX.2 hY.2)⟩

open DCAG.SheafOfModules.KFlatResolution in
/-- Let `K₀ ⟶ K₁ ⟶ ⋯` be complexes of flat `𝒪_U`-modules with flat extension by zero such that `Kₙ`
is zero in degrees above `n`.  Then the extension by zero of the colimit is a K-flat complex of flat
modules. -/
private theorem isKFlat_extensionByZero_colimit
    [HasColimitsOfShape ℕ (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U))]
    (D : ℕ ⥤ CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U)) ℤ)
    (hD : ∀ n, (D.obj n).IsStrictlyLE (n : ℤ))
    (hF : ∀ n i, IsFlatAndExtensionByZeroFlat u hu ((D.obj n).X i)) :
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS W) ((HomotopyCategory.quotient _ _).obj
        (((etaleExtensionByZero B S hS u hu).mapHomologicalComplex _).obj (colimit D))) := by
  let R := (smallEtaleRingedTopos B S hS W).O
  have := hasColimitsOfShape_nat.{u, u + 1, u} R
  let E := (etaleExtensionByZero B S hS u hu).mapHomologicalComplex (ComplexShape.up ℤ)
  refine ⟨CochainComplex.KFlatBifunctor.kFlat_of_isColimit _ (E.mapCocone (colimit.cocone D))
    (isColimitOfPreserves E (colimit.isColimit D)) (preservesColimitsOfShape_nat_sheafTensor_obj R)
    (acyclic_of_isColimit_nat R) fun n ↦ ?_, fun i ↦ isFlat_of_iso
      ((HomologicalComplex.eval _ _ i).mapIso (preservesColimitIso E D)).symm
      (isFlat_colimit_X R (D ⋙ E) (fun n i ↦ (hF n i).2) i)⟩
  have : CochainComplex.IsStrictlyLE (E.obj (D.obj n)) n :=
    (CochainComplex.isStrictlyLE_iff _ n).2 fun i hi ↦
      Functor.map_isZero _ ((D.obj n).isZero_of_isStrictlyLE n i hi)
  exact CochainComplex.KFlatBifunctor.kFlat_of_isStrictlyLE _ (E.obj (D.obj n)) n
    (preservesColimitsOfShape_nat_sheafTensor_obj R) (acyclic_of_isColimit_nat R)
    fun i ↦ kFlat_single_of_isFlat R _ (hF n i).2 i

open DCAG.SheafOfModules.KFlatResolution in
/-- Let `u : U ⟶ W` be an étale morphism of algebraic spaces. For each complex `N` of `𝒪_U`-modules
there is a quasi-isomorphism `K ⟶ N` such that `K` and its extension by zero along `u` are K-flat
complexes of flat modules. -/
theorem exists_quasiIso_isKFlat_extensionByZero
    (N : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U)) ℤ) :
    ∃ (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U)) ℤ)
      (g : K ⟶ N), QuasiIso g ∧
      DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
        (Y := smallEtaleRingedTopos B S hS U) ((HomotopyCategory.quotient _ _).obj K) ∧
      DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
        (Y := smallEtaleRingedTopos B S hS W) ((HomotopyCategory.quotient _ _).obj
          (((etaleExtensionByZero B S hS u hu).mapHomologicalComplex _).obj K)) := by
  let R := (smallEtaleRingedTopos B S hS U).O
  have := hasColimitsOfShape_nat.{u, u + 1, u} R
  have := hasExactColimitsOfShape_nat.{u, u + 1, u} R
  have := containsZero_isFlatAndExtensionByZeroFlat u hu
  obtain ⟨Q, q, g, hq, -, hle, hP, -, hladder⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncLE (IsFlatAndExtensionByZeroFlat u hu)
      (isFlatAndExtensionByZeroFlat_biprod u hu) (exists_epi_isFlatAndExtensionByZeroFlat u hu) N
  let D := Functor.ofSequence g
  let c := colimit.cocone D
  have hc : IsColimit c := colimit.isColimit D
  let s : Cocone D := Cocone.mk N
    (NatTrans.ofSequence (fun n ↦ q n ≫ N.ιTruncLE (n : ℤ)) (fun n ↦ by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hladder n).trans (Category.comp_id _).symm))
  let α : c.pt ⟶ N := hc.desc s
  have hα : ∀ n : ℕ, c.ι.app n ≫ α = q n ≫ N.ιTruncLE (n : ℤ) := fun n ↦ hc.fac s n
  refine ⟨colimit D, α,
    DCAG.UnboundedLeftDerivedFunctor.quasiIso_of_isColimit_of_quasiIso_truncLE q hq hc α hα,
    ⟨kFlat_colimit_of_isStrictlyLE_of_isFlat R D (fun n ↦ ⟨n, hle n⟩) (fun n i ↦ (hP n i).1),
      isFlat_colimit_X R D (fun n i ↦ (hP n i).1)⟩,
    isKFlat_extensionByZero_colimit u hu D hle hP⟩

end AlgebraicGeometry.Space
