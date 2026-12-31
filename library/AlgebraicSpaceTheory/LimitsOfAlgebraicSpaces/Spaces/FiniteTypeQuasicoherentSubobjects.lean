/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelianEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeFromGlobalGenerators
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
import Preliminaries.Categories.SubobjectColimit

/-!
# The submodules of finite type of a quasi-coherent module

## Main definitions

* `AlgebraicGeometry.Space.FiniteTypeQuasicoherentSubobject`: the category of the quasi-coherent
  submodules of finite type of a module.
* `AlgebraicGeometry.Space.finiteTypeQuasicoherentSubobjectCocone`: the module as a cocone over
  them.

## Main results

* `AlgebraicGeometry.Space.isFiltered_finiteTypeQuasicoherentSubobject`: they are directed, if the
  module is quasi-coherent.
* `AlgebraicGeometry.Space.nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone`: the module
  is their colimit, if it is a colimit of modules of finite presentation.

## References

* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space

section Epi

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ Z : C, HasWeakSheafify (J.over Z) AddCommGrpCat.{u}]
  [∀ Z : C, (J.over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A zero module is of finite type. -/
private theorem isFiniteType_of_isZero {M : SheafOfModules.{u} R} (hM : IsZero M) :
    M.IsFiniteType :=
  ⟨⟨{ I := C
      X := id
      coversTop := fun _ ↦ GrothendieckTopology.covering_of_eq_top J (by simp)
      generators := fun Z ↦
        { I := PEmpty.{u + 1}
          s := fun i ↦ i.elim
          epi := ⟨fun g h _ ↦ (SheafOfModules.isZero_over hM Z).eq_of_src g h⟩ } },
    ⟨fun _ ↦ ⟨by infer_instance⟩⟩⟩⟩

end Epi

section Biprod

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{u}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{u}]
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The restriction to an object of the site preserves binary products of modules. -/
private theorem overFunctor_preservesLimit_pair {M N : SheafOfModules.{u} R} (U : C) :
    PreservesLimit (pair M N) (SheafOfModules.overFunctor R U) := by
  refine ⟨fun {c} hc ↦ ?_⟩
  let E := SheafOfModules.overFunctor R U
  let c' := E.mapCone c
  have hforget : IsLimit ((SheafOfModules.forget (R.over U)).mapCone c') := by
    apply PresheafOfModules.evaluationJointlyReflectsLimits
    intro V
    let V' : Cᵒᵖ := Opposite.op ((Over.forget U).obj V.unop)
    have h := isLimitOfPreserves (SheafOfModules.evaluation R V') hc
    have h' := isLimitOfPreserves
      (ModuleCat.restrictScalars (RingHom.id ((R.obj).obj V'))) h
    change IsLimit ((ModuleCat.restrictScalars (RingHom.id ((R.obj).obj V'))).mapCone
      ((SheafOfModules.evaluation R V').mapCone c))
    exact h'
  exact ⟨isLimitOfReflects (SheafOfModules.forget (R.over U)) hforget⟩

/-- Finitely many generating sections of `M` and of `N` over two objects give finitely many of
`M ⊞ N` over each object that maps to both. -/
private theorem exists_isFiniteType_generatingSections_biprod {M N : SheafOfModules.{u} R}
    [HasBinaryBiproduct M N] {X Y Z : C} (f : Z ⟶ X) (g : Z ⟶ Y)
    (σ : (M.over X).GeneratingSections) (τ : (N.over Y).GeneratingSections)
    [hσ : σ.IsFiniteType] [hτ : τ.IsFiniteType] :
    ∃ ρ : ((M ⊞ N).over Z).GeneratingSections, ρ.IsFiniteType := by
  let σ' := DCAG.SheafOfModules.generatingSectionsOverMap M f σ
  let τ' := DCAG.SheafOfModules.generatingSectionsOverMap N g τ
  have : Finite σ'.I := inferInstanceAs (Finite σ.I)
  have : Finite τ'.I := inferInstanceAs (Finite τ.I)
  have : ∀ J : Type u, HasColimitsOfShape (Discrete J) (PresheafOfModules.{u} (R.over Z).obj) :=
    fun J ↦ PresheafOfModules.hasColimitsOfShape _ _
  have : HasColimitsOfSize.{u, u} (SheafOfModules.{u} (R.over Z)) := inferInstance
  have : HasCoproducts.{u} (SheafOfModules.{u} (R.over Z)) :=
    fun J ↦ HasColimitsOfSize.has_colimits_of_shape (Discrete J)
  have : HasFiniteCoproducts (SheafOfModules.{u} (R.over Z)) :=
    hasFiniteCoproducts_of_hasCoproducts _
  let E := SheafOfModules.overFunctor R Z
  have : E.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have : PreservesLimit (pair M N) E := overFunctor_preservesLimit_pair Z
  have : PreservesBinaryBiproduct M N E := preservesBinaryBiproduct_of_preservesBinaryProduct E
  let p : SheafOfModules.free (R := R.over Z) (σ'.I ⊕ τ'.I) ⟶ (M ⊞ N).over Z :=
    (SheafOfModules.freeSumIso (R := R.over Z) σ'.I τ'.I).inv ≫
      (biprod.isoCoprod _ _).inv ≫ biprod.map σ'.π τ'.π ≫ (E.mapBiprod M N).inv
  have hp : Epi p := inferInstance
  exact ⟨{ I := σ'.I ⊕ τ'.I
           s := ((M ⊞ N).over Z).freeHomEquiv p
           epi := by rwa [((M ⊞ N).over Z).freeHomEquiv.symm_apply_apply] },
    ⟨(inferInstance : Finite (σ'.I ⊕ τ'.I))⟩⟩

/-- The direct sum of two modules of finite type is of finite type. -/
private theorem isFiniteType_biprod {M N : SheafOfModules.{u} R} [HasBinaryBiproduct M N]
    [M.IsFiniteType] [N.IsFiniteType] : (M ⊞ N).IsFiniteType := by
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData N
  let I := Σ Z : C, Σ i : p.I, Σ j : q.I, (Z ⟶ p.X i) × (Z ⟶ q.X j)
  have hW : J.CoversTop fun a : I ↦ a.1 := by
    intro Z
    refine J.superset_covering ?_ (J.intersection_covering (p.coversTop Z) (q.coversTop Z))
    rintro T f ⟨hfM, hfN⟩
    obtain ⟨i, ⟨fM⟩⟩ := (Sieve.mem_ofObjects_iff p.X f).mp hfM
    obtain ⟨j, ⟨fN⟩⟩ := (Sieve.mem_ofObjects_iff q.X f).mp hfN
    exact (Sieve.mem_ofObjects_iff _ _).mpr ⟨⟨T, i, j, fM, fN⟩, ⟨𝟙 T⟩⟩
  have hgen (a : I) : ∃ ρ : ((M ⊞ N).over a.1).GeneratingSections, ρ.IsFiniteType :=
    have := hp.isFiniteType a.2.1
    have := hq.isFiniteType a.2.2.1
    exists_isFiniteType_generatingSections_biprod a.2.2.2.1 a.2.2.2.2
      (p.generators a.2.1) (q.generators a.2.2.1)
  choose ρ hρ using hgen
  exact ⟨⟨{ I := I, X := fun a ↦ a.1, coversTop := hW, generators := ρ }, ⟨hρ⟩⟩⟩

end Biprod

section Subobjects

variable {C : Type v} [Category.{w} C] [Abelian C] [IsGrothendieckAbelian.{u} C]

/-- If `F` is the colimit of a diagram, then it is the supremum of the images of the objects. -/
theorem iSup_imageSubobject_eq_top_of_isColimit {I : Type u} [SmallCategory I]
    {D : I ⥤ C} {F : C} (φ : D ⟶ (Functor.const I).obj F)
    (hc : IsColimit (Cocone.mk F φ)) :
    (⨆ i, imageSubobject (φ.app i)) = ⊤ :=
  Subobject.eq_top_of_forall_imageSubobject_comp_le hc (𝟙 F) _ fun j ↦
    (congrArg (fun f : D.obj j ⟶ F ↦ imageSubobject f)
      (Category.comp_id (Y := F) (φ.app j))).trans_le (le_iSup (fun i ↦ imageSubobject (φ.app i)) j)

/-- A filtered family of subobjects with supremum `F` in a Grothendieck abelian category has
colimit `F`. -/
noncomputable def isColimitSubobjectCoconeOfISupEqTop {F : C}
    (P : ObjectProperty (Subobject F)) [IsFiltered P.FullSubcategory]
    (h : (⨆ G : P.FullSubcategory, G.obj) = (⊤ : Subobject F)) :
    IsColimit (Cocone.mk F
      (show (P.ι ⋙ Subobject.underlying) ⟶ (Functor.const P.FullSubcategory).obj F from
        { app := fun G ↦ G.obj.arrow
          naturality := by
            intro G H f
            change Subobject.underlying.map f.hom ≫ H.obj.arrow = G.obj.arrow ≫ 𝟙 F
            rw [Category.comp_id]
            exact Subobject.underlying_arrow f.hom })) := by
  let D : P.FullSubcategory ⥤ MonoOver F := P.ι ⋙ Subobject.representative
  let c : Cocone (D ⋙ MonoOver.forget F) :=
    Cocone.mk (Over.mk (𝟙 F))
      { app := fun G ↦ Over.homMk G.obj.arrow
        naturality := by
          intro G H f
          apply Over.OverMorphism.ext
          change Subobject.underlying.map f.hom ≫ H.obj.arrow = G.obj.arrow ≫ 𝟙 F
          simp }
  have : ObjectProperty.Small.{u} P := inferInstance
  let e := equivSmallModel.{u} P.FullSubcategory
  have : IsFiltered (SmallModel.{u} P.FullSubcategory) := IsFiltered.of_equivalence e
  have hs : (⨆ i, (e.inverse.obj i).obj) = (⊤ : Subobject F) := by
    rw [← h]
    refine le_antisymm (iSup_le fun i ↦ le_iSup _ (e.inverse.obj i)) (iSup_le fun G ↦ ?_)
    have hle : G.obj ≤ (e.inverse.obj (e.functor.obj G)).obj :=
      leOfHom ((e.unitIso.app G).hom.hom)
    exact hle.trans (le_iSup (fun i : SmallModel.{u} P.FullSubcategory ↦
      (e.inverse.obj i).obj) (e.functor.obj G))
  have : Mono (c.whisker e.inverse).pt.hom := by
    change Mono (𝟙 F)
    infer_instance
  have hc := IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup
    (e.inverse ⋙ D) (c.whisker e.inverse) (by
      change Subobject.mk (𝟙 F) = ⨆ i, Subobject.mk (e.inverse.obj i).obj.arrow
      simpa only [Subobject.mk_eq_top_of_isIso, Subobject.mk_arrow] using hs.symm)
  exact IsColimit.ofWhiskerEquivalence e.symm hc

end Subobjects

section Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- If quasi-coherent modules are closed under kernels and cokernels, then the image of a morphism
of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherentOnSite_imageSubobject {M N : Modules.{u, u} B S hS X hX}
    (hker : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X hX).O))).IsClosedUnderKernels)
    (hcoker : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X hX).O))).IsClosedUnderCokernels)
    (f : M ⟶ N) (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (Subobject.underlying.obj (imageSubobject f)).IsQuasicoherentOnSite := by
  have := hker
  have := hcoker
  have hcok : (cokernel f).IsQuasicoherentOnSite := ObjectProperty.prop_cokernel _ f hM hN
  have hk : (kernel (cokernel.π f)).IsQuasicoherentOnSite :=
    ObjectProperty.prop_kernel _ (cokernel.π f) hN hcok
  exact ObjectProperty.prop_of_iso _
    ((Abelian.imageIsoImage f).trans (imageSubobjectIso f).symm) hk

/-- The image of a module of finite type is of finite type. -/
private theorem isFiniteType_imageSubobject {M N : Modules.{u, u} B S hS X hX} (f : M ⟶ N)
    (hM : M.IsFiniteType) :
    (Subobject.underlying.obj (imageSubobject f)).IsFiniteType :=
  DCAG.SheafOfModules.isFiniteType_of_epi
    (R := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)
    (factorThruImageSubobject f) hM

/-- The property of a submodule to be quasi-coherent and of finite type. -/
def finiteTypeQuasicoherentSubobjectProperty (F : Modules.{u, u} B S hS X hX) :
    ObjectProperty (Subobject F) :=
  fun G ↦ SheafOfModules.IsQuasicoherentOnSite (G : Modules.{u, u} B S hS X hX) ∧
    SheafOfModules.IsFiniteType (G : Modules.{u, u} B S hS X hX)

/-- The image of a morphism from a quasi-coherent module of finite type to a quasi-coherent module
is quasi-coherent of finite type. -/
theorem finiteTypeQuasicoherentSubobjectProperty_imageSubobject
    {M F : Modules.{u, u} B S hS X hX} (f : M ⟶ F) (hM : M.IsQuasicoherentOnSite)
    (hF : F.IsQuasicoherentOnSite) (hMf : M.IsFiniteType) :
    finiteTypeQuasicoherentSubobjectProperty B S hS X hX F (imageSubobject f) :=
  ⟨isQuasicoherentOnSite_imageSubobject B S hS X hX
      (isClosedUnderKernels_quasicoherentSheaves B S hS X hX)
      (isClosedUnderCokernels_quasicoherentSheaves B S hS X hX) f hM hF,
    isFiniteType_imageSubobject B S hS X hX f hMf⟩

/-- The category of the quasi-coherent submodules of finite type of `F`. -/
abbrev FiniteTypeQuasicoherentSubobject (F : Modules.{u, u} B S hS X hX) :=
  (finiteTypeQuasicoherentSubobjectProperty B S hS X hX F).FullSubcategory

/-- The diagram of the quasi-coherent submodules of finite type of `F`. -/
noncomputable def finiteTypeQuasicoherentSubobjectFunctor (F : Modules.{u, u} B S hS X hX) :
    FiniteTypeQuasicoherentSubobject B S hS X hX F ⥤ Modules.{u, u} B S hS X hX :=
  (finiteTypeQuasicoherentSubobjectProperty B S hS X hX F).ι ⋙ Subobject.underlying

/-- `F` as a cocone over its quasi-coherent submodules of finite type. -/
noncomputable def finiteTypeQuasicoherentSubobjectCocone (F : Modules.{u, u} B S hS X hX) :
    Cocone (finiteTypeQuasicoherentSubobjectFunctor B S hS X hX F) :=
  Cocone.mk F
    { app := fun G ↦ G.obj.arrow
      naturality := fun {_ _} f ↦ Subobject.underlying_arrow f.hom }

/-- Two quasi-coherent submodules of finite type of a quasi-coherent module are in a third one. -/
private theorem exists_le_of_finiteTypeQuasicoherentSubobjectProperty
    (F : Modules.{u, u} B S hS X hX) [hF : F.IsQuasicoherentOnSite] {G H : Subobject F}
    (hG : finiteTypeQuasicoherentSubobjectProperty B S hS X hX F G)
    (hH : finiteTypeQuasicoherentSubobjectProperty B S hS X hX F H) :
    ∃ K, finiteTypeQuasicoherentSubobjectProperty B S hS X hX F K ∧ G ≤ K ∧ H ≤ K := by
  have hsh : ∀ U : (smallEtaleRingedSite B S hS X hX).C,
      HasSheafify ((smallEtaleRingedSite B S hS X hX).J.over U) AddCommGrpCat.{u} := by
    change ∀ U : SmallEtale B S hS X,
      HasSheafify ((SmallEtale.topology B S hS X).over U) AddCommGrpCat.{u}
    infer_instance
  have := hG.2
  have := hH.2
  have hq : ((G : Modules.{u, u} B S hS X hX) ⊞
      (H : Modules.{u, u} B S hS X hX)).IsQuasicoherentOnSite :=
    SheafOfModules.IsQuasicoherentOnSite.biprod
      (fun M _ _ f h ↦ DCAG.SheafOfModules.hasGlobalPresentation_overMap M f h) hG.1 hH.1
  let f : (G : Modules.{u, u} B S hS X hX) ⊞ (H : Modules.{u, u} B S hS X hX) ⟶ F :=
    biprod.desc G.arrow H.arrow
  have hle (K : Subobject F) (ι : (K : Modules.{u, u} B S hS X hX) ⟶ _) (h : ι ≫ f = K.arrow) :
      K ≤ imageSubobject f := by
    refine Subobject.le_of_comm (ι ≫ factorThruImageSubobject f) ?_
    rw [Category.assoc, imageSubobject_arrow_comp, h]
  exact ⟨imageSubobject f, finiteTypeQuasicoherentSubobjectProperty_imageSubobject B S hS X hX f
    hq hF isFiniteType_biprod, hle G biprod.inl (by simp [f]), hle H biprod.inr (by simp [f])⟩

/-- The quasi-coherent submodules of finite type of a quasi-coherent module are directed. -/
@[stacks 0829 "directedness, on every algebraic space", sga "3 VIB 11.10" "partial"]
theorem isFiltered_finiteTypeQuasicoherentSubobject
    (F : Modules.{u, u} B S hS X hX) [F.IsQuasicoherentOnSite] :
    IsFiltered (FiniteTypeQuasicoherentSubobject B S hS X hX F) where
  cocone_objs G H := by
    obtain ⟨K, hK, hGK, hHK⟩ :=
      exists_le_of_finiteTypeQuasicoherentSubobjectProperty B S hS X hX F G.2 H.2
    exact ⟨⟨K, hK⟩, ObjectProperty.homMk (homOfLE hGK), ObjectProperty.homMk (homOfLE hHK), trivial⟩
  cocone_maps _ H _ _ := ⟨H, 𝟙 H, ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩
  nonempty :=
    have h : IsZero ((⊥ : Subobject F) : Modules.{u, u} B S hS X hX) :=
      IsZero.of_iso (isZero_zero _) Subobject.botCoeIsoZero
    ⟨⟨⊥, SheafOfModules.IsQuasicoherentOnSite.of_isZero h, isFiniteType_of_isZero h⟩⟩

/-- A quasi-coherent module that is a colimit of modules of finite presentation is the colimit
of its quasi-coherent submodules of finite type. -/
theorem nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone
    (F : Modules.{u, u} B S hS X hX) [F.IsQuasicoherentOnSite]
    (I : Type u) [SmallCategory I]
    (D : I ⥤ Modules.{u, u} B S hS X hX) (φ : D ⟶ (Functor.const I).obj F)
    (hfp : ∀ i, (D.obj i).IsFinitePresentationOnSite)
    (hcol : IsColimit (Cocone.mk F φ)) :
    Nonempty (IsColimit (finiteTypeQuasicoherentSubobjectCocone B S hS X hX F)) := by
  have hes : EssentiallySmall.{u} (smallEtaleRingedSite B S hS X hX).C := by
    change EssentiallySmall.{u} (SmallEtale B S hS X)
    infer_instance
  have hgr : IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS X hX) :=
    SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
  have hfiltered : IsFiltered (FiniteTypeQuasicoherentSubobject B S hS X hX F) :=
    isFiltered_finiteTypeQuasicoherentSubobject B S hS X hX F
  have himg := iSup_imageSubobject_eq_top_of_isColimit φ hcol
  have htop : (⨆ G : FiniteTypeQuasicoherentSubobject B S hS X hX F, G.obj) =
      (⊤ : Subobject F) := by
    refine le_antisymm le_top ?_
    rw [← himg]
    refine iSup_le fun i ↦ ?_
    have hfi : (D.obj i).IsFiniteType :=
      DCAG.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _ inferInstance
    exact le_iSup (fun G : FiniteTypeQuasicoherentSubobject B S hS X hX F ↦ G.obj)
      ⟨imageSubobject (φ.app i), finiteTypeQuasicoherentSubobjectProperty_imageSubobject
        B S hS X hX (φ.app i) inferInstance ‹_› hfi⟩
  exact ⟨isColimitSubobjectCoconeOfISupEqTop
    (finiteTypeQuasicoherentSubobjectProperty B S hS X hX F) htop⟩

end Space

end AlgebraicGeometry.Space
