/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCoverTensorExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatnessAndRightExactness
public import Preliminaries.ModulesOnSites.Presheaf.ObjectwiseFlat
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification

/-!
# Flat covers, and tensor products of exact sequences with flat third term

## Main definitions

* `DCAG.SheafOfModules.FlatCover.freeCover`: the free presheaf of modules on the sections of `M`.

## Main results

* `DCAG.SheafOfModules.FlatCover.exists_epi_from_isFlat`: every sheaf of modules is a quotient of a
  flat one.
* `DCAG.SheafOfModules.FlatCover.shortExact_map_sheafTensorFlipObj`: the tensor product of a short
  exact sequence with a module is exact if the third term of the sequence is flat.

## References

* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
* [Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace DCAG.SheafOfModules.FlatCover

open AlgebraicGeometry.SheafOfModules (ringPresheaf)

section Free

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (O : Sheaf J CommRingCat.{w})

/-- A sheaf of modules as a presheaf of modules over the presheaf of commutative rings. -/
abbrev valPresheaf (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PresheafOfModules.{w} (ringPresheaf O.obj) := M.val

/-- The free presheaf of modules on the sections of `M`. -/
def freeCover (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    PresheafOfModules.{w} (ringPresheaf O.obj) :=
  PresheafOfModules.freeObj ((valPresheaf O M).presheaf ⋙ forget AddCommGrpCat)

/-- The morphism from the free presheaf of modules on the sections of `M` to `M`. -/
def freeCoverπ (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    freeCover O M ⟶ valPresheaf O M :=
  PresheafOfModules.freeObjDesc (𝟙 _)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The morphism from the free presheaf of modules on the sections of `M` is surjective. -/
lemma freeCoverπ_surjective (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (U : Cᵒᵖ) : Function.Surjective ((freeCoverπ O M).app U) :=
  fun x ↦ ⟨ModuleCat.freeMk x, ModuleCat.freeDesc_apply _ x⟩

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The free presheaf of modules on the sections of `M` is flat. -/
lemma freeCover_isFlat (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    AlgebraicGeometry.SheafOfModules.PresheafOfModules.IsFlat (O := O.obj) (freeCover O M) :=
  AlgebraicGeometry.SheafOfModules.PresheafOfModules.isFlat_of_objectwise_flat _ fun U ↦
    inferInstanceAs (Module.Flat (O.obj.obj U)
      (((valPresheaf O M).presheaf ⋙ forget AddCommGrpCat).obj U →₀ O.obj.obj U))

end Free

section FlatCover

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})

/-- Every sheaf of modules is a quotient of a flat one. -/
@[stacks 03EW "part (4): every sheaf of modules is a quotient of a flat one"]
theorem exists_epi_from_isFlat (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    ∃ (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) (p : N ⟶ M),
      AlgebraicGeometry.SheafOfModules.IsFlat (O := O) N ∧ Epi p := by
  let a : ringPresheaf O.obj ⟶ (DCAG.SheafOfModules.Tensor.ringSheaf O).obj := 𝟙 _
  have hli : Presheaf.IsLocallyInjective J a :=
    Presheaf.isLocallyInjective_of_injective J a fun _ _ _ h ↦ h
  have hls : Presheaf.IsLocallySurjective J a :=
    Presheaf.isLocallySurjective_of_surjective J a fun _ x ↦ ⟨x, rfl⟩
  have hepi : Epi (freeCoverπ O M) :=
    PresheafOfModules.epi_of_surjective (f := freeCoverπ O M)
      (fun {U} ↦ freeCoverπ_surjective O M U)
  have hiso : IsIso ((PresheafOfModules.sheafificationAdjunction a).counit.app M) :=
    NatIso.isIso_app_of_isIso _ M
  have h1 : Epi ((PresheafOfModules.sheafification
      (R := DCAG.SheafOfModules.Tensor.ringSheaf O) a).map (freeCoverπ O M)) :=
    Functor.map_epi _ _
  have h2 : Epi ((PresheafOfModules.sheafificationAdjunction a).counit.app M) :=
    @IsIso.epi_of_iso _ _ _ _ _ hiso
  obtain ⟨p1, hp1⟩ : ∃ p1 : (PresheafOfModules.sheafification
      (R := DCAG.SheafOfModules.Tensor.ringSheaf O) a).obj (freeCover O M) ⟶
      (PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf O) a).obj
        (valPresheaf O M), Epi p1 := ⟨_, h1⟩
  obtain ⟨p2, hp2⟩ : ∃ p2 : (PresheafOfModules.sheafification
      (R := DCAG.SheafOfModules.Tensor.ringSheaf O) a).obj (valPresheaf O M) ⟶ M, Epi p2 :=
    ⟨_, h2⟩
  refine ⟨(PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf O) a).obj
      (freeCover O M), p1 ≫ p2, ?_, ?_⟩
  · exact DCAG.SheafOfModules.FlatSheafification.isFlat_sheafification J
      (O := O.obj) (Osharp := O) a (F := freeCover O M) (freeCover_isFlat O M)
  · exact epi_comp _ _

end FlatCover

section Snake

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.sheafTensor
  PresheafOfModules.tensorBifunctor
  AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorObj
  AlgebraicGeometry.SheafOfModules.PresheafOfModules.tensorMap

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})

/-- The functor `Y ⊗ -` preserves zero morphisms. -/
local instance preservesZeroMorphisms_tensorObj
    (Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor O).obj Y).PreservesZeroMorphisms := by
  have := preservesFiniteColimits_sheafTensorObj O Y
  infer_instance

/-- The functor `- ⊗ Y` preserves zero morphisms. -/
local instance preservesZeroMorphisms_tensorFlipObj
    (Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj Y).PreservesZeroMorphisms := by
  have := preservesFiniteColimits_sheafTensorFlipObj O Y
  infer_instance

/-- The functor `Y ↦ (- ⊗ Y)` preserves zero morphisms. -/
local instance preservesZeroMorphisms_tensorFlip :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip).PreservesZeroMorphisms where
  map_zero X Y := by
    refine NatTrans.ext ?_
    funext Z
    exact ((DCAG.SheafOfModules.Tensor.sheafTensor O).obj Z).map_zero X Y

/-- If `q ≫ r = 0`, then the composition of the morphisms `Y ⊗ q` and `Y ⊗ r` is zero. -/
private lemma sheafTensorFlip_map_app_comp_eq_zero
    {A B D : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    {q : A ⟶ B} {r : B ⟶ D} (h : q ≫ r = 0)
    (Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.map q).app Y ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.map r).app Y = 0 := by
  rw [← NatTrans.comp_app, ← Functor.map_comp, h, Functor.map_zero, zero_app]

variable (S : ShortComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)))

/-- The tensor product of a short exact sequence with `Y` is right exact. -/
private lemma exact_and_epi_map_sheafTensorFlipObj (hS : S.ShortExact)
    (Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (S.map ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj Y)).Exact ∧
      Epi (((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj Y).map S.g) := by
  have := preservesFiniteColimits_sheafTensorFlipObj O Y
  have := hS.epi_g
  exact ⟨hS.exact.map_of_epi_of_preservesCokernel _ hS.epi_g inferInstance,
    preserves_epi_of_preservesColimit _ S.g⟩

/-- The morphism from the tensor product of a sequence with `A` to that with `B`. -/
private def tensorRowMap
    {A B : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (q : A ⟶ B) :
    S.map ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj A) ⟶
      S.map ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj B) :=
  S.mapNatTrans ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.map q)

/-- If `q ≫ r = 0`, then the composition of the morphisms `tensorRowMap` is zero. -/
private lemma tensorRowMap_comp
    {A B D : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}
    (q : A ⟶ B) (r : B ⟶ D) (h : q ≫ r = 0) :
    tensorRowMap O S q ≫ tensorRowMap O S r = 0 := by
  refine ShortComplex.hom_ext _ _ ?_ ?_ ?_ <;>
    simpa only [tensorRowMap, ShortComplex.comp_τ₁, ShortComplex.comp_τ₂, ShortComplex.comp_τ₃,
      ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₂, ShortComplex.mapNatTrans_τ₃,
      ShortComplex.zero_τ₁, ShortComplex.zero_τ₂, ShortComplex.zero_τ₃] using
      sheafTensorFlip_map_app_comp_eq_zero O h _

variable {M M' : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (p : M' ⟶ M)

/-- The tensor product of a module with a cokernel is a cokernel. -/
private noncomputable def isColimitTensorColumn (hp : Epi p)
    (Y : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    IsColimit (CokernelCofork.ofπ (((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.map p).app Y)
      (sheafTensorFlip_map_app_comp_eq_zero O (kernel.condition p) Y)) := by
  have hker : (ShortComplex.kernelSequence p).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) inferInstance hp
  have := preservesFiniteColimits_sheafTensorObj O Y
  exact CokernelCofork.mapIsColimit _ hker.gIsCokernel
    ((DCAG.SheafOfModules.Tensor.sheafTensor O).obj Y)

/-- The diagram of the snake lemma for the tensor products of a sequence with the kernel of `p`, the
source and the target. -/
private noncomputable def tensorSnakeInput (hS : S.ShortExact) (hp : Epi p)
    (hM'flat : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) M') :
    ShortComplex.SnakeInput
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) := by
  have hT'ex : exactFunctor _ _ ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj M') :=
    exactFunctor_sheafTensorFlip_of_isFlat O M' hM'flat
  have hT'lim := ((exactFunctor_iff _).1 hT'ex).1
  have hT'col := ((exactFunctor_iff _).1 hT'ex).2
  have hcolK := preservesFiniteColimits_sheafTensorFlipObj O (kernel p)
  exact
    { L₀ := kernel (tensorRowMap O S (kernel.ι p))
      L₁ := S.map ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj (kernel p))
      L₂ := S.map ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj M')
      L₃ := S.map ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj M)
      v₀₁ := kernel.ι (tensorRowMap O S (kernel.ι p))
      v₁₂ := tensorRowMap O S (kernel.ι p)
      v₂₃ := tensorRowMap O S p
      w₀₂ := kernel.condition _
      w₁₃ := tensorRowMap_comp O S (kernel.ι p) p (kernel.condition p)
      h₀ := kernelIsKernel _
      h₃ := by
        refine ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_
        · exact (CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₁).symm
            (isColimitTensorColumn O p hp S.X₁)
        · exact (CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₂).symm
            (isColimitTensorColumn O p hp S.X₂)
        · exact (CokernelCofork.isColimitMapCoconeEquiv _ ShortComplex.π₃).symm
            (isColimitTensorColumn O p hp S.X₃)
      L₁_exact := (exact_and_epi_map_sheafTensorFlipObj O S hS (kernel p)).1
      epi_L₁_g := (exact_and_epi_map_sheafTensorFlipObj O S hS (kernel p)).2
      L₂_exact := (hS.map_of_exact ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj M')).exact
      mono_L₂_f := (hS.map_of_exact ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj
        M')).mono_f }

/-- The third term of the row of kernels is zero if the third term of the sequence is flat. -/
private lemma isZero_tensorSnakeInput_L₀_X₃ (hS : S.ShortExact) (hp : Epi p)
    (hM'flat : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) M')
    (hflat : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) S.X₃) :
    IsZero (tensorSnakeInput O S p hS hp hM'flat).L₀.X₃ := by
  have hex : exactFunctor _ _ ((DCAG.SheafOfModules.Tensor.sheafTensor O).obj S.X₃) :=
    exact_sheafTensorObj_of_isFlat O hflat
  have : PreservesFiniteLimits ((DCAG.SheafOfModules.Tensor.sheafTensor O).obj S.X₃) :=
    ((exactFunctor_iff _).1 hex).1
  have hmono₃ : Mono (ShortComplex.π₃.map (tensorRowMap O S (kernel.ι p))) :=
    preserves_mono_of_preservesLimit ((DCAG.SheafOfModules.Tensor.sheafTensor O).obj S.X₃)
      (kernel.ι p)
  exact KernelFork.IsLimit.isZero_of_mono
    (KernelFork.mapIsLimit _ (kernelIsKernel (tensorRowMap O S (kernel.ι p)))
      ShortComplex.π₃)

/-- The tensor product of a short exact sequence with a module is exact if the third term of the
sequence is flat. -/
@[stacks 03EX "for sheaves"]
theorem shortExact_map_sheafTensorFlipObj (hS : S.ShortExact)
    (hflat : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := O) S.X₃)
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (S.map ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj G)).ShortExact := by
  classical
  obtain ⟨G', q, hG'flat, hq⟩ := exists_epi_from_isFlat O G
  obtain ⟨hexT, hepiT⟩ := exact_and_epi_map_sheafTensorFlipObj O S hS G
  have hmono : Mono (S.map ((DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj G)).f :=
    (ShortComplex.exact_iff_mono _
        ((isZero_tensorSnakeInput_L₀_X₃ O S q hS hq hG'flat hflat).eq_of_src _ _)).1
      (tensorSnakeInput O S q hS hq hG'flat).L₂'_exact
  exact ShortComplex.ShortExact.mk' hexT hmono hepiT

end Snake

end DCAG.SheafOfModules.FlatCover

end
