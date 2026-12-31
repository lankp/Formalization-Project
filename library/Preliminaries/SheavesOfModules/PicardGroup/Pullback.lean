/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardGroup/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp

/-!
# Inverse images in the Picard group

## Main definitions

* `DCAG.SheafOfModules.pullbackPicardClass`: the class of `φ^* L` in the Picard group of `X`.

## Main results

* `DCAG.SheafOfModules.pullbackPicardClass_comp`: the class of `(φ ≫ ψ)^* L` is that of `φ^*(ψ^*
  L)`.
* `DCAG.SheafOfModules.pullbackPicardClass_tensorSheaf`: the class of `φ^*(L ⊗ N)` is the sum of
  those of `φ^* L` and `φ^* N`.
* `DCAG.SheafOfModules.exists_invertible_isTrivial_tensorSheaf`: an invertible module `L` has an
  invertible module `N` such that `L ⊗ N` is trivial.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction TopologicalSpace

universe u

namespace DCAG.SheafOfModules

/-- The tensor product of two modules on a scheme. -/
noncomputable abbrev schemeTensor (X : Scheme.{u})
    (M N : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :
    SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
    Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
      (X.ringCatIsSheaf)⟩).obj (M)).obj (N))

variable {X Y Z : Scheme.{u}}

/-- The class of `φ^* L` in the Picard group of `X`. -/
noncomputable def pullbackPicardClass (φ : X ⟶ Y)
    (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L) :
    DCAG.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf :=
  haveI := hL
  DCAG.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf
    ((modulePullback φ.toLRSHom.toShHom).obj L)
    (DCAG.RingedSpace.modulePullback_isInvertible _ L)

/-- The tensor product of two invertible modules is invertible. -/
theorem isInvertible_schemeTensor (X : Scheme.{u})
    (M N : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M)
    (hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N) :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (schemeTensor X M N) :=
  have := hM
  have := hN
  DCAG.SheafOfModules.tensorProduct_isInvertible X.presheaf X.ringCatIsSheaf M N

/-- The class `pullbackPicardClass` is the Picard class of `φ^* L`. -/
theorem pullbackPicardClass_eq_picardClass (φ : X ⟶ Y)
    (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (h : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      ((modulePullback φ.toLRSHom.toShHom).obj L)) :
    pullbackPicardClass φ L hL =
      DCAG.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf
        ((modulePullback φ.toLRSHom.toShHom).obj L) h :=
  rfl

/-- The class of `φ^* L` is zero if and only if `φ^* L` is trivial. -/
theorem pullbackPicardClass_eq_zero_iff (φ : X ⟶ Y)
    (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L) :
    pullbackPicardClass φ L hL = 0 ↔
      DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatIsSheaf
        ((modulePullback φ.toLRSHom.toShHom).obj L) :=
  DCAG.SheafOfModules.picardClass_eq_zero_iff X.presheaf X.ringCatIsSheaf _ _

/-- Isomorphic modules have the same class. -/
theorem pullbackPicardClass_congr (φ : X ⟶ Y)
    (L N : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (hN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N)
    (e : L ≅ N) : pullbackPicardClass φ L hL = pullbackPicardClass φ N hN :=
  (X.picardClass_eq_iff _ _ _ _).mpr
    ⟨(modulePullback φ.toLRSHom.toShHom).mapIso e⟩

/-- The class of `(φ ≫ ψ)^* L` is that of `φ^*(ψ^* L)`. -/
theorem pullbackPicardClass_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (L : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatIsSheaf L)
    (h : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf
      ((modulePullback ψ.toLRSHom.toShHom).obj L)) :
    pullbackPicardClass (φ ≫ ψ) L hL =
      pullbackPicardClass φ ((modulePullback ψ.toLRSHom.toShHom).obj L) h :=
  (X.picardClass_eq_iff _ _ _ _).mpr
    ⟨(RingedSpaceModuleAdjunction.modulePullbackComp φ.toLRSHom.toShHom
      ψ.toLRSHom.toShHom).app L⟩

/-- The class of `𝟙^* M` is that of `M`. -/
theorem pullbackPicardClass_id (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M) :
    pullbackPicardClass (𝟙 X) M hM =
      DCAG.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf M hM :=
  (X.picardClass_eq_iff _ _ _ _).mpr
    ⟨(RingedSpaceModuleAdjunction.modulePullbackId X.toRingedSpace).app M⟩

/-- The class of `φ^* 𝒪` is zero. -/
theorem pullbackPicardClass_unit (φ : X ⟶ Y)
    (h : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf
      (SheafOfModules.unit (structureSheafRing Y.toRingedSpace))) :
    pullbackPicardClass φ (SheafOfModules.unit (structureSheafRing Y.toRingedSpace)) h = 0 := by
  rw [pullbackPicardClass_eq_zero_iff]
  exact ⟨modulePullbackObjUnitIso φ.toLRSHom.toShHom⟩

/-- The class of `φ^*(L ⊗ N)` is the sum of those of `φ^* L` and `φ^* N`. -/
theorem pullbackPicardClass_tensorSheaf (φ : X ⟶ Y)
    (L N : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (hN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N)
    (hLN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf
      (schemeTensor Y L N)) :
    pullbackPicardClass φ (schemeTensor Y L N) hLN =
      pullbackPicardClass φ L hL + pullbackPicardClass φ N hN := by
  have := hL
  have := hN
  have := hLN
  have hpL := DCAG.RingedSpace.modulePullback_isInvertible φ.toLRSHom.toShHom L
  have hpN := DCAG.RingedSpace.modulePullback_isInvertible φ.toLRSHom.toShHom N
  have htens : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      (schemeTensor X ((modulePullback φ.toLRSHom.toShHom).obj L)
        ((modulePullback φ.toLRSHom.toShHom).obj N)) :=
    DCAG.SheafOfModules.tensorProduct_isInvertible X.presheaf X.ringCatIsSheaf _ _
  have e : (modulePullback φ.toLRSHom.toShHom).obj (schemeTensor Y L N) ≅
      schemeTensor X ((modulePullback φ.toLRSHom.toShHom).obj L)
        ((modulePullback φ.toLRSHom.toShHom).obj N) :=
    (DCAG.RingedSpace.comparisonBifunctorIso φ.toLRSHom.toShHom).app (L, N)
  rw [pullbackPicardClass_eq_picardClass φ (schemeTensor Y L N) hLN
        (DCAG.RingedSpace.modulePullback_isInvertible φ.toLRSHom.toShHom
          (schemeTensor Y L N)),
    pullbackPicardClass_eq_picardClass φ L hL hpL,
    pullbackPicardClass_eq_picardClass φ N hN hpN,
    DCAG.SheafOfModules.picardClass_tensorSheaf X.presheaf X.ringCatIsSheaf _ _ hpL hpN htens]
  exact (X.picardClass_eq_iff _ _ _ _).mpr ⟨e⟩

/-- If `L ⊗ N` is trivial, then the class of `φ^* N` is the negative of that of `φ^* L`. -/
theorem pullbackPicardClass_eq_neg_of_isTrivial_tensorSheaf (φ : X ⟶ Y)
    (L N : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L)
    (hN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N)
    (hLN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf (schemeTensor Y L N))
    (h : DCAG.SheafOfModules.IsTrivial Y.presheaf Y.ringCatIsSheaf (schemeTensor Y L N)) :
    pullbackPicardClass φ N hN = -pullbackPicardClass φ L hL := by
  have hu : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf
      (SheafOfModules.unit (structureSheafRing Y.toRingedSpace)) :=
    DCAG.SheafOfModules.isInvertible_unit Y.presheaf Y.ringCatIsSheaf
  have key : pullbackPicardClass φ N hN + pullbackPicardClass φ L hL = 0 := by
    rw [add_comm, ← pullbackPicardClass_tensorSheaf φ L N hL hN hLN,
      pullbackPicardClass_congr φ (schemeTensor Y L N)
        (SheafOfModules.unit (structureSheafRing Y.toRingedSpace)) hLN hu h.some,
      pullbackPicardClass_unit φ hu]
  exact eq_neg_of_add_eq_zero_left key

/-! ### Iterated tensor products

Invertibility, Picard classes and pullback classes of the three- and four-fold left-nested
tensor products. -/

/-- The tensor product of three invertible modules is invertible. -/
theorem isInvertible_schemeTensor₃ (X : Scheme.{u})
    (M N P : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M)
    (hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N)
    (hP : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf P) :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      (schemeTensor X (schemeTensor X M N) P) :=
  isInvertible_schemeTensor X _ P (isInvertible_schemeTensor X M N hM hN) hP

/-- The tensor product of four invertible modules is invertible. -/
theorem isInvertible_schemeTensor₄ (X : Scheme.{u})
    (M N P Q : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M)
    (hN : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N)
    (hP : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf P)
    (hQ : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf Q) :
    DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      (schemeTensor X (schemeTensor X (schemeTensor X M N) P) Q) :=
  isInvertible_schemeTensor X _ Q (isInvertible_schemeTensor₃ X M N P hM hN hP) hQ

/-- The statement of `pullbackPicardClass_tensorSheaf` without the hypothesis on `L ⊗ N`. -/
theorem pullbackPicardClass_schemeTensor (φ : X ⟶ Y)
    (M N : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M)
    (hN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N) :
    pullbackPicardClass φ (schemeTensor Y M N) (isInvertible_schemeTensor Y M N hM hN) =
      pullbackPicardClass φ M hM + pullbackPicardClass φ N hN :=
  pullbackPicardClass_tensorSheaf φ M N hM hN (isInvertible_schemeTensor Y M N hM hN)

/-- The class of the inverse image of a tensor product of three modules is the sum of the classes.
-/
theorem pullbackPicardClass_schemeTensor₃ (φ : X ⟶ Y)
    (M N P : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M)
    (hN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N)
    (hP : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf P) :
    pullbackPicardClass φ (schemeTensor Y (schemeTensor Y M N) P)
        (isInvertible_schemeTensor₃ Y M N P hM hN hP) =
      pullbackPicardClass φ M hM + pullbackPicardClass φ N hN + pullbackPicardClass φ P hP :=
  by rw [pullbackPicardClass_schemeTensor φ _ P (isInvertible_schemeTensor Y M N hM hN) hP,
    pullbackPicardClass_schemeTensor φ M N hM hN]

/-- The class of the inverse image of a tensor product of four modules is the sum of the classes. -/
theorem pullbackPicardClass_schemeTensor₄ (φ : X ⟶ Y)
    (M N P Q : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M)
    (hN : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N)
    (hP : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf P)
    (hQ : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf Q) :
    pullbackPicardClass φ (schemeTensor Y (schemeTensor Y (schemeTensor Y M N) P) Q)
        (isInvertible_schemeTensor₄ Y M N P Q hM hN hP hQ) =
      pullbackPicardClass φ M hM + pullbackPicardClass φ N hN + pullbackPicardClass φ P hP +
        pullbackPicardClass φ Q hQ :=
  by rw [pullbackPicardClass_schemeTensor φ _ Q (isInvertible_schemeTensor₃ Y M N P hM hN hP) hQ,
    pullbackPicardClass_schemeTensor₃ φ M N P hM hN hP]

/-- An invertible module `L` has an invertible module `N` such that `L ⊗ N` is trivial. -/
theorem exists_invertible_isTrivial_tensorSheaf
    (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    ∃ N : SheafOfModules.{u} (structureSheafRing X.toRingedSpace),
      DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf N ∧
        DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatIsSheaf (schemeTensor X L N) := by
  obtain ⟨N, ⟨e⟩⟩ := (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := X.ringCatIsSheaf) L).mp hL
  refine ⟨N, ?_, ⟨e⟩⟩
  have h1 : DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatIsSheaf (schemeTensor X N L) :=
    ⟨DCAG.SheafOfModules.tensorSheafBraiding X.presheaf X.ringCatIsSheaf N L ≪≫ e⟩
  exact DCAG.SheafOfModules.isInvertible_of_tensor_isInvertible X.presheaf
    X.ringCatIsSheaf N L (DCAG.SheafOfModules.isInvertible_of_isTrivial h1)

end DCAG.SheafOfModules

end
