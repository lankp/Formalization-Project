/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianVariety/CubeRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Preliminaries.Tags.StacksAttribute

/-!
# The cube relation for an invertible module on an abelian variety

Let `A` be an abelian variety over a field `k` and let `L` be an invertible `𝒪_A`-module. Write
`m_I : A × A × A ⟶ A` for the sum of the coordinates indexed by a nonempty `I ⊆ {1, 2, 3}`.
Assuming the theorem of the cube for `A × A × A`,

`m₁₂₃^*L ⊗ m₁^*L ⊗ m₂^*L ⊗ m₃^*L ≅ m₁₂^*L ⊗ m₁₃^*L ⊗ m₂₃^*L`

as invertible modules on `A × A × A`.

## Main definitions

* `DCAG.Groupoids.cubeObj`: the triple product `A × A × A` over the ground field.
* `DCAG.Groupoids.cubeProj₁`, `cubeProj₂`, `cubeProj₃`: its three coordinates. The coordinate
  sum `m_I` is the product of the coordinates indexed by `I` in the group `A × A × A ⟶ A`.
* `DCAG.Groupoids.cubeFace₁`, `cubeFace₂`, `cubeFace₃`: the three faces
  `e × A × A`, `A × e × A` and `A × A × e`.
* `DCAG.Groupoids.pullbackOver`: pullback of a module along a morphism of schemes over `k`.
* `DCAG.Groupoids.cubeModule`: the invertible module whose triviality is the cube relation.

## Implementation notes

The argument runs in the Picard group of `A × A × A`: two invertible modules are isomorphic
exactly when their Picard classes agree (`DCAG.SheafOfModules.picardClass_eq_iff`), and the
restriction of a coordinate sum to a face is computed in the group `A × A ⟶ A` of morphisms into
the group object (`CategoryTheory.MonObj.comp_mul`).

## References

* [Stacks Project, Tag 0BFE](https://stacks.math.columbia.edu/tag/0BFE)
* [Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 03RO](https://stacks.math.columbia.edu/tag/03RO)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open RingedSpaceModuleAdjunction TopologicalSpace
open DCAG.SheafOfModules (schemeTensor picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Groupoids

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-! ### The triple product, its coordinates and its faces -/

/-- `A × A × A`, the triple product of a group scheme over `k` with itself over `k`. -/
noncomputable abbrev cubeObj : Over (Spec (.of k)) := (A ⊗ A) ⊗ A

/-- The first coordinate `(x₁, x₂, x₃) ↦ x₁` of `A × A × A`. -/
noncomputable def cubeProj₁ : cubeObj A ⟶ A := fst (A ⊗ A) A ≫ fst A A

/-- The second coordinate `(x₁, x₂, x₃) ↦ x₂` of `A × A × A`. -/
noncomputable def cubeProj₂ : cubeObj A ⟶ A := fst (A ⊗ A) A ≫ snd A A

/-- The third coordinate `(x₁, x₂, x₃) ↦ x₃` of `A × A × A`. -/
noncomputable def cubeProj₃ : cubeObj A ⟶ A := snd (A ⊗ A) A

/-- The face `e × A × A`, that is `(x₂, x₃) ↦ (e, x₂, x₃)`. -/
noncomputable def cubeFace₁ : A ⊗ A ⟶ cubeObj A := lift (lift 1 (fst A A)) (snd A A)

/-- The face `A × e × A`, that is `(x₁, x₃) ↦ (x₁, e, x₃)`. -/
noncomputable def cubeFace₂ : A ⊗ A ⟶ cubeObj A := lift (lift (fst A A) 1) (snd A A)

/-- The face `A × A × e`, that is `(x₁, x₂) ↦ (x₁, x₂, e)`. -/
noncomputable def cubeFace₃ : A ⊗ A ⟶ cubeObj A := lift (lift (fst A A) (snd A A)) 1

/-- The first coordinate of the face `e × A × A` is `e`. -/
@[simp] theorem cubeFace₁_cubeProj₁ : cubeFace₁ A ≫ cubeProj₁ A = 1 := by
  simp [cubeFace₁, cubeProj₁]

/-- The second coordinate of the face `e × A × A` is the first projection. -/
@[simp] theorem cubeFace₁_cubeProj₂ : cubeFace₁ A ≫ cubeProj₂ A = fst A A := by
  simp [cubeFace₁, cubeProj₂]

/-- The third coordinate of the face `e × A × A` is the second projection. -/
@[simp] theorem cubeFace₁_cubeProj₃ : cubeFace₁ A ≫ cubeProj₃ A = snd A A := by
  simp [cubeFace₁, cubeProj₃]

/-- The first coordinate of the face `A × e × A` is the first projection. -/
@[simp] theorem cubeFace₂_cubeProj₁ : cubeFace₂ A ≫ cubeProj₁ A = fst A A := by
  simp [cubeFace₂, cubeProj₁]

/-- The second coordinate of the face `A × e × A` is `e`. -/
@[simp] theorem cubeFace₂_cubeProj₂ : cubeFace₂ A ≫ cubeProj₂ A = 1 := by
  simp [cubeFace₂, cubeProj₂]

/-- The third coordinate of the face `A × e × A` is the second projection. -/
@[simp] theorem cubeFace₂_cubeProj₃ : cubeFace₂ A ≫ cubeProj₃ A = snd A A := by
  simp [cubeFace₂, cubeProj₃]

/-- The first coordinate of the face `A × A × e` is the first projection. -/
@[simp] theorem cubeFace₃_cubeProj₁ : cubeFace₃ A ≫ cubeProj₁ A = fst A A := by
  simp [cubeFace₃, cubeProj₁]

/-- The second coordinate of the face `A × A × e` is the second projection. -/
@[simp] theorem cubeFace₃_cubeProj₂ : cubeFace₃ A ≫ cubeProj₂ A = snd A A := by
  simp [cubeFace₃, cubeProj₂]

/-- The third coordinate of the face `A × A × e` is `e`. -/
@[simp] theorem cubeFace₃_cubeProj₃ : cubeFace₃ A ≫ cubeProj₃ A = 1 := by
  simp [cubeFace₃, cubeProj₃]

/-! ### Pullbacks of modules along morphisms over the ground field -/

variable {A}

/-- The pullback of a sheaf of modules along a morphism of schemes over the ground field. -/
noncomputable abbrev pullbackOver {B C : Over (Spec (.of k))} (f : B ⟶ C)
    (L : SheafOfModules.{u} (structureSheafRing C.left.toRingedSpace)) :
    SheafOfModules.{u} (structureSheafRing B.left.toRingedSpace) :=
  (modulePullback f.left.toLRSHom.toShHom).obj L

/-- The pullback of an invertible module is invertible. -/
theorem isInvertible_pullbackOver {B C : Over (Spec (.of k))} (f : B ⟶ C)
    (L : SheafOfModules.{u} (structureSheafRing C.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible C.left.presheaf C.left.ringCatIsSheaf L) :
    DCAG.SheafOfModules.IsInvertible B.left.presheaf B.left.ringCatIsSheaf
      (pullbackOver f L) :=
  have := hL
  DCAG.RingedSpace.modulePullback_isInvertible _ L

/-- The pullback class of an invertible module along the constant morphism `1 : B ⟶ A` to the
identity section vanishes. -/
theorem pullbackPicardClass_one {A : Over (Spec (.of k))} [GrpObj A]
    {B : Over (Spec (.of k))}
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L) :
    pullbackPicardClass (1 : B ⟶ A).left L hL = 0 := by
  have hη := isInvertible_pullbackOver (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A) L hL
  have hηtriv : DCAG.SheafOfModules.IsTrivial
      (𝟙_ (Over (Spec (.of k)))).left.presheaf (𝟙_ (Over (Spec (.of k)))).left.ringCatIsSheaf
      (pullbackOver (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A) L) :=
    have := hη
    DCAG.PicardUFD.isTrivial_of_isInvertible_spec k _
  rw [DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff]
  exact ⟨(RingedSpaceModuleAdjunction.modulePullbackComp
      (toUnit B : B ⟶ 𝟙_ (Over (Spec (.of k)))).left.toLRSHom.toShHom
      (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A).left.toLRSHom.toShHom).app L ≪≫
    (modulePullback (toUnit B : B ⟶ 𝟙_ (Over (Spec (.of k)))).left.toLRSHom.toShHom).mapIso
      hηtriv.some ≪≫
    modulePullbackObjUnitIso
      (toUnit B : B ⟶ 𝟙_ (Over (Spec (.of k)))).left.toLRSHom.toShHom⟩

/-! ### The module of the theorem of the cube -/

variable (A)

/-- The module on `A × A × A` whose triviality is the cube relation: the tensor product of the
pullbacks of `L` along the four coordinate sums `m₁₂₃`, `m₁`, `m₂`, `m₃` with the given tensor
inverses `N₁₂`, `N₁₃`, `N₂₃` of the pullbacks along `m₁₂`, `m₁₃`, `m₂₃`. -/
noncomputable def cubeModule
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace)) :
    SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace) :=
  schemeTensor (cubeObj A).left
    (schemeTensor (cubeObj A).left
      (schemeTensor (cubeObj A).left
        (schemeTensor (cubeObj A).left
          (pullbackOver (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) L)
          (pullbackOver (cubeProj₁ A) L))
        (pullbackOver (cubeProj₂ A) L))
      (pullbackOver (cubeProj₃ A) L))
    (schemeTensor (cubeObj A).left (schemeTensor (cubeObj A).left N₁₂ N₁₃) N₂₃)

/-- The cube module is invertible. -/
theorem isInvertible_cubeModule
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h₁₂ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₂)
    (h₁₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₃)
    (h₂₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₂₃) :
    DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf (cubeObj A).left.ringCatIsSheaf
      (cubeModule A L N₁₂ N₁₃ N₂₃) :=
  DCAG.SheafOfModules.isInvertible_schemeTensor (cubeObj A).left _ _
    (DCAG.SheafOfModules.isInvertible_schemeTensor₄ (cubeObj A).left _ _ _ _
      (isInvertible_pullbackOver (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) L hL)
      (isInvertible_pullbackOver (cubeProj₁ A) L hL)
      (isInvertible_pullbackOver (cubeProj₂ A) L hL)
      (isInvertible_pullbackOver (cubeProj₃ A) L hL))
    (DCAG.SheafOfModules.isInvertible_schemeTensor₃ (cubeObj A).left _ _ _ h₁₂ h₁₃ h₂₃)

/-- The pullback class of the cube module along a morphism `φ` into `A × A × A`, expanded into
the classes of the pullbacks of `L` along the four coordinate sums composed with `φ` and
pullback classes of the three tensor inverses. -/
theorem pullbackPicardClass_cubeModule
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h₁₂ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₂)
    (h₁₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₃)
    (h₂₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₂₃)
    {B : Over (Spec (.of k))} (φ : B ⟶ cubeObj A) :
    pullbackPicardClass φ.left (cubeModule A L N₁₂ N₁₃ N₂₃)
        (isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃) =
      (pullbackPicardClass (φ ≫ (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A)).left L hL +
          pullbackPicardClass (φ ≫ cubeProj₁ A).left L hL +
          pullbackPicardClass (φ ≫ cubeProj₂ A).left L hL +
          pullbackPicardClass (φ ≫ cubeProj₃ A).left L hL) +
        (pullbackPicardClass φ.left N₁₂ h₁₂ + pullbackPicardClass φ.left N₁₃ h₁₃ +
          pullbackPicardClass φ.left N₂₃ h₂₃) := by
  simp only [Over.comp_left]
  rw [DCAG.SheafOfModules.pullbackPicardClass_comp φ.left _ L hL
      (isInvertible_pullbackOver (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A) L hL),
    DCAG.SheafOfModules.pullbackPicardClass_comp φ.left _ L hL
      (isInvertible_pullbackOver (cubeProj₁ A) L hL),
    DCAG.SheafOfModules.pullbackPicardClass_comp φ.left _ L hL
      (isInvertible_pullbackOver (cubeProj₂ A) L hL),
    DCAG.SheafOfModules.pullbackPicardClass_comp φ.left _ L hL
      (isInvertible_pullbackOver (cubeProj₃ A) L hL),
    ← DCAG.SheafOfModules.pullbackPicardClass_schemeTensor₄,
    ← DCAG.SheafOfModules.pullbackPicardClass_schemeTensor₃]
  exact DCAG.SheafOfModules.pullbackPicardClass_schemeTensor _ _ _ _ _

/-! ### The three faces -/

/-- The pullback-class version of `picardClass_eq_neg_pullbackOver`. -/
private theorem pullbackPicardClass_eq_neg_pullbackOver
    (A : Over (Spec (.of k))) (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    (m : cubeObj A ⟶ A)
    (N : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N)
    (t : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left (pullbackOver m L) N))
    {B : Over (Spec (.of k))} (φ : B ⟶ cubeObj A) :
    pullbackPicardClass φ.left N h = -pullbackPicardClass (φ ≫ m).left L hL := by
  rw [Over.comp_left, DCAG.SheafOfModules.pullbackPicardClass_comp φ.left m.left L hL
    (isInvertible_pullbackOver m L hL)]
  exact DCAG.SheafOfModules.pullbackPicardClass_eq_neg_of_isTrivial_tensorSheaf φ.left
    (pullbackOver m L) N (isInvertible_pullbackOver m L hL) h
    (DCAG.SheafOfModules.isInvertible_schemeTensor (cubeObj A).left _ _
      (isInvertible_pullbackOver m L hL) h) t

/-- The pullback class of the cube module along a morphism into `A × A × A`, with the three
tensor inverses replaced by the negatives of the classes they invert. -/
theorem pullbackPicardClass_cubeModule_alternating
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h₁₂ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₂)
    (h₁₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₃)
    (h₂₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₂₃)
    (t₁₂ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₂ A) L) N₁₂))
    (t₁₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₃ A) L) N₁₃))
    (t₂₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₂ A * cubeProj₃ A) L) N₂₃))
    {B : Over (Spec (.of k))} (φ : B ⟶ cubeObj A) :
    pullbackPicardClass φ.left (cubeModule A L N₁₂ N₁₃ N₂₃)
        (isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃) =
      pullbackPicardClass (φ ≫ (cubeProj₁ A * cubeProj₂ A * cubeProj₃ A)).left L hL +
        pullbackPicardClass (φ ≫ cubeProj₁ A).left L hL +
        pullbackPicardClass (φ ≫ cubeProj₂ A).left L hL +
        pullbackPicardClass (φ ≫ cubeProj₃ A).left L hL +
        -pullbackPicardClass (φ ≫ (cubeProj₁ A * cubeProj₂ A)).left L hL +
        -pullbackPicardClass (φ ≫ (cubeProj₁ A * cubeProj₃ A)).left L hL +
        -pullbackPicardClass (φ ≫ (cubeProj₂ A * cubeProj₃ A)).left L hL := by
  have n₁₂ : pullbackPicardClass φ.left N₁₂ h₁₂ =
      -pullbackPicardClass (φ ≫ (cubeProj₁ A * cubeProj₂ A)).left L hL := by
    exact pullbackPicardClass_eq_neg_pullbackOver A L hL _ N₁₂ h₁₂ t₁₂ φ
  have n₁₃ : pullbackPicardClass φ.left N₁₃ h₁₃ =
      -pullbackPicardClass (φ ≫ (cubeProj₁ A * cubeProj₃ A)).left L hL := by
    exact pullbackPicardClass_eq_neg_pullbackOver A L hL _ N₁₃ h₁₃ t₁₃ φ
  have n₂₃ : pullbackPicardClass φ.left N₂₃ h₂₃ =
      -pullbackPicardClass (φ ≫ (cubeProj₂ A * cubeProj₃ A)).left L hL := by
    exact pullbackPicardClass_eq_neg_pullbackOver A L hL _ N₂₃ h₂₃ t₂₃ φ
  rw [pullbackPicardClass_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃ φ, n₁₂, n₁₃, n₂₃]
  abel

/-- The cube module is trivial on the face `e × A × A`. -/
theorem isTrivial_cubeModule_cubeFace₁
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h₁₂ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₂)
    (h₁₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₃)
    (h₂₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₂₃)
    (t₁₂ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₂ A) L) N₁₂))
    (t₁₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₃ A) L) N₁₃))
    (t₂₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₂ A * cubeProj₃ A) L) N₂₃)) :
    DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₁ A) (cubeModule A L N₁₂ N₁₃ N₂₃)) := by
  rw [← DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff (cubeFace₁ A).left
      (cubeModule A L N₁₂ N₁₃ N₂₃) (isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃),
    pullbackPicardClass_cubeModule_alternating A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
      t₁₂ t₁₃ t₂₃ (cubeFace₁ A)]
  simp only [MonObj.comp_mul, cubeFace₁_cubeProj₁, cubeFace₁_cubeProj₂, cubeFace₁_cubeProj₃,
    one_mul, pullbackPicardClass_one L hL]
  abel

/-- The cube module is trivial on the face `A × e × A`. -/
theorem isTrivial_cubeModule_cubeFace₂
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h₁₂ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₂)
    (h₁₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₃)
    (h₂₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₂₃)
    (t₁₂ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₂ A) L) N₁₂))
    (t₁₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₃ A) L) N₁₃))
    (t₂₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₂ A * cubeProj₃ A) L) N₂₃)) :
    DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₂ A) (cubeModule A L N₁₂ N₁₃ N₂₃)) := by
  rw [← DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff (cubeFace₂ A).left
      (cubeModule A L N₁₂ N₁₃ N₂₃) (isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃),
    pullbackPicardClass_cubeModule_alternating A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
      t₁₂ t₁₃ t₂₃ (cubeFace₂ A)]
  simp only [MonObj.comp_mul, cubeFace₂_cubeProj₁, cubeFace₂_cubeProj₂, cubeFace₂_cubeProj₃,
    one_mul, mul_one, pullbackPicardClass_one L hL]
  abel

/-- The cube module is trivial on the face `A × A × e`. -/
theorem isTrivial_cubeModule_cubeFace₃
    (L : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
    (N₁₂ N₁₃ N₂₃ : SheafOfModules.{u} (structureSheafRing (cubeObj A).left.toRingedSpace))
    (h₁₂ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₂)
    (h₁₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₁₃)
    (h₂₃ : DCAG.SheafOfModules.IsInvertible (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf N₂₃)
    (t₁₂ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₂ A) L) N₁₂))
    (t₁₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₁ A * cubeProj₃ A) L) N₁₃))
    (t₂₃ : DCAG.SheafOfModules.IsTrivial (cubeObj A).left.presheaf
      (cubeObj A).left.ringCatIsSheaf (schemeTensor (cubeObj A).left
        (pullbackOver (cubeProj₂ A * cubeProj₃ A) L) N₂₃)) :
    DCAG.SheafOfModules.IsTrivial (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (pullbackOver (cubeFace₃ A) (cubeModule A L N₁₂ N₁₃ N₂₃)) := by
  rw [← DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff (cubeFace₃ A).left
      (cubeModule A L N₁₂ N₁₃ N₂₃) (isInvertible_cubeModule A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃),
    pullbackPicardClass_cubeModule_alternating A L hL N₁₂ N₁₃ N₂₃ h₁₂ h₁₃ h₂₃
      t₁₂ t₁₃ t₂₃ (cubeFace₃ A)]
  simp only [MonObj.comp_mul, cubeFace₃_cubeProj₁, cubeFace₃_cubeProj₂, cubeFace₃_cubeProj₃,
    mul_one, pullbackPicardClass_one L hL]
  abel

end DCAG.Groupoids

end
