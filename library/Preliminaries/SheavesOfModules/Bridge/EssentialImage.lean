/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Bridge/EssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.CommRingCat
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.SheavesOfModules.Bridge.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction

/-!
# The essential image of the direct image along a closed immersion

## Main definitions

* `DCAG.ClosedImmersionPushforward.kernelIdeal`: the kernel of `𝒪_X(U) → 𝒪_Z(i⁻¹ U)`.
* `DCAG.ClosedImmersionPushforward.IsAnnihilatedByKernelIdeal`: the kernel of `𝒪_X ⟶ i_* 𝒪_Z`
  annihilates the module.

## Main results

* `DCAG.ClosedImmersionPushforward.modulePushforward_essImage_iff_kernelIdeal_annihilates`: a module
  on `X` is a direct image from `Z` if and only if the kernel of `𝒪_X ⟶ i_* 𝒪_Z` annihilates it.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ClosedImmersionPushforward

/-- A scalar with image zero annihilates the restriction of scalars. -/
private lemma restrictScalars_smul_eq_zero {C : Type*} [Category C]
    {R R' : Cᵒᵖ ⥤ RingCat.{u}} (α : R ⟶ R') (M' : PresheafOfModules.{u} R')
    (U : Cᵒᵖ) (a : R.obj U) (ha : (α.app U).hom a = 0)
    (m : ((PresheafOfModules.restrictScalars α).obj M').obj U) :
    a • m = 0 := by
  change a • (show (ModuleCat.restrictScalars (α.app U).hom).obj (M'.obj U) from m) = 0
  exact (congrArg (fun r : R'.obj U ↦ r • (show M'.obj U from m)) ha).trans (zero_smul _ _)

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)

/-- The kernel of `𝒪_X(U) → 𝒪_Z(i⁻¹ U)`. -/
noncomputable def kernelIdeal (U : Opens X) : Ideal (X.presheaf.obj (op U)) :=
  RingHom.ker (i.hom.c.app (op U)).hom

/-- The kernel of `𝒪_X ⟶ i_* 𝒪_Z` annihilates the module. -/
abbrev IsAnnihilatedByKernelIdeal (G : SheafOfModules.{u} (structureSheafRing X)) : Prop :=
  ∀ (U : Opens X) (a : (structureSheafRing X).obj.obj (op U)),
    a ∈ kernelIdeal i U → ∀ m : G.val.obj (op U), a • m = 0

/-- The kernel of `𝒪_X ⟶ i_* 𝒪_Z` annihilates every direct image. -/
private lemma modulePushforward_annihilatedByKernelIdeal
    (F : SheafOfModules.{u} (structureSheafRing Z)) :
    IsAnnihilatedByKernelIdeal i ((modulePushforward i).obj F) := fun U a ha m ↦
  restrictScalars_smul_eq_zero (structureSheafHom i).hom
    ((PresheafOfModules.pushforward₀ (opensMap i) (structureSheafRing Z).obj).obj F.val)
    (op U) a ha m

/-- If the kernel of a surjection `A → B` annihilates `M`, then `M → B ⊗_A M` is bijective. -/
private theorem oneTensor_bijective_of_surjective_and_annihilated
    {A B M : Type*} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Algebra A B] (f : A →+* B)
    (hcompat : algebraMap A B = f) (hf : Function.Surjective f)
    (hkill : ∀ a ∈ RingHom.ker f, ∀ m : M, a • m = 0) :
    Function.Bijective (fun m : M ↦ (1 : B) ⊗ₜ[A] m) := by
  let I : Ideal A := RingHom.ker f
  let _ : CommRing (A ⧸ I) := Ideal.Quotient.commRing I
  let _ : Algebra A (A ⧸ I) := Ideal.Quotient.algebra A
  have hbot : I • (⊤ : Submodule A M) = ⊥ :=
    eq_bot_iff.2 <| Submodule.smul_le.2 fun a ha m _ ↦ by simpa using hkill a ha m
  let e₀ : A ⧸ I ≃+* B := RingHom.quotientKerEquivOfSurjective (f := f) hf
  have hcomm : ∀ a : A, e₀ (algebraMap A (A ⧸ I) a) = algebraMap A B a := fun a ↦ by
    rw [Ideal.Quotient.algebraMap_eq, RingHom.quotientKerEquivOfSurjective_apply_mk, hcompat]
  let e : (A ⧸ I) ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := e₀) hcomm
  let q := TensorProduct.quotTensorEquivQuotSMul M I
  let q' := (I • (⊤ : Submodule A M)).quotEquivOfEqBot hbot
  let tEquiv := q.trans q'
  let E := (e.toLinearEquiv.rTensor M).symm.trans tEquiv
  have hE (m : M) : E (1 ⊗ₜ[A] m) = m := by
    simp [E, tEquiv, q, q', e]
  exact ⟨fun m n h ↦ by simpa [hE] using congrArg E h,
    fun m ↦ ⟨E m, E.injective (by simp [hE])⟩⟩

/-- If `κ` is injective and `κ ∘ η` is bijective, then `η` is bijective. -/
private theorem bijective_of_comparison {M N T : Type*}
    (κ : N → T) (hκ : Function.Injective κ)
    (ι : M → T) (hι : Function.Bijective ι)
    (ηst : M → N) (hformula : ∀ m : M, κ (ηst m) = ι m) :
    Function.Bijective ηst := by
  have hcomp : Function.Bijective (fun m : M ↦ κ (ηst m)) := by
    rw [show (fun m : M ↦ κ (ηst m)) = ι from funext hformula]
    exact hι
  refine ⟨fun m n h ↦ hcomp.1 (congrArg κ h), fun y ↦ ?_⟩
  obtain ⟨m, hm⟩ := hcomp.2 (κ y)
  exact ⟨m, hκ hm⟩

/-- The homomorphism from the stalk of `f_* F` at `f x` to that of `F` at `x` is bijective if `f` is
inducing. -/
private lemma bijective_stalkPushforward_of_isInducing {C : Type*} [Category C]
    {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
    [ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms] [HasColimits C]
    {X Y : TopCat} {f : X ⟶ Y} (hf : Topology.IsInducing f) (F : X.Presheaf C) (x : X) :
    Function.Bijective (ConcreteCategory.hom (F.stalkPushforward C f x)) :=
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing C hf F x
  (ConcreteCategory.isIso_iff_bijective _).mp this

/-- If the kernel of `𝒪_X ⟶ i_* 𝒪_Z` annihilates `𝓖`, then it does so on stalks. -/
private lemma stalk_annihilates_of_structureMap_eq_zero
    (Mp : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (hMp : ∀ (U : Opens X) (a : X.presheaf.obj (op U)),
      a ∈ kernelIdeal i U → ∀ m : Mp.obj (op U), a • m = 0) (x : X) :
    ∀ a : X.presheaf.stalk x,
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map i.hom.c a = 0 →
        ∀ m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Mp.presheaf x,
          a • m = 0 := by
  intro a ha m
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨V, hxV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq Mp.presheaf m
  let q := (TopCat.Presheaf.pushforward CommRingCat.{u} i.hom.base).obj Z.presheaf
  have hq : q.germ U x hxU ((i.hom.c.app (op U)).hom a) = q.germ U x hxU 0 :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU i.hom.c a).symm.trans
      (ha.trans (map_zero _).symm)
  obtain ⟨W, hxW, iU, _, h⟩ := q.germ_eq x hxU hxU _ _ hq
  have hW : x ∈ W ⊓ V := ⟨hxW, hxV⟩
  let j : W ⊓ V ⟶ U := homOfLE inf_le_left ≫ iU
  have hqj : (q.map j.op).hom ((i.hom.c.app (op U)).hom a) = 0 := by
    rw [op_comp, q.map_comp]
    exact (congrArg (q.map (homOfLE inf_le_left).op).hom (h.trans (map_zero _))).trans
      (map_zero (q.map (homOfLE inf_le_left).op).hom)
  have ha' : X.presheaf.map j.op a ∈ kernelIdeal i (W ⊓ V) :=
    (ConcreteCategory.congr_hom (i.hom.c.naturality j.op) a).trans hqj
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf j x hW a,
    ← TopCat.Presheaf.germ_res_apply Mp.presheaf (homOfLE inf_le_right) x hW m]
  exact (PresheafOfModules.germ_smul (R := X.presheaf) Mp x _ hW _ _).symm.trans
    ((congrArg _ (hMp _ _ ha' _)).trans (map_zero _))

/-- The kernel of `𝒪_{X, i z} → 𝒪_{Z, z}` annihilates the stalk of `𝓖`. -/
private lemma kernel_stalk_annihilates
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (Mp : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (hMp : ∀ (U : Opens X) (a : X.presheaf.obj (op U)),
      a ∈ kernelIdeal i U → ∀ m : Mp.obj (op U), a • m = 0) (z : Z) :
    ∀ a : X.presheaf.stalk (i.hom.base z),
      a ∈ RingHom.ker (i.hom.stalkMap z).hom →
        ∀ m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Mp.presheaf (i.hom.base z),
          a • m = 0 := by
  intro a ha m
  have hc : (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (i.hom.base z)).map i.hom.c a = 0 := by
    have hinj := (bijective_stalkPushforward_of_isInducing (C := CommRingCat.{u})
      hi.isInducing Z.presheaf z).1
    have h0 : ConcreteCategory.hom (Z.presheaf.stalkPushforward CommRingCat.{u} i.hom.base z)
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} (i.hom.base z)).map i.hom.c a) = 0 := ha
    exact hinj (h0.trans (map_zero _).symm)
  exact stalk_annihilates_of_structureMap_eq_zero i Mp hMp (i.hom.base z) a hc m

/-- The homomorphism `𝒪_{X, i z} → 𝒪_{Z, z}` is surjective. -/
private lemma structureMap_stalk_surjective
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c) (z : Z) :
    Function.Surjective (i.hom.stalkMap z).hom := by
  exact (bijective_stalkPushforward_of_isInducing (C := CommRingCat.{u})
    hi.isInducing Z.presheaf z).2.comp
    ((TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks i.hom.c).mp hs (i.hom.base z))

/-- If `1` is zero in the stalk of `i_* 𝒪_Z`, then the stalk of the module is zero. -/
private lemma stalk_eq_zero_of_one_structureMap_eq_zero
    (Mp : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (hMp : ∀ (U : Opens X) (a : X.presheaf.obj (op U)),
      a ∈ kernelIdeal i U → ∀ m : Mp.obj (op U), a • m = 0) (x : X)
    (h1 : (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map i.hom.c
      (1 : X.presheaf.stalk x) = 0)
    (m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Mp.presheaf x) :
    m = 0 := by
  rw [← one_smul (X.presheaf.stalk x) m]
  exact stalk_annihilates_of_structureMap_eq_zero i Mp hMp x 1 h1 m

/-- The homomorphism from the stalk of `𝓖` to its extension of scalars is bijective. -/
private lemma oneTensor_stalk_bijective
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c)
    (Mp : PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (hMp : ∀ (U : Opens X) (a : X.presheaf.obj (op U)),
      a ∈ kernelIdeal i U → ∀ m : Mp.obj (op U), a • m = 0) (z : Z) :
    letI : Algebra (X.presheaf.stalk (i.hom.base z)) (Z.presheaf.stalk z) :=
      (i.hom.stalkMap z).hom.toAlgebra
    Function.Bijective
      (fun m : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) Mp.presheaf (i.hom.base z) ↦
        (1 : Z.presheaf.stalk z) ⊗ₜ[X.presheaf.stalk (i.hom.base z)] m) :=
  let : Algebra (X.presheaf.stalk (i.hom.base z)) (Z.presheaf.stalk z) :=
    (i.hom.stalkMap z).hom.toAlgebra
  oneTensor_bijective_of_surjective_and_annihilated (i.hom.stalkMap z).hom rfl
    (structureMap_stalk_surjective i hi hs z) (kernel_stalk_annihilates i hi Mp hMp z)

/-- A terminal abelian group has one element. -/
private lemma subsingleton_of_isTerminal_addCommGrpCat {G : AddCommGrpCat.{u}}
    (hG : IsTerminal G) : Subsingleton G :=
  let e := AddCommGrpCat.uliftZMultiplesAddEquiv G
  ⟨fun a b ↦ e.symm.injective (hG.hom_ext (e.symm a) (e.symm b))⟩

/-- The morphism `𝓖 ⟶ i_* i^* 𝓖` is bijective on stalks at the points of `Z`. -/
private lemma modulePullback_unit_stalk_bijective_at_image
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c)
    (G : SheafOfModules.{u} (structureSheafRing X))
    (hG : IsAnnihilatedByKernelIdeal i G) (z : Z) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
      (i.hom.base z)).map
        ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).map
          ((modulePullbackPushforwardAdjunction i).unit.app G).val)) := by
  let adj := modulePullbackPushforwardAdjunction i
  let η := adj.unit.app G
  let ηab := (PresheafOfModules.toPresheaf (structureSheafRing X).obj).map η.val
  let ηst := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (i.hom.base z)).map ηab
  let F := (modulePullback i).obj G
  let pullSt := TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i.hom.base F.val.presheaf z
  obtain ⟨ePull, hePull⟩ := exists_modulePullbackStalkLinearEquiv i G z
  have hηgerm (V : Opens X) (hxV : i.hom.base z ∈ V) (s : G.val.obj (op V)) :
      ηst (TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) G.val.presheaf V
          (i.hom.base z) hxV s) =
        TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).obj
            ((modulePullback i ⋙ modulePushforward i).obj G).val)
          V (i.hom.base z) hxV (η.val.app (op V) s) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply V (i.hom.base z) hxV ηab s
  refine bijective_of_comparison (fun y ↦ ePull (pullSt y))
    (ePull.injective.comp
      (bijective_stalkPushforward_of_isInducing (C := AddCommGrpCat.{u}) hi.isInducing _ _).1) _
    (oneTensor_stalk_bijective i hi hs G.val hG z) ηst ?_
  intro m
  obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf m
  refine (congrArg (fun t ↦ ePull ((ConcreteCategory.hom pullSt) t)) (hηgerm V hxV s)).trans ?_
  change ePull (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} i.hom.base F.val.presheaf z
    (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{u} i.hom.base).obj
        F.val.presheaf) V (i.hom.base z) hxV ((η.val.app (op V)) s))) = _
  refine (congrArg (fun t ↦ ePull t) (TopCat.Presheaf.stalkPushforward_germ_apply
    AddCommGrpCat.{u} i.hom.base F.val.presheaf V z hxV (η.val.app (op V) s))).trans ?_
  exact hePull V hxV s

/-- The direct image of a module along a closed embedding has stalk zero outside the image. -/
private lemma subsingleton_stalk_modulePushforward (hi : Topology.IsClosedEmbedding i.hom.base)
    (F : SheafOfModules.{u} (structureSheafRing Z)) (x : X)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.hom.base)) :
    Subsingleton ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).obj
      ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).obj
        ((modulePushforward i).obj F).val)) :=
  subsingleton_of_isTerminal_addCommGrpCat
    ((ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange i.hom.base
      ((SheafOfModules.toSheaf (structureSheafRing Z)).obj F).property hi x hx).ofIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
        ((PresheafOfModules.pushforwardCompToPresheaf
          (φ := (structureSheafHom i).hom)).app F.val)).symm)

/-- The morphism `𝓖 ⟶ i_* i^* 𝓖` is bijective on stalks at the points outside `Z`. -/
private lemma modulePullback_unit_stalk_bijective_off_range
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (G : SheafOfModules.{u} (structureSheafRing X))
    (hG : IsAnnihilatedByKernelIdeal i G) (x : X)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.hom.base)) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((PresheafOfModules.toPresheaf (structureSheafRing X).obj).map
          ((modulePullbackPushforwardAdjunction i).unit.app G).val)) := by
  let q := (TopCat.Presheaf.pushforward CommRingCat.{u} i.hom.base).obj Z.presheaf
  have hzeroStructure : (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map i.hom.c
      (1 : X.presheaf.stalk x) = 0 := by
    change (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map i.hom.c)) 1 = 0
    rw [map_one]
    change (1 : q.stalk x) = 0
    exact (CommRingCat.subsingleton_of_isTerminal
      (ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange
        i.hom.base Z.sheaf.property hi x hx)).elim _ _
  have hsourceZero := stalk_eq_zero_of_one_structureMap_eq_zero i G.val hG x hzeroStructure
  have h := subsingleton_stalk_modulePushforward i hi ((modulePullback i).obj G) x hx
  exact ⟨fun a b _ ↦ (hsourceZero a).trans (hsourceZero b).symm,
    fun b ↦ ⟨0, h.elim _ _⟩⟩

/-- If the kernel of `𝒪_X ⟶ i_* 𝒪_Z` annihilates `𝓖`, then `𝓖 ⟶ i_* i^* 𝓖` is an isomorphism. -/
private lemma modulePullback_unit_isIso_of_annihilated
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c)
    (G : SheafOfModules.{u} (structureSheafRing X))
    (hG : IsAnnihilatedByKernelIdeal i G) :
    IsIso ((modulePullbackPushforwardAdjunction i).unit.app G) := by
  let η := (modulePullbackPushforwardAdjunction i).unit.app G
  let toAb := SheafOfModules.toSheaf (structureSheafRing X)
  have hstalk : ∀ x : X, Function.Bijective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toAb.map η).hom)) := by
    intro x
    by_cases hx : x ∈ Set.range (ConcreteCategory.hom i.hom.base)
    · obtain ⟨z, rfl⟩ := hx
      exact modulePullback_unit_stalk_bijective_at_image i hi hs G hG z
    · exact modulePullback_unit_stalk_bijective_off_range i hi G hG x hx
  have hstalkIso : ∀ x : X,
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (toAb.map η).hom) :=
    fun x ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (hstalk x)
  have hηsheaf : IsIso (toAb.map η) :=
    TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (toAb.map η)
  exact isIso_of_reflects_iso η toAb

/-- A module on `X` is a direct image from `Z` if and only if the kernel of `𝒪_X ⟶ i_* 𝒪_Z`
annihilates it. -/
@[stacks 08KS "essential_image"]
theorem modulePushforward_essImage_iff_kernelIdeal_annihilates
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c)
    (G : SheafOfModules.{u} (structureSheafRing X)) :
    (modulePushforward i).essImage G ↔ IsAnnihilatedByKernelIdeal i G := by
  let adj := modulePullbackPushforwardAdjunction i
  have : (modulePushforward i).Full := modulePushforward_full i hi hs
  have : (modulePushforward i).Faithful := modulePushforward_faithful i hi hs
  rw [← adj.isIso_unit_app_iff_mem_essImage]
  constructor
  · intro h U a ha m
    let e := (adj.unit.app G).val.app (op U)
    have : IsIso e := by
      dsimp only [e]
      exact Functor.map_isIso
        (SheafOfModules.evaluation (structureSheafRing X) (op U)) (adj.unit.app G)
    have hinj : Function.Injective e :=
      ((ConcreteCategory.isIso_iff_bijective e).mp inferInstance).1
    have hmap : e (a • m) = 0 := by
      rw [map_smul]
      exact modulePushforward_annihilatedByKernelIdeal i ((modulePullback i).obj G) U a ha (e m)
    exact hinj (by simpa using hmap)
  · intro h
    exact modulePullback_unit_isIso_of_annihilated i hi hs G h

end DCAG.ClosedImmersionPushforward
