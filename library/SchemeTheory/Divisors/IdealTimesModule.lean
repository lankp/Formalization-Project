/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Meromorphic/IdealTimesModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.PicardBaseChange.InversePairing
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AssociatedPoints.EmbeddedCharacterization
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.Divisors.AssociatedPointsMono.Basic
public import SchemeTheory.Divisors.DenominatorQuasicoherent

/-!
# The denominator ideal acting on a coherent module

Let `X` be a locally Noetherian scheme, `L` an invertible `𝒪_X`-module and `s` a regular
meromorphic section of `L`, with ideal of denominators `I`. Let `F` be coherent, with
full support and no embedded associated points. The inclusion `I F ⟶ F` and multiplication by `s`,
`I F ⟶ F ⊗ L`, are injective, and the supports of their cokernels are contained in the union of the
supports of `𝒪_X/I` and `L/sI` ([Stacks, Tag 02P2]).

## Main definitions

* `AlgebraicGeometry.denominatorIdealAction`: the canonical action of the denominator ideal on a
  module
* `AlgebraicGeometry.denominatorIdealTimesModule`: the product `I F`, as a subobject of `F`
* `AlgebraicGeometry.denominatorIdealTimesModuleι`: the inclusion `I F ⟶ F`
* `AlgebraicGeometry.denominatorIdealSectionTensor`: multiplication by the section before taking the
  image defining `I F`
* `AlgebraicGeometry.denominatorIdealTimesModuleMul`: the canonical section action, specified by its
  value on local products
* `AlgebraicGeometry.denominatorBadLocus`: the union of the supports of the cokernels of
  `denominatorIdealι X L s` and `denominatorIdealMul X L s`

## Main results

* `AlgebraicGeometry.denominatorIdealTimesModuleι_mono`: the inclusion `I F ⟶ F` is a monomorphism
* `AlgebraicGeometry.denominatorIdealTimesModuleMul_mono`: under the hypotheses of
  `denominatorIdealTimesModuleMul`, the second canonical map `I F ⟶ F ⊗ L` is a monomorphism
* `AlgebraicGeometry.denominatorBadLocus_isClosed`
* `AlgebraicGeometry.denominatorBadLocus_isNowhereDense`
* `AlgebraicGeometry.denominatorIdealTimesModuleι_cokernel_support`: the cokernel of the inclusion
  `I F ⟶ F` is supported on `denominatorBadLocus X L s`
* `AlgebraicGeometry.denominatorIdealTimesModuleMul_cokernel_supp`

## References

* [Stacks Project, Tag 02P2](https://stacks.math.columbia.edu/tag/02P2)
* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules.Invertible DCAG.SheafOfModules.TensorStalkRingedSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry


variable (X : Scheme.{u})

/-- Sheafification of presheaves of abelian groups on the opens of `X` exists. -/
local instance : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- A morphism of presheaves of abelian groups on `X` becomes an isomorphism after
sheafification if and only if it is locally bijective. -/
local instance : (Opens.grothendieckTopology X).WEqualsLocallyBijective
    AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-- The category of sheaves of `𝒪_X`-modules is abelian. -/
local instance : Abelian (_root_.SheafOfModules.{u} X.ringCatSheaf) := inferInstance

open Scheme.Modules in
/-- The kernel of a morphism of quasi-coherent modules is quasi-coherent. -/
private lemma isQuasicoherent_kernel {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    (kernel f).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel f

/-- The cokernel of a morphism of quasi-coherent modules is quasi-coherent. -/
private lemma isQuasicoherent_cokernel {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    (cokernel f).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel f

/-- The stalk at `x` of a sheaf of `𝒪_X`-modules is a module over the local ring. -/
private noncomputable local instance (F : SheafOfModules.{u} X.ringCatSheaf) (x : X) :
    Module (ringStalk X.toRingedSpace x) (grpStalk X.toRingedSpace F.val x) :=
  stalkModule X.toRingedSpace F.val x

/-- The tensor product of two sheaves of `𝒪_X`-modules. -/
local macro:70 A:term:70 " ⊗ₓ " B:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj $A).obj $B)

/-- The map `f ⊗ G`. -/
local macro:70 f:term:70 " ▷ₓ " G:term:71 : term =>
  `((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩)).map
      (X := (_, $G)) (Y := (_, $G)) ($f, 𝟙 $G))

/-- The stalk at `x` of a tensor product of sheaves of `𝒪_X`-modules is a module over the local
ring. -/
private noncomputable local instance (A G : SheafOfModules.{u} X.ringCatSheaf) (x : X) :
    Module (ringStalk X.toRingedSpace x) (grpStalk X.toRingedSpace (A ⊗ₓ G).val x) :=
  stalkModule X.toRingedSpace (A ⊗ₓ G).val x

/-- The stalk at `x` as a functor on sheaves of `𝒪_X`-modules. -/
local notation "stalkₓ" x:max => AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x

private theorem notMem_supp_cokernel_iff {F G : SheafOfModules.{u} X.ringCatSheaf} (f : F ⟶ G)
    (x : X) :
    x ∉ (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules (cokernel f)).supp ↔
      Epi ((stalkₓ x).map f) := by
  have hsupp : x ∈ SheafOfModules.supp (cokernel f) ↔ ∃ a : (stalkₓ x).obj (cokernel f), a ≠ 0 :=
    Iff.rfl
  have hiso := (PreservesCokernel.iso (stalkₓ x) f).isZero_iff
  rw [SheafOfModules.supp_eq_moduleSheaf_supp, hsupp, Preadditive.epi_iff_isZero_cokernel, ← hiso,
    ModuleCat.isZero_iff_subsingleton, subsingleton_iff_forall_eq 0]
  push Not
  rfl

/-- The stalk of `A ⊗ G` is the tensor product of the stalks, naturally in `A`. -/
private theorem exists_stalkMapL_tensorMap_eq {A B : SheafOfModules.{u} X.ringCatSheaf} (f : A ⟶ B)
    (G : SheafOfModules.{u} X.ringCatSheaf) (x : X) :
    ∃ (e : grpStalk X.toRingedSpace (A ⊗ₓ G).val x ≃ₗ[ringStalk X.toRingedSpace x]
          grpStalk X.toRingedSpace A.val x ⊗[ringStalk X.toRingedSpace x]
            grpStalk X.toRingedSpace G.val x)
      (e' : grpStalk X.toRingedSpace (B ⊗ₓ G).val x ≃ₗ[ringStalk X.toRingedSpace x]
          grpStalk X.toRingedSpace B.val x ⊗[ringStalk X.toRingedSpace x]
            grpStalk X.toRingedSpace G.val x),
      ∀ z, stalkMapL X.toRingedSpace (A ⊗ₓ G).val (B ⊗ₓ G).val (f ▷ₓ G).val x z =
        e'.symm (LinearMap.rTensor _ (stalkMapL X.toRingedSpace A.val B.val f.val x) (e z)) := by
  refine ⟨tensorStalkIso X.toRingedSpace x A G, tensorStalkIso X.toRingedSpace x B G, fun z => ?_⟩
  have hid : stalkMapL X.toRingedSpace G.val G.val (𝟙 G : G ⟶ G).val x = LinearMap.id :=
    LinearMap.ext fun z => congrArg (fun k => k z) ((stalkₓ x).map_id G)
  have h := LinearMap.congr_fun (tensorStalkIso_natural X.toRingedSpace x A G B G f (𝟙 G)) z
  rw [hid] at h
  exact (LinearEquiv.eq_symm_apply _).mpr h.symm

/-- If `f` is surjective on the stalk at `x`, so is `f ⊗ G` followed by an isomorphism. -/
private theorem epi_stalk_tensorMap_comp {A B G C : SheafOfModules.{u} X.ringCatSheaf} (f : A ⟶ B)
    (e : B ⊗ₓ G ≅ C) (x : X) [hf : Epi ((stalkₓ x).map f)] :
    Epi ((stalkₓ x).map ((f ▷ₓ G) ≫ e.hom)) := by
  obtain ⟨e₁, e₂, h⟩ := exists_stalkMapL_tensorMap_eq X f G x
  have _ : Epi ((stalkₓ x).map (f ▷ₓ G)) := (ModuleCat.epi_iff_surjective _).2 fun y => by
    obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective (grpStalk X.toRingedSpace G.val x)
      (g := stalkMapL X.toRingedSpace A.val B.val f.val x)
      ((ModuleCat.epi_iff_surjective _).1 hf) (e₂ y)
    refine ⟨e₁.symm z, (h _).trans ?_⟩
    rw [e₁.apply_symm_apply]
    exact (congrArg e₂.symm hz).trans (e₂.symm_apply_apply y)
  have _ : IsIso ((stalkₓ x).map e.hom) := ((stalkₓ x).mapIso e).isIso_hom
  exact (congrArg Epi ((stalkₓ x).map_comp (f ▷ₓ G) e.hom)).mpr (epi_comp _ _)

universe v w

private def imageDesc {C : Type v} [Category.{w} C] [Abelian C]
    {A B D : C} (a : A ⟶ B) (b : A ⟶ D)
    (h : kernel.ι a ≫ b = 0) : Abelian.image a ⟶ D :=
  (Abelian.coimageIsoImage a).inv ≫ cokernel.desc (kernel.ι a) b h

private theorem factorThruImage_imageDesc {C : Type v} [Category.{w} C] [Abelian C]
    {A B D : C} (a : A ⟶ B) (b : A ⟶ D)
    (h : kernel.ι a ≫ b = 0) :
    Abelian.factorThruImage a ≫ imageDesc a b h = b := by
  have he : cokernel.π (kernel.ι a) ≫ (Abelian.coimageIsoImage a).hom =
      Abelian.factorThruImage a := by
    simp [Abelian.coimageIsoImage, Abelian.coimageImageComparison]
  rw [← he]
  simp [imageDesc]

private theorem mono_imageDesc {C : Type v} [Category.{w} C] [Abelian C]
    {A B D : C} (a : A ⟶ B) (b : A ⟶ D)
    (hab : kernel.ι a ≫ b = 0) (hba' : kernel.ι b ≫ Abelian.factorThruImage a = 0) :
    Mono (imageDesc a b hab) := by
  have hab' : kernel.ι a ≫ Abelian.factorThruImage b = 0 := by
    apply (cancel_mono (Abelian.image.ι b)).1
    simpa using hab
  let f := imageDesc a (Abelian.factorThruImage b) hab'
  let g := imageDesc b (Abelian.factorThruImage a) hba'
  have hfg : f ≫ g = 𝟙 _ := by
    apply (cancel_epi (Abelian.factorThruImage a)).1
    simp only [← Category.assoc, f, factorThruImage_imageDesc, g, Category.comp_id]
  have : Mono f := mono_of_mono_fac hfg
  have he : f ≫ Abelian.image.ι b = imageDesc a b hab := by
    apply (cancel_epi (Abelian.factorThruImage a)).1
    simp only [← Category.assoc, f, factorThruImage_imageDesc, Abelian.image.fac]
  rw [← he]
  infer_instance

/-- If `a ≫ m = c` and `c` is surjective on the stalk at `x`, then `x` is not in the support of the
cokernel of `m`. -/
private theorem notMem_supp_cokernel_of_comp_eq
    {A B C : SheafOfModules.{u} X.ringCatSheaf} (a : A ⟶ B) (m : B ⟶ C) (c : A ⟶ C)
    (hc : a ≫ m = c) (x : X) (h : Epi ((stalkₓ x).map c)) :
    x ∉ (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules (cokernel m)).supp :=
  (notMem_supp_cokernel_iff X m x).2
    (epi_of_epi_fac (((stalkₓ x).map_comp a m).symm.trans (congrArg (stalkₓ x).map hc)))

/-- The canonical action of the denominator ideal on a module. -/
noncomputable def denominatorIdealAction
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L) :
    denominatorIdeal X L s ⊗ₓ F ⟶ F :=
  ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩))).map
      (X := (denominatorIdeal X L s, F))
      (Y := (SheafOfModules.unit X.ringCatSheaf, F))
      (denominatorIdealι X L s, 𝟙 F) ≫
    (tensorProductLeftUnitor X.sheaf.obj X.ringCatSheaf.property F).hom

/-- The product `I F`, as a subobject of `F`. -/
@[stacks 02P2 "the product of the denominator ideal and the module"]
noncomputable def denominatorIdealTimesModule
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L) :
    SheafOfModules.{u} X.ringCatSheaf :=
  Abelian.image (denominatorIdealAction X L F s)

/-- The inclusion `I F ⟶ F`. -/
@[stacks 02P2 "the first canonical map"]
noncomputable def denominatorIdealTimesModuleι
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L) :
    denominatorIdealTimesModule X L F s ⟶ F :=
  Abelian.image.ι (denominatorIdealAction X L F s)

/-- Multiplication by the section before taking the image defining `I F`. -/
noncomputable def denominatorIdealSectionTensor
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L) :
    denominatorIdeal X L s ⊗ₓ F ⟶ F ⊗ₓ L :=
  ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩))).map
      (X := (denominatorIdeal X L s, F)) (Y := (L, F))
      (denominatorIdealMul X L s, 𝟙 F) ≫
      (tensorProductBraiding X.sheaf.obj X.ringCatSheaf.property L F).hom

/-- The union of the supports of the cokernels of `denominatorIdealι X L s` and
`denominatorIdealMul X L s`. -/
noncomputable def denominatorBadLocus
    (L : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L) : Set X :=
    (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules
      (cokernel (denominatorIdealι X L s))).supp ∪
    (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules
      (cokernel (denominatorIdealMul X L s))).supp

/-- If `L` is invertible and `s` is a regular meromorphic section of `L` on a locally Noetherian
scheme, then `denominatorBadLocus X L s` is closed. -/
@[stacks 02P2 "the exceptional subset is closed"]
theorem denominatorBadLocus_isClosed
    (L : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L)
    [IsLocallyNoetherian X]
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L) :
    IsClosed (denominatorBadLocus X L s) := by
  let : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
  let : L.IsCoherent := DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X L
  let : (SheafOfModules.unit X.ringCatSheaf).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X
  let : (SheafOfModules.unit X.ringCatSheaf).IsFiniteType :=
    SheafOfModules.IsCoherent.isFiniteType
  let : L.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  have key : ∀ {M N : SheafOfModules.{u} X.ringCatSheaf} [N.IsFiniteType] (f : M ⟶ N),
      IsClosed (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules (cokernel f)).supp := by
    intro M N _ f
    have : (cokernel f).IsFiniteType :=
      DCAG.SheafOfModules.isFiniteType_of_epi.{u, u, u} (cokernel.π f) inferInstance
    rw [SheafOfModules.supp_eq_moduleSheaf_supp]
    exact SheafOfModules.isClosed_supp _
  exact (key _).union (key _)

/-- If `L` is invertible and `s` is a regular meromorphic section of `L`, then
`denominatorBadLocus X L s` is nowhere dense. -/
@[stacks 02P2 "the exceptional subset is nowhere dense"]
theorem denominatorBadLocus_isNowhereDense
    (L : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L)
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hs : IsRegularMeromorphicSection X.sheaf L s) :
    IsNowhereDense (denominatorBadLocus X L s) := by
  obtain ⟨T₁, hT₁closed, hT₁nd, h₁⟩ :=
    denominatorIdeal_inclusion_support X L s hL
  obtain ⟨T₂, hT₂closed, hT₂nd, h₂⟩ :=
    denominatorIdeal_section_support X L s hL hs
  exact IsNowhereDense.mono (Set.union_subset_union h₁ h₂) (hT₁nd.union hT₂nd)

/-- The stalk functor at `x` on sheaves of `𝒪_X`-modules preserves zero morphisms. -/
local instance stalkFunctor_preservesZeroMorphisms (x : X) :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).PreservesZeroMorphisms where
  map_zero A B := by
    ext z
    obtain ⟨U, hxU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq A.val.presheaf z
    change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (0 : A ⟶ B).val)).hom
        (TopCat.Presheaf.germ A.val.presheaf U x hxU a) = 0
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map (0 : A ⟶ B).val) a).trans
        (by
          change (TopCat.Presheaf.germ B.val.presheaf U x hxU).hom 0 = 0
          exact map_zero _)

private theorem stalk_mono {A B : _root_.SheafOfModules.{u} X.ringCatSheaf} (f : A ⟶ B)
    [Mono f] (x : X) :
    Mono ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map f) := by
  apply (ModuleCat.mono_iff_injective _).2
  have : Mono f.val := (SheafOfModules.forget X.ringCatSheaf).map_mono f
  have : Mono ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val) :=
    (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map_mono f.val
  change Function.Injective (ConcreteCategory.hom
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map f.val)))
  apply TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
  intro U
  exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).1
    ((NatTrans.mono_iff_mono_app _).1 inferInstance (Opposite.op U))

private theorem eq_zero_of_stalk_eq_zero_at_associated
    [IsLocallyNoetherian X] {A F : _root_.SheafOfModules.{u} X.ringCatSheaf}
    [A.IsQuasicoherent] [F.IsQuasicoherent] (f : A ⟶ F)
    (hf : ∀ x ∈ DCAG.Divisors.associatedPoints F,
      (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map f = 0) : f = 0 := by
  let : (cokernel f).IsQuasicoherent := isQuasicoherent_cokernel f
  have : Mono (cokernel.π f) := by
    apply DCAG.AlgebraicGeometry.AssociatedPointsMono.mono_of_stalk_injective_on_associatedPoints
    intro x
    by_cases hx : x ∈ DCAG.Divisors.associatedPoints F
    · left
      let T := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
      have he : T.map (cokernel.π f) ≫ (PreservesCokernel.iso T f).hom =
          cokernel.π (T.map f) := PreservesCokernel.π_iso_hom T f
      have : IsIso (cokernel.π (T.map f)) := cokernel.π_of_zero (hf x hx)
      have : Mono (T.map (cokernel.π f)) := mono_of_mono_fac he
      exact (ModuleCat.mono_iff_injective _).1 this
    · exact Or.inr hx
  exact (cancel_mono (cokernel.π f)).1 (by simp)

private theorem stalk_tensorRight_map_eq_zero
    {A B : _root_.SheafOfModules.{u} X.ringCatSheaf} (f : A ⟶ B)
    (G : _root_.SheafOfModules.{u} X.ringCatSheaf) (x : X) (hf : (stalkₓ x).map f = 0) :
    (stalkₓ x).map (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj G).map f) = 0 := by
  have hmap : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj G).map f = f ▷ₓ G :=
    (Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj B).map_id G).symm)
  obtain ⟨e₁, e₂, h⟩ := exists_stalkMapL_tensorMap_eq X f G x
  have hf' : stalkMapL X.toRingedSpace A.val B.val f.val x = 0 :=
    LinearMap.ext fun z => congrArg (fun k => k z) hf
  rw [hmap]
  ext z
  refine (h z).trans ?_
  rw [hf', LinearMap.rTensor_zero]
  exact map_zero e₂.symm

/-- If `f` is bijective on the stalk at `x`, then `f ⊗ G` followed by an isomorphism is injective
there. -/
private theorem mono_stalk_tensorMap_comp
    {A B C : _root_.SheafOfModules.{u} X.ringCatSheaf} (f : A ⟶ B)
    (G : _root_.SheafOfModules.{u} X.ringCatSheaf) (e : B ⊗ₓ G ≅ C) (x : X)
    (hf : IsIso ((stalkₓ x).map f)) :
    Mono ((stalkₓ x).map ((f ▷ₓ G) ≫ e.hom)) := by
  obtain ⟨e₁, e₂, h⟩ := exists_stalkMapL_tensorMap_eq X f G x
  let ef := LinearEquiv.ofBijective (stalkMapL X.toRingedSpace A.val B.val f.val x)
    (ConcreteCategory.bijective_of_isIso ((stalkₓ x).map f))
  have _ : Mono ((stalkₓ x).map (f ▷ₓ G)) := (ModuleCat.mono_iff_injective _).2 fun z w hzw =>
    e₁.injective ((LinearEquiv.rTensor (grpStalk X.toRingedSpace G.val x) ef).injective
      (e₂.symm.injective ((h z).symm.trans (hzw.trans (h w)))))
  have _ : IsIso ((stalkₓ x).map e.hom) := ((stalkₓ x).mapIso e).isIso_hom
  exact (congrArg Mono ((stalkₓ x).map_comp (f ▷ₓ G) e.hom)).mpr (mono_comp _ _)

/-- If a morphism is a monomorphism on the stalk at `x`, composing it with any morphism that is
zero on that stalk after precomposing with its kernel inclusion gives zero. -/
private theorem stalk_map_kernel_ι_comp_eq_zero
    {M N P : _root_.SheafOfModules.{u} X.ringCatSheaf} (f : M ⟶ N) (g : M ⟶ P) (x : X)
    [Mono ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map f)] :
    (AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map (kernel.ι f ≫ g) = 0 := by
  let T := AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x
  have : T.PreservesZeroMorphisms := stalkFunctor_preservesZeroMorphisms X x
  have hk : T.map (kernel.ι f) = 0 :=
    (cancel_mono (T.map f)).1 ((T.map_comp _ _).symm.trans
      ((congrArg T.map (kernel.condition f)).trans ((T.map_zero _ _).trans zero_comp.symm)))
  exact (T.map_comp _ _).trans ((congrArg (· ≫ T.map _) hk).trans zero_comp)

/-- An invertible module on a locally Noetherian scheme is quasi-coherent. -/
private theorem isQuasicoherent_of_isInvertible [IsLocallyNoetherian X]
    {L : _root_.SheafOfModules.{u} X.ringCatSheaf}
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L) :
    L.IsQuasicoherent := by
  let : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL
  have _ := DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X L
  exact (((DCAG.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X L).out 1 2 rfl rfl).mp
    inferInstance).1

/-- Tensoring on the right by an invertible module on a scheme is an equivalence. -/
private instance isEquivalence_tensorRight (L : _root_.SheafOfModules.{u} X.ringCatSheaf)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.sheaf.obj, X.sheaf.property⟩).flip.obj L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.sheaf.obj
    X.ringCatSheaf.property L

/-- The isomorphism `(F ⊗ L) ⊗ L⁻¹ ≅ F` for an invertible module `L`. -/
private def tensorTensorPowerNegOneIso (F L : _root_.SheafOfModules.{u} X.ringCatSheaf)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    (F ⊗ₓ L) ⊗ₓ DCAG.SheafOfModules.TensorPower.tensorPower X.sheaf.obj X.ringCatSheaf.property L
      (-1) ≅ F :=
  tensorProductAssociator X.sheaf.obj X.ringCatSheaf.property F L _ ≪≫
    tensorProductIso X.sheaf.obj X.ringCatSheaf.property (Iso.refl F)
      (tensorProductIso X.sheaf.obj X.ringCatSheaf.property
        (DCAG.SheafOfModules.TensorPower.tensorPowerOneIso X.sheaf.obj X.ringCatSheaf.property
          L).symm (Iso.refl _) ≪≫
          tensorPowerMulIsoNegOne X.sheaf.obj X.ringCatSheaf.property L) ≪≫
    tensorProductRightUnitor X.sheaf.obj X.ringCatSheaf.property F

/-- Let `W` be invertible and `B ⊗ W ≅ F`. A morphism from a quasi-coherent module to `B` which is
zero on the stalks at the associated points of `F` is zero. -/
private theorem eq_zero_of_stalk_eq_zero_at_associated_tensor
    [IsLocallyNoetherian X] {A B F W : _root_.SheafOfModules.{u} X.ringCatSheaf}
    [hA : A.IsQuasicoherent] [F.IsQuasicoherent]
    (hW : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property W)
    (e : B ⊗ₓ W ≅ F) (f : A ⟶ B)
    (hf : ∀ x ∈ DCAG.Divisors.associatedPoints F, (stalkₓ x).map f = 0) : f = 0 := by
  let Q : _root_.SheafOfModules.{u} X.ringCatSheaf ⥤ _root_.SheafOfModules.{u} X.ringCatSheaf :=
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj W
  let : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property W := hW
  have : (Q.obj A).IsQuasicoherent := @AlgebraicGeometry.tensorSheaf_isQuasicoherent
    X.toRingedSpace A W hA (isQuasicoherent_of_isInvertible X hW)
  have : Q.IsEquivalence :=
    DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.sheaf.obj
      X.ringCatSheaf.property W
  let e' : Q.obj B ≅ F := e
  have hz : Q.map f ≫ e'.hom = 0 :=
    eq_zero_of_stalk_eq_zero_at_associated X _ fun x hx =>
      ((stalkₓ x).map_comp (Q.map f) e'.hom).trans
        ((congrArg (· ≫ (stalkₓ x).map e'.hom)
          (stalk_tensorRight_map_eq_zero X f W x (hf x hx))).trans zero_comp)
  have hq : Q.map f = 0 := (cancel_mono e'.hom).1 (hz.trans zero_comp.symm)
  exact Q.map_injective (hq.trans (Q.map_zero _ _).symm)

/-- The generic point of an irreducible component of a locally Noetherian scheme does not lie in a
closed nowhere dense subset. -/
theorem genericPoint_not_mem_closed_nowhereDense
    [IsLocallyNoetherian X] {Z T : Set X} {x : X}
    (hZ : Z ∈ irreducibleComponents X) (hx : IsGenericPoint x Z)
    (hT : IsClosed T) (hT' : IsNowhereDense T) : x ∉ T := by
  intro hxT
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) (by trivial)
  have : IsAffine U.toScheme := hU
  have : IsLocallyNoetherian U.toScheme := inferInstance
  have : IsNoetherianRing Γ(X, U) :=
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  have hZU : Subtype.val ⁻¹' Z ∈ irreducibleComponents U :=
    preimage_mem_irreducibleComponents hZ U.isOpenEmbedding
      ⟨x, hx.mem, ⟨⟨x, hxU⟩, rfl⟩⟩
  obtain ⟨V, hV, hVne, hVZ⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hZU
  have hVT : Subtype.val '' V ⊆ T := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hx.mem_closed_set_iff hT).1 hxT (hVZ hy)
  have hVo : IsOpen (Subtype.val '' V : Set X) := U.isOpenEmbedding.isOpenMap _ hV
  have hVi : Subtype.val '' V ⊆ interior T := interior_maximal hVT hVo
  rw [hT.isNowhereDense_iff.mp hT'] at hVi
  exact (hVne.image Subtype.val).ne_empty (Set.eq_empty_of_subset_empty hVi)

private theorem associated_not_mem_denominatorBadLocus
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L)
    [IsLocallyNoetherian X]
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hs : IsRegularMeromorphicSection X.sheaf L s)
    [F.IsCoherent] (hF : HasNoEmbeddedAssociatedPoints F)
    (hSupp : (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules F).supp = Set.univ)
    (x : X) (hx : x ∈ DCAG.Divisors.associatedPoints F) : x ∉ denominatorBadLocus X L s := by
  have hfull : SheafOfModules.supp F = Set.univ := by
    rw [← SheafOfModules.supp_eq_moduleSheaf_supp]
    exact hSupp
  have hg : ∃ Z ∈ irreducibleComponents (↥(SheafOfModules.supp F)),
      IsGenericPoint x (Subtype.val '' Z) := by
    by_contra h
    exact hF x ((isEmbeddedAssociatedPoint_iff_not_genericPoint X F x).2 ⟨hx, h⟩)
  rw [hfull] at hg
  obtain ⟨Z, hZ, hxZ⟩ := hg
  have hZ' : Subtype.val '' Z ∈ irreducibleComponents X := by
    let e := Homeomorph.Set.univ X
    exact image_mem_irreducibleComponents_of_isPreirreducible_fiber e
      e.continuous e.isOpenMap (fun y => Set.Subsingleton.isPreirreducible
        (fun a ha b hb => e.injective (ha.trans hb.symm))) e.surjective hZ
  exact genericPoint_not_mem_closed_nowhereDense X hZ' hxZ
    (denominatorBadLocus_isClosed X L s hL) (denominatorBadLocus_isNowhereDense X L s hL hs)


/-- At an associated point of `F`, the action and the multiplication by `s` are injective on
stalks. -/
private theorem mono_stalk_action_and_sectionTensor
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L)
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hs : IsRegularMeromorphicSection X.sheaf L s)
    {x : X} (hx : x ∉ denominatorBadLocus X L s) :
    Mono ((stalkₓ x).map (denominatorIdealAction X L F s)) ∧
      Mono ((stalkₓ x).map (denominatorIdealSectionTensor X L F s)) := by
  have hiso {A B : _root_.SheafOfModules.{u} X.ringCatSheaf} (f : A ⟶ B) [Mono f]
      (h : x ∉ (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules (cokernel f)).supp) :
      IsIso ((stalkₓ x).map f) := by
    have := stalk_mono X f x
    have := (notMem_supp_cokernel_iff X f x).1 h
    exact isIso_of_mono_of_epi _
  have := denominatorIdeal_inclusion_mono X L s hL
  have := denominatorIdeal_section_mono X L s hL hs
  exact ⟨mono_stalk_tensorMap_comp X _ F
      (tensorProductLeftUnitor X.sheaf.obj X.ringCatSheaf.property F) x
      (hiso (denominatorIdealι X L s) fun h => hx (Or.inl h)),
    mono_stalk_tensorMap_comp X _ F
      (tensorProductBraiding X.sheaf.obj X.ringCatSheaf.property L F) x
      (hiso (denominatorIdealMul X L s) fun h => hx (Or.inr h))⟩

/-- Let `a : A ⟶ F` and `m : A ⟶ B` be morphisms of quasi-coherent modules which are injective on
the stalks at the associated points of `F`, and let `B ⊗ W ≅ F` with `W` invertible. Then `m` is
zero on the kernel of `a`, and the map to the image of `a` is zero on the kernel of `m`. -/
private theorem kernel_compositions_eq_zero
    [IsLocallyNoetherian X] {A B F W : _root_.SheafOfModules.{u} X.ringCatSheaf}
    (hA : A.IsQuasicoherent) (hB : B.IsQuasicoherent) (hF : F.IsQuasicoherent)
    (hW : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property W)
    (e : B ⊗ₓ W ≅ F) (a : A ⟶ F) (m : A ⟶ B)
    (hmono : ∀ x ∈ DCAG.Divisors.associatedPoints F,
      Mono ((stalkₓ x).map a) ∧ Mono ((stalkₓ x).map m)) :
    kernel.ι a ≫ m = 0 ∧ kernel.ι m ≫ Abelian.factorThruImage a = 0 := by
  have : (kernel a).IsQuasicoherent := isQuasicoherent_kernel a
  have : (kernel m).IsQuasicoherent := isQuasicoherent_kernel m
  refine ⟨eq_zero_of_stalk_eq_zero_at_associated_tensor X hW e _ fun x hx => ?_,
    (cancel_mono (Abelian.image.ι a)).1 ?_⟩
  · have := (hmono x hx).1
    exact stalk_map_kernel_ι_comp_eq_zero X _ _ x
  · rw [Category.assoc, Abelian.image.fac, zero_comp]
    refine eq_zero_of_stalk_eq_zero_at_associated X _ fun x hx => ?_
    have := (hmono x hx).2
    exact stalk_map_kernel_ι_comp_eq_zero X _ _ x

/-- The two canonical maps out of `I ⊗ F` have the same kernel. -/
private theorem kernel_action_and_sectionTensor
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L)
    [IsLocallyNoetherian X]
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hs : IsRegularMeromorphicSection X.sheaf L s)
    [F.IsCoherent] (hF : HasNoEmbeddedAssociatedPoints F)
    (hSupp : (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules F).supp = Set.univ) :
    kernel.ι (denominatorIdealAction X L F s) ≫ denominatorIdealSectionTensor X L F s = 0 ∧
      kernel.ι (denominatorIdealSectionTensor X L F s) ≫
        Abelian.factorThruImage (denominatorIdealAction X L F s) = 0 := by
  have hFq : F.IsQuasicoherent :=
    (((DCAG.AlgebraicGeometry.CoherenceCriteria.coherent_tfae X F).out 1 2 rfl rfl).mp
      inferInstance).1
  exact kernel_compositions_eq_zero X
    (@AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace _ _
      (denominatorIdeal_isQuasicoherent X L s hL) hFq)
    (@AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace _ _ hFq
      (isQuasicoherent_of_isInvertible X hL)) hFq
    (DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.sheaf.obj X.ringCatSheaf.property L
      (-1))
    (tensorTensorPowerNegOneIso X F L) _ _ fun x hx =>
      mono_stalk_action_and_sectionTensor X L F s hL hs
        (associated_not_mem_denominatorBadLocus X L F s hL hs hF hSupp x hx)

/-- The canonical section action, specified by its value on local products. -/
@[stacks 02P2 "the second canonical map"]
noncomputable def denominatorIdealTimesModuleMul
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L)
    [IsLocallyNoetherian X]
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hs : IsRegularMeromorphicSection X.sheaf L s)
    [F.IsCoherent]
    (hF : HasNoEmbeddedAssociatedPoints F)
    (hSupp : (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules F).supp = Set.univ) :
      { f : denominatorIdealTimesModule X L F s ⟶ F ⊗ₓ L //
        Abelian.factorThruImage (denominatorIdealAction X L F s) ≫ f =
          denominatorIdealSectionTensor X L F s } := by
    exact ⟨(Abelian.coimageIsoImage (denominatorIdealAction X L F s)).inv ≫
        cokernel.desc (kernel.ι (denominatorIdealAction X L F s))
          (denominatorIdealSectionTensor X L F s)
        (by exact (kernel_action_and_sectionTensor X L F s hL hs hF hSupp).1),
      by exact factorThruImage_imageDesc _ _ _⟩

/-- The inclusion `I F ⟶ F` is a monomorphism ([Stacks, Tag 02P2]). -/
@[stacks 02P2 "injectivity of the first map"]
theorem denominatorIdealTimesModuleι_mono
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L) :
    Mono (denominatorIdealTimesModuleι X L F s) :=
  (Abelian.imageStrongEpiMonoFactorisation (denominatorIdealAction X L F s)).m_mono

/-- Under the hypotheses of `denominatorIdealTimesModuleMul`, the second canonical map
`I F ⟶ F ⊗ L` is a monomorphism. -/
@[stacks 02P2 "injectivity of the second map"]
theorem denominatorIdealTimesModuleMul_mono
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L)
    [IsLocallyNoetherian X]
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hs : IsRegularMeromorphicSection X.sheaf L s)
    [F.IsCoherent]
    (hF : HasNoEmbeddedAssociatedPoints F)
    (hSupp : (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules F).supp = Set.univ) :
    Mono (denominatorIdealTimesModuleMul X L F s hL hs hF hSupp).val :=
  mono_imageDesc _ _
    (kernel_action_and_sectionTensor X L F s hL hs hF hSupp).1
    (kernel_action_and_sectionTensor X L F s hL hs hF hSupp).2

/-- The cokernel of the inclusion `I F ⟶ F` is supported on `denominatorBadLocus X L s`. -/
@[stacks 02P2 "support of the first cokernel"]
theorem denominatorIdealTimesModuleι_cokernel_support
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L) :
      (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules
        (cokernel (denominatorIdealTimesModuleι X L F s))).supp ⊆
      denominatorBadLocus X L s := by
  intro x hx
  by_contra hnot
  have := (notMem_supp_cokernel_iff X (denominatorIdealι X L s) x).1 fun h => hnot (Or.inl h)
  exact notMem_supp_cokernel_of_comp_eq X (Abelian.factorThruImage _)
    (denominatorIdealTimesModuleι X L F s) (denominatorIdealAction X L F s) (Abelian.image.fac _) x
    (epi_stalk_tensorMap_comp X (denominatorIdealι X L s)
      (tensorProductLeftUnitor X.sheaf.obj X.ringCatSheaf.property F) x) hx

/-- Under the hypotheses of `denominatorIdealTimesModuleMul`, the cokernel of the second
canonical map `I F ⟶ F ⊗ L` is supported on `denominatorBadLocus X L s`. -/
@[stacks 02P2 "support of the second cokernel"]
theorem denominatorIdealTimesModuleMul_cokernel_supp
    (L F : SheafOfModules.{u} X.ringCatSheaf)
    (s : MeromorphicSection X.sheaf L)
    [IsLocallyNoetherian X]
    (hL : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (hs : IsRegularMeromorphicSection X.sheaf L s)
    [F.IsCoherent]
    (hF : HasNoEmbeddedAssociatedPoints F)
    (hSupp : (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules F).supp = Set.univ) :
    (AlgebraicGeometry.SheafOfModules.moduleSheafOfModules
      (cokernel (denominatorIdealTimesModuleMul X L F s hL hs hF hSupp).val)).supp ⊆
      denominatorBadLocus X L s := by
  intro x hx
  by_contra hnot
  have := (notMem_supp_cokernel_iff X (denominatorIdealMul X L s) x).1 fun h => hnot (Or.inr h)
  exact notMem_supp_cokernel_of_comp_eq X (Abelian.factorThruImage _) _ _
    (denominatorIdealTimesModuleMul X L F s hL hs hF hSupp).property x
    (epi_stalk_tensorMap_comp X (denominatorIdealMul X L s)
      (tensorProductBraiding X.sheaf.obj X.ringCatSheaf.property L F) x) hx


end AlgebraicGeometry

end
