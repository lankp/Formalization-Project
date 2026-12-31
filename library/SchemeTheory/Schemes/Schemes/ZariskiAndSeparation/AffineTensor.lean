/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Schemes/ZariskiAndSeparation/AffineTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.QuasiCoherent.TensorProduct
public import SchemeTheory.Schemes.QuasiCoherentSheaves.Basic

/-!
# Tensor products of associated sheaves on an affine scheme

For modules `M` and `N` over a commutative ring `R`, the sheaf associated to `M ⊗_R N` is the tensor
product of the sheaves associated to `M` and `N`. The isomorphism of presheaves `𝒪 ⊗_R (M ⊗_R N) ≅
(𝒪 ⊗_R M) ⊗_𝒪 (𝒪 ⊗_R N)` is sheafified and carried to `M̃` and `Ñ`.

## Main definitions

* `AlgebraicGeometry.specTensorSheaf`: the tensor product of two modules on `Spec R`.
* `AlgebraicGeometry.tildeTensorIso`: the isomorphism `(M ⊗_R N)~ ≅ M̃ ⊗ Ñ`.

## Main results

* `AlgebraicGeometry.tildeTensorIso_hom_tmul`: the isomorphism on the global section `m ⊗ n`.
* `AlgebraicGeometry.tildeTensorIso_natural`: the isomorphism is natural in `M` and `N`.

## References

* [Stacks Project, Tag 01I8](https://stacks.math.columbia.edu/tag/01I8)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open DCAG.AssociatedSheaf

namespace AlgebraicGeometry

-- The projections of a sheaf of modules over `(Spec R).ringCatSheaf` need `TopCat.Sheaf` unfolded.
attribute [local implicit_reducible] TopCat.Sheaf AlgebraicGeometry.Scheme.Modules

universe u

/-- The structure presheaf of `Spec R` is a sheaf of rings. -/
theorem isSheaf_specStructureRingPresheaf (R : CommRingCat.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(Spec R))
      (DCAG.ringPresheaf (Spec R).presheaf) :=
  (Spec R).ringCatSheaf.2

/-- The structure sheaf of `Spec R` as a sheaf of commutative rings.  An abbreviation, so that its
presheaf is found by unfolding. -/
abbrev specRingSheaf (R : CommRingCat.{u}) :
    Sheaf (Opens.grothendieckTopology ↥(Spec R)) CommRingCat.{u} :=
  ⟨(Spec R).presheaf, Presheaf.isSheaf_of_isSheaf_comp _ (Spec R).presheaf
    (forget₂ CommRingCat RingCat) (isSheaf_specStructureRingPresheaf R)⟩

/-- The tensor product of the sections of two modules on `Spec R`, as a presheaf of modules.  An
abbreviation, so that the lemmas on `PresheafOfModules.tensorObj` apply. -/
abbrev specTensorPresheaf (R : CommRingCat.{u}) (F G : (Spec R).Modules) :
    PresheafOfModules.{u} (DCAG.ringPresheaf (Spec R).presheaf) :=
  (PresheafOfModules.tensorObj (O := (Spec R).presheaf) (F.val) (G.val))

/-- The tensor product of two modules on `Spec R`, the sheafification of the tensor product of
their sections.  An abbreviation, so that the lemmas on `sheafTensor` apply. -/
@[sga "4 IV 12.7" "special case"]
abbrev specTensorSheaf (R : CommRingCat.{u}) (F G : (Spec R).Modules) : (Spec R).Modules :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor (specRingSheaf R)).obj F).obj G

/-- The unit of sheafification is natural, on sections. -/
private lemma sheafify_map_apply (X : RingedSpace.{u, u})
    (P Q : PresheafOfModules.{u} (DCAG.ringPresheaf X.presheaf))
    (f : P ⟶ Q) (U : (Opens X)ᵒᵖ) (x : P.obj U) :
    (((DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf
      (structureSheafRing X).property).map f).val.app U)
        ((DCAG.SheafOfModules.TensorSheafification.toSheafify X.presheaf
          (structureSheafRing X).property P).app U x) =
    (DCAG.SheafOfModules.TensorSheafification.toSheafify X.presheaf
      (structureSheafRing X).property Q).app U (f.app U x) :=
  congrArg (fun g ↦ g.app U x)
    ((DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction X.presheaf
      (structureSheafRing X).property).unit.naturality f).symm

/-- The unit of the sheafification in the tensor product on `Spec R` is natural, on sections. -/
private lemma sheafification_map_unit_apply (R : CommRingCat.{u})
    {P Q : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (specRingSheaf R)).obj}
    (f : P ⟶ Q) (U : (Opens ↥(Spec R))ᵒᵖ) (x : P.obj U) :
    ((DCAG.SheafOfModules.Tensor.sheafification (specRingSheaf R)).map f).val.app U
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          (specRingSheaf R)).unit.app P).app U x) =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
        (specRingSheaf R)).unit.app Q).app U (f.app U x) :=
  congrArg (fun g ↦ g.app U x)
    ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      (specRingSheaf R)).unit.naturality f).symm

/-- On sections, `sheafificationIso` carries the unit of Mathlib's sheafification to the unit of
the sheafification in the tensor product on `Spec R`. -/
private lemma sheafificationIso_hom_app_unit_apply (R : CommRingCat.{u})
    (P : PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (specRingSheaf R)).obj)
    (U : (Opens ↥(Spec R))ᵒᵖ) (x : P.obj U) :
    ((DCAG.SheafOfModules.Tensor.sheafificationIso (specRingSheaf R)).hom.app P).val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf (specRingSheaf R)).obj)).unit.app P).app U x) =
      ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
        (specRingSheaf R)).unit.app P).app U x := by
  rw [DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction_unit_app_app_apply,
    ← DCAG.SheafOfModules.Tensor.unit_comp_sheafificationIso_hom_app]
  rfl

/-- The tensor product `f ⊗ g` of morphisms of presheaves sends `x ⊗ y` to `f x ⊗ g y`. -/
private lemma tensorHom_tmul (X : RingedSpace.{u, u})
    {F F' G G' : PresheafOfModules.{u}
      (DCAG.ringPresheaf X.presheaf)}
    (f : F ⟶ F') (g : G ⟶ G') (U : (Opens X)ᵒᵖ) (x : F.obj U) (y : G.obj U) :
    ((PresheafOfModulesOfCommRing.Monoidal.tensorHom (R := X.presheaf) f g).app U)
      (TensorProduct.tmul (X.presheaf.obj U) x y) =
    TensorProduct.tmul (X.presheaf.obj U) (f.app U x) (g.app U y) := rfl

/-- The adjoint of a morphism `M̃ ⟶ F` is its value on the global sections of the elements of
`M`. -/
private lemma homEquiv_apply (R : CommRingCat.{u}) (M : ModuleCat.{u} R)
    (F : (Spec R).Modules) (f : tilde M ⟶ F) (m : M) :
    (((tilde.adjunction (R := R)).homEquiv M F) f).hom m =
      (f.val.app (op ⊤)) ((tilde.toOpen M ⊤).hom m) := rfl

/-- The global section of `M̃` of an element of `M` is natural in `M`. -/
private lemma tilde_map_toOpen_top (R : CommRingCat.{u}) {M M' : ModuleCat.{u} R} (f : M ⟶ M')
    (m : M) :
    ((tilde.map f).val.app (op ⊤)).hom ((tilde.toOpen M ⊤).hom m) =
      (tilde.toOpen M' ⊤).hom (f.hom m) := by
  change ((modulesSpecToSheaf.map (tilde.map f)).hom.app (op ⊤)).hom _ = _
  exact congrArg (fun k ↦ k.hom m) (tilde.toOpen_map_app f ⊤)

/-- Over an open, the base change of `M ⊗_R N` is the tensor product of the base changes. -/
private noncomputable def associatedPresheafTensorIsoAt (R : CommRingCat.{u})
    (X : RingedSpace.{u, u}) (α : R →+* X.presheaf.obj (op ⊤)) (U : Opens X)
    (M N : ModuleCat.{u} R) :
    (associatedPresheaf X α (M ⊗ N)).obj (op U) ≅
      ((PresheafOfModules.tensorObj (O := X.presheaf) ((associatedPresheaf X α
        M)) ((associatedPresheaf X α N)))).obj (op U) := by
  let S : Type u := R
  let A : Type u := X.presheaf.obj (op U)
  let M₀ := (constantModulePresheaf X M).obj (op U)
  let N₀ := (constantModulePresheaf X N).obj (op U)
  letI : Algebra S A := ((globalSectionsMap X α).app (op U)).hom.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.distribBaseChange S A M₀ N₀).toModuleIso

/-- The isomorphism of presheaves `𝒪 ⊗_R (M ⊗_R N) ≅ (𝒪 ⊗_R M) ⊗_𝒪 (𝒪 ⊗_R N)`. -/
private noncomputable def associatedPresheafTensorIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    associatedPresheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom
        (M ⊗ N) ≅
      PresheafOfModules.tensorObj (O := (Spec R).presheaf)
        (associatedPresheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom M)
        (associatedPresheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom N) := by
  let X := (Spec R).toRingedSpace
  let α := (Scheme.ΓSpecIso R).inv.hom
  refine PresheafOfModules.isoMk (fun U ↦ associatedPresheafTensorIsoAt R X α U.unop M N)
    (fun {U V} i ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg (fun t ↦ t + _) hx).trans
      ((congrArg (fun t ↦ _ + t) hy).trans (map_add _ x y).symm))
  | tmul a z =>
    let := ((globalSectionsMap X α).app U).hom.toAlgebra
    let : Module ↑((constantRingPresheaf X ↑R).obj U) (TensorProduct ↑R ↑M ↑N) :=
      inferInstanceAs (Module ↑((constantRingPresheaf X ↑R).obj U)
        ↑((constantModulePresheaf X (M ⊗ N)).obj U))
    induction z using TensorProduct.inductionOn with
    | add z w hz hw =>
      exact ((congrArg _ (TensorProduct.tmul_add a z w)).trans ((map_add _ _ _).trans
        ((congrArg (fun t ↦ t + _) hz).trans ((congrArg (fun t ↦ _ + t) hw).trans
          (map_add _ _ _).symm)))).trans (congrArg _ (TensorProduct.tmul_add a z w)).symm
    | tmul m n => with_unfolding_all rfl

/-- The isomorphism `associatedPresheafTensorIso` after sheafification. -/
private noncomputable def associatedSheafTensorIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom (M ⊗ N) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor (specRingSheaf R)).obj
        (associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom M)).obj
        (associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom N) := by
  let X := (Spec R).toRingedSpace
  let α := (Scheme.ΓSpecIso R).inv.hom
  let h := associatedPresheafTensorIso R M N
  letI : HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite _ _
  letI : (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  let h𝒪 := (structureSheafRing X).property
  let η := DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf h𝒪
  exact η.mapIso h ≪≫ DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso X.presheaf
    h𝒪 (associatedPresheaf X α M) (associatedPresheaf X α N) ≪≫
    (DCAG.SheafOfModules.Tensor.sheafTensorObjIso (specRingSheaf R) _ _).symm

private theorem associatedSheafTensorIso_tmul_tensorUnitSection_aux {R : CommRingCat.{u}}
    {M N : ModuleCat.{u} R} {m : M} {n : N} :
    let X := (Spec R).toRingedSpace
    ∀ (h𝒪 : Presheaf.IsSheaf (Opens.grothendieckTopology ↑↑X.toPresheafedSpace)
      (structureSheafRing X).obj),
    let _ : Module ↑((Spec R).toRingedSpace.presheaf.obj (op ⊤))
      ↑((associatedSheaf (Spec R).toRingedSpace (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv)
                M).val.obj
          (op ⊤)) :=
            ((associatedSheaf (Spec R).toRingedSpace (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv)
            M).val.obj
      (op ⊤)).isModule
    let _this : Module ↑((Spec R).toRingedSpace.presheaf.obj (op ⊤))
      ↑((associatedSheaf (Spec R).toRingedSpace (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv)
                N).val.obj
          (op ⊤)) :=
            ((associatedSheaf (Spec R).toRingedSpace (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv)
            N).val.obj
      (op ⊤)).isModule
    let _u := DCAG.SheafOfModules.TensorSheafification.tensorUnitMap X.presheaf h𝒪
      (associatedPresheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom M)
      (associatedPresheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom N)
    (ConcreteCategory.hom ((associatedSheafTensorIso R M N).hom.val.app (op ⊤)))
        (tensorUnitSection (Spec R).toRingedSpace (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv)
          (M ⊗ N) (op ⊤) (m ⊗ₜ[↑R] n)) =
      (ConcreteCategory.hom
          (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
                      (specRingSheaf R)).unit.app
                (PresheafOfModulesOfCommRing.Monoidal.tensorObj
                  (associatedSheaf (Spec R).toRingedSpace
                      (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv) M).val
                  (associatedSheaf (Spec R).toRingedSpace
                      (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv) N).val)).app
            (op ⊤)))
        (tensorUnitSection (Spec R).toRingedSpace (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv)
            M (op ⊤) m ⊗ₜ[↑((Spec R).toRingedSpace.presheaf.obj (op ⊤))]
          tensorUnitSection (Spec R).toRingedSpace (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv)
            N (op ⊤) n) := by
  intro X h𝒪 _ this u
  let P := associatedPresheaf (Spec R).toRingedSpace
    (Scheme.ΓSpecIso R).inv.hom (M ⊗ N)
  let Q := PresheafOfModules.tensorObj (O := X.presheaf)
    (associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom M).val
    (associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom N).val
  let x : P.obj (op ⊤) :=
    let : Algebra R ((Spec R).toRingedSpace.presheaf.obj (op ⊤)) :=
      ((globalSectionsMap (Spec R).toRingedSpace
        (Scheme.ΓSpecIso R).inv.hom).app (op ⊤)).hom.toAlgebra
    (1 : (Spec R).toRingedSpace.presheaf.obj (op ⊤)) ⊗ₜ[R] TensorProduct.tmul R m n
  have hq : u.app (op ⊤) ((associatedPresheafTensorIso R M N).hom.app (op ⊤) x) =
      TensorProduct.tmul ((Spec R).toRingedSpace.presheaf.obj (op ⊤))
        (tensorUnitSection (X := (Spec R).toRingedSpace)
          (Scheme.ΓSpecIso R).inv.hom M (op ⊤) m)
        (tensorUnitSection (X := (Spec R).toRingedSpace)
          (Scheme.ΓSpecIso R).inv.hom N (op ⊤) n) := by
    with_unfolding_all rfl
  have h1 := sheafify_map_apply X _ _ (associatedPresheafTensorIso R M N).hom (op ⊤) x
  have h2 := sheafify_map_apply X _ _ u (op ⊤)
    ((associatedPresheafTensorIso R M N).hom.app (op ⊤) x)
  rw [hq] at h2
  exact (congrArg (fun y ↦
      ((DCAG.SheafOfModules.Tensor.sheafificationIso (specRingSheaf R)).hom.app Q).val.app
        (op ⊤) y)
    ((congrArg (fun y ↦
      ((DCAG.SheafOfModules.TensorSheafification.sheafify X.presheaf h𝒪).map u).val.app
        (op ⊤) y) h1).trans h2)).trans
    (sheafificationIso_hom_app_unit_apply R Q (op ⊤) _)

/-- The isomorphism `associatedSheafTensorIso` sends the global section of `m ⊗ n` to the tensor
product of those of `m` and `n`. -/
private lemma associatedSheafTensorIso_tmul_tensorUnitSection
    (R : CommRingCat.{u}) (M N : ModuleCat.{u} R) (m : M) (n : N) :
    ((associatedSheafTensorIso R M N).hom.val.app (op ⊤))
        (tensorUnitSection (X := (Spec R).toRingedSpace)
          (Scheme.ΓSpecIso R).inv.hom (M ⊗ N) (op ⊤)
          (TensorProduct.tmul R m n)) =
      (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
          (PresheafOfModulesOfCommRing.Monoidal.tensorObj
            (associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom M).val
            (associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom N).val)).app
        (op ⊤))
        (TensorProduct.tmul ((Spec R).toRingedSpace.presheaf.obj (op ⊤))
          (tensorUnitSection (X := (Spec R).toRingedSpace)
            (Scheme.ΓSpecIso R).inv.hom M (op ⊤) m)
          (tensorUnitSection (X := (Spec R).toRingedSpace)
            (Scheme.ΓSpecIso R).inv.hom N (op ⊤) n)) := by
  let X := (Spec R).toRingedSpace
  let h𝒪 := (structureSheafRing X).property
  let : Module ↑((Spec R).toRingedSpace.presheaf.obj (op ⊤))
      ↑((associatedSheaf (Spec R).toRingedSpace
        (Scheme.ΓSpecIso R).inv.hom M).val.obj (op ⊤)) :=
    ((associatedSheaf (Spec R).toRingedSpace
      (Scheme.ΓSpecIso R).inv.hom M).val.obj (op ⊤)).isModule
  let : Module ↑((Spec R).toRingedSpace.presheaf.obj (op ⊤))
      ↑((associatedSheaf (Spec R).toRingedSpace
        (Scheme.ΓSpecIso R).inv.hom N).val.obj (op ⊤)) :=
    ((associatedSheaf (Spec R).toRingedSpace
      (Scheme.ΓSpecIso R).inv.hom N).val.obj (op ⊤)).isModule
  let P := associatedPresheaf (Spec R).toRingedSpace
    (Scheme.ΓSpecIso R).inv.hom (M ⊗ N)
  let u := DCAG.SheafOfModules.TensorSheafification.tensorUnitMap X.presheaf h𝒪
    (associatedPresheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom M)
    (associatedPresheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom N)
  let Q := PresheafOfModules.tensorObj (O := X.presheaf)
    (associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom M).val
    (associatedSheaf (Spec R).toRingedSpace (Scheme.ΓSpecIso R).inv.hom N).val
  let x : P.obj (op ⊤) :=
    let : Algebra R ((Spec R).toRingedSpace.presheaf.obj (op ⊤)) :=
      ((globalSectionsMap (Spec R).toRingedSpace
        (Scheme.ΓSpecIso R).inv.hom).app (op ⊤)).hom.toAlgebra
    (1 : (Spec R).toRingedSpace.presheaf.obj (op ⊤)) ⊗ₜ[R] TensorProduct.tmul R m n
  exact associatedSheafTensorIso_tmul_tensorUnitSection_aux h𝒪

/-- The isomorphism `associatedSheafTensorIso`, carried to the sheaves `M̃` and `Ñ`. -/
private noncomputable def tildeTensorComparison (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    tilde (M ⊗ N) ≅
      specTensorSheaf R (tilde M) (tilde N) := by
  let κ := (tildeAssociatedSheafNatIso R).val
  let X := (Spec R).toRingedSpace
  let h𝒪 := (structureSheafRing X).property
  let η := DCAG.SheafOfModules.Tensor.sheafification (specRingSheaf R)
  letI : MonoidalCategory
      (PresheafOfModules (structureSheafRing X).obj) := by
    change MonoidalCategory (PresheafOfModules
      (X.presheaf ⋙ forget₂ CommRingCat RingCat))
    infer_instance
  let hM := (SheafOfModules.forget (structureSheafRing X)).mapIso
    (κ.app M).symm
  let hN := (SheafOfModules.forget (structureSheafRing X)).mapIso
    (κ.app N).symm
  exact (κ.app (M ⊗ N)) ≪≫ associatedSheafTensorIso R M N ≪≫
    η.mapIso (MonoidalCategory.tensorIso hM hN)

/-- The isomorphism `tildeTensorComparison` on global sections. -/
private lemma tildeTensorComparison_hom_val_app_top_apply (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) (x : (tilde (M ⊗ N)).val.obj (op ⊤)) :
    ((tildeTensorComparison R M N).hom.val.app (op ⊤)) x =
      (((DCAG.SheafOfModules.Tensor.sheafification (specRingSheaf R)).map
        (PresheafOfModulesOfCommRing.Monoidal.tensorHom
          ((tildeAssociatedSheafNatIso R).val.inv.app M).val
          ((tildeAssociatedSheafNatIso R).val.inv.app N).val)).val.app (op ⊤))
        (((associatedSheafTensorIso R M N).hom.val.app (op ⊤))
          (((tildeAssociatedSheafNatIso R).val.hom.app (M ⊗ N)).val.app (op ⊤) x)) := rfl

/-- The inverse of `tildeAssociatedSheafNatIso` sends the global section of `m` to that of `M̃`. -/
private lemma tildeAssociatedSheafNatIso_inv_tensorUnitSection
    (R : CommRingCat.{u}) (M : ModuleCat.{u} R) (m : M) :
    (((tildeAssociatedSheafNatIso R).val.inv.app M).val.app (op ⊤))
        (tensorUnitSection (X := (Spec R).toRingedSpace)
          (Scheme.ΓSpecIso R).inv.hom M (op ⊤) m) =
      (tilde.toOpen M ⊤).hom m :=
  (congrArg (((tildeAssociatedSheafNatIso R).val.inv.app M).val.app (op ⊤))
    ((tildeAssociatedSheafNatIso R).property M m)).symm.trans
    congr(($((tildeAssociatedSheafNatIso R).val.hom_inv_id_app M)).val.app (op ⊤)
      ((tilde.toOpen M ⊤).hom m))

/-- The isomorphism `tildeTensorComparison` on the global section `m ⊗ n`. -/
private lemma tildeTensorComparison_hom_tmul (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) (m : M) (n : N) :
    (((tilde.adjunction (R := R)).homEquiv (M ⊗ N)
      (specTensorSheaf R (tilde M) (tilde N))) (tildeTensorComparison R M N).hom).hom
        (TensorProduct.tmul R m n) =
      (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
        (specTensorPresheaf R (tilde M) (tilde N))).app (.op ⊤)).hom
        (TensorProduct.tmul ((Spec R).presheaf.obj (.op ⊤))
          ((tilde.toOpen M ⊤).hom m) ((tilde.toOpen N ⊤).hom n)) := by
  refine (homEquiv_apply R (M ⊗ N) _ _ _).trans
    ((tildeTensorComparison_hom_val_app_top_apply R M N _).trans ?_)
  rw [(tildeAssociatedSheafNatIso R).property, associatedSheafTensorIso_tmul_tensorUnitSection]
  refine (sheafification_map_unit_apply R
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom
      ((tildeAssociatedSheafNatIso R).val.inv.app M).val
      ((tildeAssociatedSheafNatIso R).val.inv.app N).val)
    (op ⊤)
    (TensorProduct.tmul ((Spec R).toRingedSpace.presheaf.obj (op ⊤))
      (tensorUnitSection (X := (Spec R).toRingedSpace)
        (Scheme.ΓSpecIso R).inv.hom M (op ⊤) m)
      (tensorUnitSection (X := (Spec R).toRingedSpace)
        (Scheme.ΓSpecIso R).inv.hom N (op ⊤) n))).trans ?_
  refine congrArg _ ?_
  refine (tensorHom_tmul (Spec R).toRingedSpace
    ((tildeAssociatedSheafNatIso R).val.inv.app M).val
    ((tildeAssociatedSheafNatIso R).val.inv.app N).val (op ⊤) _ _).trans ?_
  exact congr($(tildeAssociatedSheafNatIso_inv_tensorUnitSection R M m) ⊗ₜ[
    ↑((Spec R).toRingedSpace.presheaf.obj (op ⊤))]
    $(tildeAssociatedSheafNatIso_inv_tensorUnitSection R N n))

private lemma exists_tildeTensorIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    ∃ e : tilde (M ⊗ N) ≅
        specTensorSheaf R (tilde M) (tilde N),
      ∀ (m : M) (n : N),
        (((tilde.adjunction (R := R)).homEquiv (M ⊗ N)
          (specTensorSheaf R (tilde M) (tilde N))) e.hom).hom
            (TensorProduct.tmul R m n) =
          (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
            (specTensorPresheaf R (tilde M) (tilde N))).app (.op ⊤)).hom
            (TensorProduct.tmul ((Spec R).presheaf.obj (.op ⊤))
              ((tilde.toOpen M ⊤).hom m) ((tilde.toOpen N ⊤).hom n)) :=
  ⟨tildeTensorComparison R M N, tildeTensorComparison_hom_tmul R M N⟩

/-- For `R`-modules `M` and `N`, the isomorphism `(M ⊗_R N)~ ≅ M̃ ⊗ Ñ`. -/
@[stacks 01I8 "tensor_product", ega "I 1.3.12" "(i)"]
noncomputable def tildeTensorIso (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) :
    tilde (M ⊗ N) ≅
      specTensorSheaf R (tilde M) (tilde N) :=
  Classical.choose (private_decl% (exists_tildeTensorIso R M N))

/-- The isomorphism `(M ⊗_R N)~ ≅ M̃ ⊗ Ñ` sends the global section of `m ⊗ n` to the tensor product
of those of `m` and `n`. -/
@[stacks 01I8 "tensor_product"]
theorem tildeTensorIso_hom_tmul (R : CommRingCat.{u})
    (M N : ModuleCat.{u} R) (m : M) (n : N) :
    (((tilde.adjunction (R := R)).homEquiv (M ⊗ N)
      (specTensorSheaf R (tilde M) (tilde N))) (tildeTensorIso R M N).hom).hom
        (TensorProduct.tmul R m n) =
      (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction (specRingSheaf R)).unit.app
        (specTensorPresheaf R (tilde M) (tilde N))).app (.op ⊤)).hom
        (TensorProduct.tmul ((Spec R).presheaf.obj (.op ⊤))
          ((tilde.toOpen M ⊤).hom m) ((tilde.toOpen N ⊤).hom n)) :=
  Classical.choose_spec (exists_tildeTensorIso R M N) m n

/-- The isomorphism `(M ⊗_R N)~ ≅ M̃ ⊗ Ñ` is natural in `M` and `N`. -/
@[stacks 01I8 "tensor_product"]
theorem tildeTensorIso_natural (R : CommRingCat.{u})
    {M M' N N' : ModuleCat.{u} R} (f : M ⟶ M') (g : N ⟶ N') :
    tilde.map (f ⊗ₘ g) ≫ (tildeTensorIso R M' N').hom =
      (tildeTensorIso R M N).hom ≫ tildeTensorSheafMap R f g := by
  let adj := tilde.adjunction (R := R)
  apply (adj.homEquiv (M ⊗ N)
    (specTensorSheaf R (tilde M') (tilde N'))).injective
  refine (adj.homEquiv_naturality_left (f ⊗ₘ g) (tildeTensorIso R M' N').hom).trans
    (Eq.trans ?_ (adj.homEquiv_naturality_right (tildeTensorIso R M N).hom
      (tildeTensorSheafMap R f g)).symm)
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [show (f ⊗ₘ g).hom (m ⊗ₜ[R] n) = f.hom m ⊗ₜ g.hom n from rfl, tildeTensorIso_hom_tmul,
    tildeTensorIso_hom_tmul]
  have h := sheafification_map_unit_apply R
    (PresheafOfModulesOfCommRing.Monoidal.tensorHom (tilde.map f).val (tilde.map g).val)
    (op ⊤) (TensorProduct.tmul ((Spec R).toRingedSpace.presheaf.obj (op ⊤))
      ((tilde.toOpen M ⊤).hom m) ((tilde.toOpen N ⊤).hom n))
  refine (congrArg (fun z ↦ ((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
      (specRingSheaf R)).unit.app (specTensorPresheaf R (tilde M') (tilde N'))).app (op ⊤) z)
    ?_).trans h.symm
  rw [← tilde_map_toOpen_top]
  exact congrArg _ (tilde_map_toOpen_top ..).symm

end AlgebraicGeometry
