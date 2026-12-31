/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/GlobalSectionsAndPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage

/-!
# Global sections of the direct image of a sheaf of modules

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi and `N` a sheaf of
`O_C`-modules. Then `Γ(D, f_* N) ≅ Γ(C, N)`, as modules over `Γ(D, O_D)`. Here `Γ(D, O_D)` acts on
`Γ(C, N)` through the homomorphism to `Γ(C, O_C)` that `f` induces.

Both sides are morphisms from the sheaf of rings, and `f^* O_D ≅ O_C`.

## Main definitions

* `DCAG.Cohomology.SiteModules.unitEnd`, `DCAG.Cohomology.SiteModules.unitEndEquiv`: the bijection
  between the global sections of a sheaf of rings `R` and the endomorphisms of the `R`-module `R`.
* `DCAG.Cohomology.SiteModules.globalSectionsRingHom`: the homomorphism `Γ(D, O_D) ⟶ Γ(C, O_C)`.
* `DCAG.Cohomology.SiteModules.globalSectionsPushforwardEquiv`: the bijection
  `Γ(D, f_* N) ≃ Γ(C, N)`.
* `DCAG.Cohomology.SiteModules.globalSectionsPushforwardIso`: the isomorphism of functors
  `Γ(D, f_* -) ≅ Γ(C, -)`.

## References

* [Stacks Project, Tag 0732](https://stacks.math.columbia.edu/tag/0732)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf CategoryTheory.Functor Opposite
open AlgebraicGeometry
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

namespace DCAG.Cohomology.SiteModules

universe w w' v u v' u'

/-! ### Global sections as endomorphisms of the free module of rank one -/

section Unit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})

/-- The right multiplication by a global section of `R`, as an endomorphism of the `R`-module
`R`. -/
def unitEnd (a : RingCat.sectionsSubring R.obj) :
    SheafOfModules.unit R ⟶ SheafOfModules.unit R :=
  ⟨{ app Z := ModuleCat.ofHom
        { toFun x := x * a.1 Z
          map_add' p q := add_mul p q (a.1 Z)
          map_smul' r x := mul_assoc r x (a.1 Z) }
     naturality := by
      intro Z Z' g
      ext
      change R.obj.map g (1 : R.obj.obj Z) * a.1 Z' = R.obj.map g (1 * a.1 Z)
      rw [one_mul, map_one, one_mul]
      exact (a.2 g).symm }⟩

/-- The endomorphism `unitEnd` on sections. -/
lemma unitEnd_app_apply (a : RingCat.sectionsSubring R.obj) (Z : Cᵒᵖ) (x : R.obj.obj Z) :
    (unitEnd R a).val.app Z x = x * a.1 Z := rfl

/-- The value at `1` of an endomorphism of the `R`-module `R`, as a global section of `R`. -/
def unitEndSection (h : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    RingCat.sectionsSubring R.obj :=
  ⟨fun Z ↦ h.val.app Z (1 : R.obj.obj Z), by
    intro Z Z' g
    exact (PresheafOfModules.naturality_apply h.val g (1 : R.obj.obj Z)).symm.trans
      (congrArg (h.val.app Z') ((R.obj.map g).hom.map_one))⟩

/-- The global sections of `R` are the endomorphisms of the `R`-module `R`. -/
def unitEndEquiv :
    (RingCat.sectionsSubring R.obj) ≃ (SheafOfModules.unit R ⟶ SheafOfModules.unit R) where
  toFun := unitEnd R
  invFun := unitEndSection R
  left_inv a := Subtype.ext (funext fun Z ↦ one_mul (a.1 Z))
  right_inv h := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Z
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (1 : R.obj.obj Z) * (unitEndSection R h).1 Z = (unitEndSection R h).1 Z
    exact one_mul _

/-- Two endomorphisms of the `R`-module `R` with the same value at `1` are equal. -/
private theorem unitEnd_ext {h h' : SheafOfModules.unit R ⟶ SheafOfModules.unit R}
    (H : ∀ Z, h.val.app Z (1 : R.obj.obj Z) = h'.val.app Z (1 : R.obj.obj Z)) :
    h = h' := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun Z ↦ ?_)
  exact ModuleCat.hom_ext (LinearMap.ext_ring (H Z))

/-- The multiplication by `1` is the identity. -/
lemma unitEnd_one : unitEnd R 1 = 𝟙 _ :=
  unitEnd_ext R fun Z ↦ one_mul (1 : R.obj.obj Z)

/-- The multiplication by `0` is zero. -/
lemma unitEnd_zero : unitEnd R 0 = 0 :=
  unitEnd_ext R fun Z ↦ mul_zero (1 : R.obj.obj Z)

/-- The right multiplication by `a * b` is the composition of those by `a` and by `b`. -/
lemma unitEnd_mul (a b : RingCat.sectionsSubring R.obj) :
    unitEnd R (a * b) = unitEnd R a ≫ unitEnd R b := by
  refine unitEnd_ext R fun Z ↦ ?_
  exact (mul_assoc (1 : R.obj.obj Z) (a.1 Z) (b.1 Z)).symm

/-- The multiplication by `a + b` is the sum of those by `a` and by `b`. -/
lemma unitEnd_add (a b : RingCat.sectionsSubring R.obj) :
    unitEnd R (a + b) = unitEnd R a + unitEnd R b := by
  refine unitEnd_ext R fun Z ↦ ?_
  exact mul_add (1 : R.obj.obj Z) (a.1 Z) (b.1 Z)

/-- An endomorphism is the multiplication by its value at `1`. -/
lemma unitEnd_unitEndSection (h : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    unitEnd R (unitEndSection R h) = h := (unitEndEquiv R).right_inv h

/-- The value at `1` of the multiplication by `a` is `a`. -/
lemma unitEndSection_unitEnd (a : RingCat.sectionsSubring R.obj) :
    unitEndSection R (unitEnd R a) = a := (unitEndEquiv R).left_inv a

/-- The value at `1` of the identity is `1`. -/
lemma unitEndSection_id : unitEndSection R (𝟙 _) = 1 := by
  rfl

/-- The value at `1` of the zero endomorphism is `0`. -/
lemma unitEndSection_zero : unitEndSection R 0 = 0 :=
  rfl

/-- The value at `1` of a composition is the product of the values. -/
lemma unitEndSection_comp (h k : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    unitEndSection R (h ≫ k) = unitEndSection R h * unitEndSection R k := by
  have e := unitEnd_mul R (unitEndSection R h) (unitEndSection R k)
  rw [unitEnd_unitEndSection, unitEnd_unitEndSection] at e
  rw [← e, unitEndSection_unitEnd]

/-- The value at `1` of a sum is the sum of the values. -/
lemma unitEndSection_add (h k : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    unitEndSection R (h + k) = unitEndSection R h + unitEndSection R k :=
  rfl

/-- Under `Hom(R, M) = Γ(C, M)`, the composition of `unitEnd R a` with a morphism is the multiple by
`a`. -/
lemma unitHomEquiv_unitEnd_comp {M : SheafOfModules.{w} R}
    (a : RingCat.sectionsSubring R.obj) (b : SheafOfModules.unit R ⟶ M) :
    SheafOfModules.unitHomEquiv M (unitEnd R a ≫ b) = a • SheafOfModules.unitHomEquiv M b := by
  apply Subtype.ext
  funext Z
  refine Eq.trans (congrArg (fun x : R.obj.obj Z ↦ b.val.app Z x) ?_)
    ((b.val.app Z).hom.map_smul (a.1 Z) (1 : R.obj.obj Z))
  change (1 : R.obj.obj Z) * a.1 Z = a.1 Z • (1 : R.obj.obj Z)
  rw [smul_eq_mul, one_mul, mul_one]

end Unit

/-! ### The ring map and the bijection on global sections -/

section RingedTopos

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : RingedToposHom X Y)

variable [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The inverse image of sheaves of modules along a morphism of ringed topoi is additive. -/
instance pullbackModules_additive : (f.pullbackModules).Additive :=
  (pullbackAdjPushforwardModules f).left_adjoint_additive

/-- The bijection between the morphisms `O_D ⟶ f_* N` and the morphisms `O_C ⟶ N`. -/
def pushforwardUnitHomEquiv (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
        (pushforwardModules f).obj N) ≃
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⟶ N) :=
  ((pullbackAdjPushforwardModules f).homEquiv _ N).symm.trans
    (pullbackModulesObjUnitIso f).symm.homFromEquiv

/-- The bijection `pushforwardUnitHomEquiv` is that of the adjunction, composed with
`O_C ≅ f^* O_D`. -/
lemma pushforwardUnitHomEquiv_apply
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (b : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (pushforwardModules f).obj N) :
    pushforwardUnitHomEquiv f N b = (pullbackModulesObjUnitIso f).hom ≫
      ((pullbackAdjPushforwardModules f).homEquiv _ N).symm b := rfl

/-- The endomorphism of `O_C` that corresponds to the inverse image of the multiplication by a
global section of `O_D`. -/
def pushforwardUnitEndMap
    (a : RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) :
    SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⟶
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  (pullbackModulesObjUnitIso f).hom ≫
    (f.pullbackModules).map (unitEnd (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) a) ≫
      (pullbackModulesObjUnitIso f).inv

/-- The bijection `pushforwardUnitHomEquiv` on the composition with a multiplication. -/
lemma pushforwardUnitHomEquiv_unitEnd_comp
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (a : RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj)
    (b : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (pushforwardModules f).obj N) :
    pushforwardUnitHomEquiv f N (unitEnd (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) a ≫ b) =
      pushforwardUnitEndMap f a ≫ pushforwardUnitHomEquiv f N b := by
  rw [pushforwardUnitHomEquiv_apply, pushforwardUnitHomEquiv_apply, pushforwardUnitEndMap,
    Adjunction.homEquiv_naturality_left_symm]
  simp

/-- The bijection `pushforwardUnitHomEquiv` is additive. -/
lemma pushforwardUnitHomEquiv_add
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (b b' : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (pushforwardModules f).obj N) :
    pushforwardUnitHomEquiv f N (b + b') =
      pushforwardUnitHomEquiv f N b + pushforwardUnitHomEquiv f N b' := by
  rw [pushforwardUnitHomEquiv_apply, pushforwardUnitHomEquiv_apply,
    pushforwardUnitHomEquiv_apply, Adjunction.homAddEquiv_symm_add, Preadditive.comp_add]

/-- The bijection `pushforwardUnitHomEquiv` is natural in the sheaf of modules. -/
lemma pushforwardUnitHomEquiv_comp
    {N N' : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
    (q : N ⟶ N')
    (b : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (pushforwardModules f).obj N) :
    pushforwardUnitHomEquiv f N' (b ≫ (pushforwardModules f).map q) =
      pushforwardUnitHomEquiv f N b ≫ q := by
  rw [pushforwardUnitHomEquiv_apply, pushforwardUnitHomEquiv_apply,
    Adjunction.homEquiv_naturality_right_symm, Category.assoc]

/-- The morphism `O_D ⟶ f_* O_C` that corresponds to the identity of `O_C`. -/
def pushforwardUnitSection :
    SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (pushforwardModules f).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  (pushforwardUnitHomEquiv f
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).symm (𝟙 _)

/-- The endomorphism `pushforwardUnitEndMap f a` corresponds to the composition of the
multiplication by `a` with `O_D ⟶ f_* O_C`. -/
lemma pushforwardUnitEndMap_eq
    (a : RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) :
    pushforwardUnitEndMap f a =
      pushforwardUnitHomEquiv f (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (unitEnd (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) a ≫ pushforwardUnitSection f) := by
  rw [pushforwardUnitHomEquiv_unitEnd_comp, pushforwardUnitSection, Equiv.apply_symm_apply,
    Category.comp_id]

/-- The endomorphism `pushforwardUnitEndMap` is additive in the global section. -/
lemma pushforwardUnitEndMap_add
    (a b : RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) :
    pushforwardUnitEndMap f (a + b) =
      pushforwardUnitEndMap f a + pushforwardUnitEndMap f b := by
  rw [pushforwardUnitEndMap_eq, pushforwardUnitEndMap_eq, pushforwardUnitEndMap_eq,
    unitEnd_add, Preadditive.add_comp, pushforwardUnitHomEquiv_add]

/-- The endomorphism `pushforwardUnitEndMap` for `0` is zero. -/
lemma pushforwardUnitEndMap_zero : pushforwardUnitEndMap f 0 = 0 := by
  rw [pushforwardUnitEndMap, unitEnd_zero, Functor.map_zero]
  simp

/-- The endomorphism `pushforwardUnitEndMap` for `1` is the identity. -/
lemma pushforwardUnitEndMap_one : pushforwardUnitEndMap f 1 = 𝟙 _ := by
  rw [pushforwardUnitEndMap, unitEnd_one, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.hom_inv_id]

/-- The endomorphism `pushforwardUnitEndMap` for a product is the composition. -/
lemma pushforwardUnitEndMap_mul
    (a b : RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) :
    pushforwardUnitEndMap f (a * b) =
      pushforwardUnitEndMap f a ≫ pushforwardUnitEndMap f b := by
  rw [pushforwardUnitEndMap, pushforwardUnitEndMap, pushforwardUnitEndMap, unitEnd_mul,
    CategoryTheory.Functor.map_comp]
  simp

/-- The homomorphism `Γ(D, O_D) ⟶ Γ(C, O_C)` that a morphism of ringed topoi induces. -/
def globalSectionsRingHom :
    RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj →+*
      RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj where
  toFun a := unitEndSection (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (pushforwardUnitEndMap f a)
  map_one' := by rw [pushforwardUnitEndMap_one, unitEndSection_id]
  map_mul' a b := by rw [pushforwardUnitEndMap_mul, unitEndSection_comp]
  map_zero' := by rw [pushforwardUnitEndMap_zero, unitEndSection_zero]
  map_add' a b := by rw [pushforwardUnitEndMap_add, unitEndSection_add]

/-- The multiplication by the image of `a` in `Γ(C, O_C)` is `pushforwardUnitEndMap f a`. -/
lemma unitEnd_globalSectionsRingHom
    (a : RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) :
    unitEnd (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (globalSectionsRingHom f a) =
      pushforwardUnitEndMap f a :=
  unitEnd_unitEndSection _ _

/-- The bijection `Γ(D, f_* N) ≃ Γ(C, N)`. -/
def globalSectionsPushforwardEquiv
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    ((pushforwardModules f).obj N).sections ≃ N.sections :=
  (SheafOfModules.unitHomEquiv ((pushforwardModules f).obj N)).symm.trans
    ((pushforwardUnitHomEquiv f N).trans (SheafOfModules.unitHomEquiv N))

/-- The bijection `globalSectionsPushforwardEquiv` in terms of morphisms from the sheaves of
rings. -/
lemma globalSectionsPushforwardEquiv_apply
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (s : ((pushforwardModules f).obj N).sections) :
    globalSectionsPushforwardEquiv f N s =
      SheafOfModules.unitHomEquiv N (pushforwardUnitHomEquiv f N
        ((SheafOfModules.unitHomEquiv ((pushforwardModules f).obj N)).symm s)) := rfl

/-- The bijection `globalSectionsPushforwardEquiv` is additive. -/
lemma globalSectionsPushforwardEquiv_add
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (s t : ((pushforwardModules f).obj N).sections) :
    globalSectionsPushforwardEquiv f N (s + t) =
      globalSectionsPushforwardEquiv f N s + globalSectionsPushforwardEquiv f N t := by
  rw [globalSectionsPushforwardEquiv_apply, globalSectionsPushforwardEquiv_apply,
    globalSectionsPushforwardEquiv_apply]
  refine (congrArg (fun b ↦ N.unitHomEquiv (pushforwardUnitHomEquiv f N b))
    ((unitSectionsAddEquiv _ _).symm.map_add s t)).trans ?_
  rw [pushforwardUnitHomEquiv_add]
  exact (unitSectionsAddEquiv _ N).map_add _ _

/-- The bijection `globalSectionsPushforwardEquiv` is linear along `Γ(D, O_D) ⟶ Γ(C, O_C)`. -/
lemma globalSectionsPushforwardEquiv_smul
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (a : RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj)
    (s : ((pushforwardModules f).obj N).sections) :
    letI := sectionsModule (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N
    letI := sectionsModule (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj N)
    globalSectionsPushforwardEquiv f N (a • s) =
      globalSectionsRingHom f a • globalSectionsPushforwardEquiv f N s := by
  let := sectionsModule (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N
  let := sectionsModule (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ((pushforwardModules f).obj N)
  have h : (SheafOfModules.unitHomEquiv ((pushforwardModules f).obj N)).symm (a • s) =
      unitEnd (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) a ≫
        (SheafOfModules.unitHomEquiv ((pushforwardModules f).obj N)).symm s :=
    (SheafOfModules.unitHomEquiv ((pushforwardModules f).obj N)).injective (by
      rw [Equiv.apply_symm_apply, unitHomEquiv_unitEnd_comp, Equiv.apply_symm_apply])
  rw [globalSectionsPushforwardEquiv_apply, globalSectionsPushforwardEquiv_apply, h,
    pushforwardUnitHomEquiv_unitEnd_comp, ← unitEnd_globalSectionsRingHom,
    unitHomEquiv_unitEnd_comp]

/-- The bijection `globalSectionsPushforwardEquiv` is natural in the sheaf of modules. -/
lemma globalSectionsPushforwardEquiv_naturality
    {N N' : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)} (q : N ⟶ N')
    (s : ((pushforwardModules f).obj N).sections) :
    globalSectionsPushforwardEquiv f N'
        (SheafOfModules.sectionsMap ((pushforwardModules f).map q) s) =
      SheafOfModules.sectionsMap q (globalSectionsPushforwardEquiv f N s) := by
  rw [globalSectionsPushforwardEquiv_apply, globalSectionsPushforwardEquiv_apply,
    ← SheafOfModules.unitHomEquiv_symm_comp, pushforwardUnitHomEquiv_comp,
    SheafOfModules.unitHomEquiv_comp_apply]

end RingedTopos

section GlobalSectionsIso

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The isomorphism `Γ(D, f_* -) ≅ Γ(C, -)` of functors from sheaves of `O_C`-modules to modules
over `Γ(D, O_D)`. -/
def globalSectionsPushforwardIso :
    pushforwardModules f ⋙ globalSectionsFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ≅
      globalSectionsFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⋙
        ModuleCat.restrictScalars (globalSectionsRingHom f) :=
  NatIso.ofComponents
    (fun N ↦ LinearEquiv.toModuleIso
      ({ globalSectionsPushforwardEquiv f N with
          map_add' := globalSectionsPushforwardEquiv_add f N
          map_smul' := globalSectionsPushforwardEquiv_smul f N } :
        (pushforwardModules f ⋙
            globalSectionsFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj N
          ≃ₗ[RingCat.sectionsSubring (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj]
        (globalSectionsFunctor (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⋙
          ModuleCat.restrictScalars (globalSectionsRingHom f)).obj N))
    (fun q ↦ ModuleCat.hom_ext (LinearMap.ext (globalSectionsPushforwardEquiv_naturality f q)))

end GlobalSectionsIso

end DCAG.Cohomology.SiteModules

end
