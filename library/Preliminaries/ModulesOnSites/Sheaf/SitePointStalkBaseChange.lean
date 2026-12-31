/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SitePointStalkBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensor
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of an extension of scalars at a point of a site

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped TensorProduct ChangeOfRings

universe w v u

namespace DCAG.SitePointBaseChange

open DCAG.PresheafOfModules.ChangeOfRings

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (G : PresheafOfModules.{w} (ringPresheaf A₁))

/-! ### Sections of the sectionwise extension of scalars -/

/-- The extension of scalars `U ↦ A₂(U) ⊗ G(U)`. -/
abbrev cof : PresheafOfModules.{w} (ringPresheaf A₂) :=
  (DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ).obj G

/-- The section `a ⊗ m`. -/
def cofTmul (U : C) (a : A₂.obj (op U)) (m : G.obj (op U)) : ↑((cof θ G).obj (op U)) :=
  letI := (θ.app (op U)).hom.toAlgebra
  a ⊗ₜ[A₁.obj (op U)] m

omit [LocallySmall.{w} C] in
/-- The sections `a ⊗ m` generate the extension of scalars. -/
theorem cof_induction {U : C} {motive : ↑((cof θ G).obj (op U)) → Prop}
    (tmul : ∀ a m, motive (cofTmul θ G U a m))
    (add : ∀ s t, motive s → motive t → motive (s + t))
    (t : ↑((cof θ G).obj (op U))) : motive t := by
  let := (θ.app (op U)).hom.toAlgebra
  exact TensorProduct.inductionOn t tmul add

omit [LocallySmall.{w} C] in
/-- The restriction of `a ⊗ m` is the tensor product of the restrictions. -/
theorem res_cofTmul {U V : C} (g : V ⟶ U) (a : A₂.obj (op U)) (m : G.obj (op U)) :
    (cof θ G).restrictₛₗ g.op (cofTmul θ G U a m) =
      cofTmul θ G V ((A₂.map g.op).hom a) (G.restrictₛₗ g.op m) :=
  DCAG.PresheafOfModules.ChangeOfRings.cofMap_tmul θ G g.op a m

omit [LocallySmall.{w} C] in
/-- `a • (b ⊗ m) = ab ⊗ m`. -/
theorem smul_cofTmul (U : C) (a b : A₂.obj (op U)) (m : G.obj (op U)) :
    a • cofTmul θ G U b m = cofTmul θ G U (a * b) m := by
  let := (θ.app (op U)).hom.toAlgebra
  exact TensorProduct.smul_tmul' a b m

omit [LocallySmall.{w} C] in
/-- `1 ⊗ r • m = θ(r) ⊗ m`. -/
theorem cofTmul_one_smul (U : C) (r : A₁.obj (op U)) (m : G.obj (op U)) :
    cofTmul θ G U 1 (r • m) = cofTmul θ G U ((θ.app (op U)).hom r) m := by
  let := (θ.app (op U)).hom.toAlgebra
  exact (TensorProduct.smul_tmul (R := A₁.obj (op U)) r (1 : A₂.obj (op U)) m).symm.trans
    (congrArg (· ⊗ₜ[A₁.obj (op U)] m) (Algebra.algebraMap_eq_smul_one r).symm)

/-- The map `m ↦ 1 ⊗ m`. -/
def oneTmul (U : C) : G.obj (op U) →+ ↑((cof θ G).obj (op U)) where
  toFun m := cofTmul θ G U 1 m
  map_zero' := by
    let := (θ.app (op U)).hom.toAlgebra
    exact TensorProduct.tmul_zero _ _
  map_add' m m' := by
    let := (θ.app (op U)).hom.toAlgebra
    exact TensorProduct.tmul_add _ m m'

omit [LocallySmall.{w} C] in
/-- `oneTmul` takes `m` to `1 ⊗ m`. -/
@[simp]
lemma oneTmul_apply (U : C) (m : G.obj (op U)) : oneTmul θ G U m = cofTmul θ G U 1 m := rfl

/-! ### The comparison with the base change of the stalk -/

section Comparison

variable (Φ : J.Point.{w})

/-- The stalk of `A₂` as an algebra over that of `A₁`. -/
abbrev stalkAlgebra : Algebra (ringFiber Φ A₁) (ringFiber Φ A₂) :=
  ((Φ.presheafFiber (A := CommRingCat.{w})).map θ).hom.toAlgebra

variable [Algebra (ringFiber Φ A₁) (ringFiber Φ A₂)]
  (halg : algebraMap (ringFiber Φ A₁) (ringFiber Φ A₂) =
    ((Φ.presheafFiber (A := CommRingCat.{w})).map θ).hom)

omit [LocallySmall.{w} C] in
include halg in
/-- The homomorphism of stalks takes the germ of `r` to that of `θ(r)`. -/
theorem germ_algebraMap (U : C) (x : Φ.fiber.obj U) (r : A₁.obj (op U)) :
    algebraMap (ringFiber Φ A₁) (ringFiber Φ A₂) (ringGerm Φ A₁ U x r) =
      ringGerm Φ A₂ U x ((θ.app (op U)).hom r) := by
  rw [halg]
  exact Φ.toPresheafFiber_naturality_apply θ U x r

/-- The stalk of the extension of scalars as a module over the stalk of `A₁`. -/
instance moduleRingFiberCof : Module (ringFiber Φ A₁) ↑(moduleFiber Φ A₂ (cof θ G)) :=
  Module.compHom _ (algebraMap (ringFiber Φ A₁) (ringFiber Φ A₂))

/-- The two scalar actions on the stalk are compatible. -/
instance isScalarTowerCof :
    IsScalarTower (ringFiber Φ A₁) (ringFiber Φ A₂) ↑(moduleFiber Φ A₂ (cof θ G)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-! ### The canonical map on stalks -/

/-- The stalk of `A₁` acts through that of `A₂`. -/
lemma smul_moduleFiber_cof (r : ringFiber Φ A₁) (y : ↑(moduleFiber Φ A₂ (cof θ G))) :
    r • y = algebraMap (ringFiber Φ A₁) (ringFiber Φ A₂) r • y := rfl

/-- The germ of `1 ⊗ m`. -/
def oneTmulGerm (U : C) (x : Φ.fiber.obj U) :
    ((PresheafOfModules.toPresheaf (ringPresheaf A₁)).obj G).obj (op U) ⟶
      AddCommGrpCat.of ↑(moduleFiber Φ A₂ (cof θ G)) :=
  AddCommGrpCat.ofHom ((germ Φ A₂ (cof θ G) U x).comp (oneTmul θ G U))

omit [Algebra (ringFiber Φ A₁) (ringFiber Φ A₂)] in
/-- The germ of `1 ⊗ m` depends on the germ of `m` only. -/
lemma oneTmulGerm_w {U V : C} (g : U ⟶ V) (x : Φ.fiber.obj U) :
    ((PresheafOfModules.toPresheaf (ringPresheaf A₁)).obj G).map g.op ≫
        oneTmulGerm θ G Φ U x =
      oneTmulGerm θ G Φ V (Φ.fiber.map g x) := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (t : G.obj (op V)) ↦ ?_)
  change germ Φ A₂ (cof θ G) U x (cofTmul θ G U 1 (G.restrictₛₗ g.op t)) =
    germ Φ A₂ (cof θ G) V (Φ.fiber.map g x) (cofTmul θ G V 1 t)
  rw [germ_w g x (cofTmul θ G V 1 t), res_cofTmul, map_one]

/-- The additive map `G_Φ → (A₂ ⊗ G)_Φ`. -/
def toStalkAdd : ↑(moduleFiber Φ A₁ G) →+ ↑(moduleFiber Φ A₂ (cof θ G)) :=
  (Φ.presheafFiberDesc (oneTmulGerm θ G Φ) (fun _ _ g x ↦ oneTmulGerm_w θ G Φ g x)).hom

omit [Algebra (ringFiber Φ A₁) (ringFiber Φ A₂)] in
/-- `toStalkAdd` takes the germ of `m` to that of `1 ⊗ m`. -/
theorem toStalkAdd_germ (U : C) (x : Φ.fiber.obj U) (m : G.obj (op U)) :
    toStalkAdd θ G Φ (germ Φ A₁ G U x m) = germ Φ A₂ (cof θ G) U x (cofTmul θ G U 1 m) :=
  ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberDesc (oneTmulGerm θ G Φ)
    (fun _ _ g x ↦ oneTmulGerm_w θ G Φ g x) U x) m

/-- Elements of two stalks at a point are germs of sections over one neighbourhood. -/
private theorem exists_germ_eq_ringGerm_eq {A : Cᵒᵖ ⥤ CommRingCat.{w}}
    (m : ↑(moduleFiber Φ A₁ G)) (a : ringFiber Φ A) :
    ∃ (W : C) (z : Φ.fiber.obj W) (s : G.obj (op W)) (c : A.obj (op W)),
      germ Φ A₁ G W z s = m ∧ ringGerm Φ A W z c = a := by
  obtain ⟨U, x, s, hs⟩ := germ_jointly_surjective (O := A₁) (M := G) m
  obtain ⟨V, y, c, hc⟩ := ringGerm_jointly_surjective (O := A) a
  obtain ⟨W, z, p, q, hp, hq⟩ := DCAG.exists_common_nbhd (Φ := Φ) x y
  exact ⟨W, z, G.restrictₛₗ p.op s, A.map q.op c, by rw [← germ_w p z s, hp, hs],
    by rw [← ringGerm_w q z c, hq, hc]⟩

include halg in
/-- `toStalkAdd` is linear. -/
theorem toStalkAdd_smul (r : ringFiber Φ A₁) (m : ↑(moduleFiber Φ A₁ G)) :
    toStalkAdd θ G Φ (r • m) = r • toStalkAdd θ G Φ m := by
  obtain ⟨W, z, s, ρ, hs, hρ⟩ := exists_germ_eq_ringGerm_eq G Φ m r
  rw [← hs, ← hρ, ← germ_smul W z, toStalkAdd_germ, toStalkAdd_germ, cofTmul_one_smul,
    smul_moduleFiber_cof, germ_algebraMap θ Φ halg, ← germ_smul W z, smul_cofTmul, mul_one]

include halg in
/-- The linear map `G_Φ → (A₂ ⊗ G)_Φ`. -/
def toStalk : ↑(moduleFiber Φ A₁ G) →ₗ[ringFiber Φ A₁] ↑(moduleFiber Φ A₂ (cof θ G)) where
  toFun := toStalkAdd θ G Φ
  map_add' := map_add _
  map_smul' := toStalkAdd_smul θ G Φ halg

include halg in
/-- `toStalk` takes the germ of `m` to that of `1 ⊗ m`. -/
theorem toStalk_germ (U : C) (x : Φ.fiber.obj U) (m : G.obj (op U)) :
    toStalk θ G Φ halg (germ Φ A₁ G U x m) =
      germ Φ A₂ (cof θ G) U x (cofTmul θ G U 1 m) :=
  toStalkAdd_germ θ G Φ U x m

/-! ### The comparison map in the other direction -/

include halg in
/-- The map from the sections of `A₂ ⊗ G` to the tensor product of the stalks. -/
def stalkTmulHom (U : C) (x : Φ.fiber.obj U) :
    ↑((cof θ G).obj (op U)) →+
      TensorProduct (ringFiber Φ A₁) (ringFiber Φ A₂) ↑(moduleFiber Φ A₁ G) :=
  letI := (θ.app (op U)).hom.toAlgebra
  DCAG.PresheafOfModules.ChangeOfRings.tmulMap (A₁.obj (op U)) (A₂.obj (op U))
    (ringFiber Φ A₁) (ringFiber Φ A₂)
    (Φ.toPresheafFiber U x A₁).hom (Φ.toPresheafFiber U x A₂).hom
    (RingHom.ext fun r ↦ (germ_algebraMap θ Φ halg U x r).symm)
    (G.obj (op U)) ↑(moduleFiber Φ A₁ G) (germ Φ A₁ G U x) (fun r m ↦ germ_smul U x r m)

include halg in
/-- `stalkTmulHom` takes `a ⊗ m` to the tensor product of the germs. -/
theorem stalkTmulHom_cofTmul (U : C) (x : Φ.fiber.obj U) (a : A₂.obj (op U))
    (m : G.obj (op U)) :
    stalkTmulHom θ G Φ halg U x (cofTmul θ G U a m) =
      ringGerm Φ A₂ U x a ⊗ₜ[ringFiber Φ A₁] germ Φ A₁ G U x m := by
  let := (θ.app (op U)).hom.toAlgebra
  exact DCAG.PresheafOfModules.ChangeOfRings.tmulMap_tmul (A₁.obj (op U)) (A₂.obj (op U))
    (ringFiber Φ A₁) (ringFiber Φ A₂)
    (Φ.toPresheafFiber U x A₁).hom (Φ.toPresheafFiber U x A₂).hom
    (RingHom.ext fun r ↦ (germ_algebraMap θ Φ halg U x r).symm)
    (G.obj (op U)) ↑(moduleFiber Φ A₁ G) (germ Φ A₁ G U x) (fun r m ↦ germ_smul U x r m) a m

include halg in
/-- `stalkTmulHom` commutes with restriction. -/
theorem stalkTmulHom_res {U V : C} (g : V ⟶ U) (y : Φ.fiber.obj V)
    (t : ↑((cof θ G).obj (op U))) :
    stalkTmulHom θ G Φ halg V y ((cof θ G).restrictₛₗ g.op t) =
      stalkTmulHom θ G Φ halg U (Φ.fiber.map g y) t := by
  refine cof_induction θ G (motive := fun t ↦ stalkTmulHom θ G Φ halg V y
    ((cof θ G).restrictₛₗ g.op t) = stalkTmulHom θ G Φ halg U (Φ.fiber.map g y) t)
    (fun a m ↦ ?_) (fun s t hs ht ↦ ?_) t
  · rw [res_cofTmul, stalkTmulHom_cofTmul, stalkTmulHom_cofTmul, ringGerm_w g y a,
      germ_w g y m]
  · simp only [map_add, hs, ht]

include halg in
/-- `stalkTmulHom` as a morphism of abelian groups. -/
def stalkTmulGerm (U : C) (x : Φ.fiber.obj U) :
    ((PresheafOfModules.toPresheaf (ringPresheaf A₂)).obj (cof θ G)).obj (op U) ⟶
      AddCommGrpCat.of
        (TensorProduct (ringFiber Φ A₁) (ringFiber Φ A₂) ↑(moduleFiber Φ A₁ G)) :=
  AddCommGrpCat.ofHom (stalkTmulHom θ G Φ halg U x)

include halg in
/-- `stalkTmulGerm` commutes with restriction. -/
lemma stalkTmulGerm_w {U V : C} (g : U ⟶ V) (x : Φ.fiber.obj U) :
    ((PresheafOfModules.toPresheaf (ringPresheaf A₂)).obj (cof θ G)).map g.op ≫
        stalkTmulGerm θ G Φ halg U x =
      stalkTmulGerm θ G Φ halg V (Φ.fiber.map g x) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun t ↦ stalkTmulHom_res θ G Φ halg g x t)

include halg in
/-- The additive map from `(A₂ ⊗ G)_Φ` to the tensor product of the stalks. -/
def stalkTensorDesc :
    ↑(moduleFiber Φ A₂ (cof θ G)) →+
      TensorProduct (ringFiber Φ A₁) (ringFiber Φ A₂) ↑(moduleFiber Φ A₁ G) :=
  (Φ.presheafFiberDesc (stalkTmulGerm θ G Φ halg)
    (fun _ _ g x ↦ stalkTmulGerm_w θ G Φ halg g x)).hom

include halg in
/-- `stalkTensorDesc` is `stalkTmulHom` on germs. -/
theorem stalkTensorDesc_germ (U : C) (x : Φ.fiber.obj U) (t : ↑((cof θ G).obj (op U))) :
    stalkTensorDesc θ G Φ halg (germ Φ A₂ (cof θ G) U x t) =
      stalkTmulHom θ G Φ halg U x t :=
  ConcreteCategory.congr_hom (Φ.toPresheafFiber_presheafFiberDesc (stalkTmulGerm θ G Φ halg)
    (fun _ _ g x ↦ stalkTmulGerm_w θ G Φ halg g x) U x) t

/-! ### The interchange -/

include halg in
/-- The stalk of `A₂ ⊗ G` is the extension of scalars of the stalk of `G`. -/
theorem isBaseChange_toStalk :
    IsBaseChange (ringFiber Φ A₂) (toStalk θ G Φ halg) := by
  have hleft : ∀ z : TensorProduct (ringFiber Φ A₁) (ringFiber Φ A₂) ↑(moduleFiber Φ A₁ G),
      stalkTensorDesc θ G Φ halg
        ((toStalk θ G Φ halg).liftBaseChange (ringFiber Φ A₂) z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a m =>
      obtain ⟨W, z, s, c, hs, hc⟩ := exists_germ_eq_ringGerm_eq G Φ m a
      rw [← hs, ← hc, LinearMap.liftBaseChange_tmul, toStalk_germ, ← germ_smul W z,
        smul_cofTmul, mul_one, stalkTensorDesc_germ, stalkTmulHom_cofTmul]
  have hright : ∀ n : ↑(moduleFiber Φ A₂ (cof θ G)),
      (toStalk θ G Φ halg).liftBaseChange (ringFiber Φ A₂)
        (stalkTensorDesc θ G Φ halg n) = n := by
    intro n
    obtain ⟨U, x, t, ht⟩ := germ_jointly_surjective (O := A₂) (M := cof θ G) n
    rw [← ht]
    refine cof_induction θ G (motive := fun t ↦
      (toStalk θ G Φ halg).liftBaseChange (ringFiber Φ A₂)
        (stalkTensorDesc θ G Φ halg (germ Φ A₂ (cof θ G) U x t)) =
          germ Φ A₂ (cof θ G) U x t) (fun a m ↦ ?_) (fun s s' hs hs' ↦ ?_) t
    · rw [stalkTensorDesc_germ, stalkTmulHom_cofTmul, LinearMap.liftBaseChange_tmul,
        toStalk_germ, ← germ_smul U x, smul_cofTmul, mul_one]
    · simp only [map_add, hs, hs']
  exact IsBaseChange.of_equiv
    (LinearEquiv.ofBijective ((toStalk θ G Φ halg).liftBaseChange (ringFiber Φ A₂))
      (Function.bijective_iff_has_inverse.mpr
        ⟨stalkTensorDesc θ G Φ halg, hleft, hright⟩))
    fun m ↦ by
      rw [LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_one_tmul]

include halg in
/-- The stalk of `A₂ ⊗ G` is the tensor product of the stalks of `A₂` and `G`. -/
def changeOfRingsStalkEquiv :
    TensorProduct (ringFiber Φ A₁) (ringFiber Φ A₂) ↑(moduleFiber Φ A₁ G) ≃ₗ[ringFiber Φ A₂]
      ↑(moduleFiber Φ A₂ (cof θ G)) :=
  (isBaseChange_toStalk θ G Φ halg).equiv

include halg in
/-- `changeOfRingsStalkEquiv` takes `a ⊗ m` to `a` times the image of `m`. -/
theorem changeOfRingsStalkEquiv_tmul (a : ringFiber Φ A₂) (m : ↑(moduleFiber Φ A₁ G)) :
    changeOfRingsStalkEquiv θ G Φ halg (a ⊗ₜ[ringFiber Φ A₁] m) =
      a • toStalk θ G Φ halg m :=
  rfl

omit [Algebra (ringFiber Φ A₁) (ringFiber Φ A₂)] in
/-- `toStalkAdd` is natural in `G`. -/
theorem toStalkAdd_naturality {N : PresheafOfModules.{w} (ringPresheaf A₁)} (α : G ⟶ N)
    (m : ↑(moduleFiber Φ A₁ G)) :
    (presheafModuleFiberOfCommRing Φ A₂).map ((changeOfRings θ).map α) (toStalkAdd θ G Φ m) =
      toStalkAdd θ N Φ ((presheafModuleFiberOfCommRing Φ A₁).map α m) := by
  obtain ⟨U, x, s, hs⟩ := germ_jointly_surjective (O := A₁) (M := G) m
  rw [← hs, toStalkAdd_germ, germ_naturality, germ_naturality, toStalkAdd_germ]
  refine congrArg (fun t ↦ germ Φ A₂ (cof θ N) U x t) ?_
  exact DCAG.PresheafOfModules.ChangeOfRings.cofHom_app_tmul θ α (op U) 1 s

/-! ### The interchange as an isomorphism of modules over the stalk -/

/-- The homomorphism of the stalks of `A₁` and `A₂`. -/
abbrev stalkRingHom : ringFiber Φ A₁ →+* ringFiber Φ A₂ :=
  ((Φ.presheafFiber (A := CommRingCat.{w})).map θ).hom

omit [Algebra (ringFiber Φ A₁) (ringFiber Φ A₂)] in
/-- The extension of scalars of the stalk of `G` is the stalk of `A₂ ⊗ G`. -/
def extendScalarsStalkObjIso :
    (ModuleCat.extendScalars (stalkRingHom θ Φ)).obj (moduleFiber Φ A₁ G) ≅
      moduleFiber Φ A₂ (cof θ G) :=
  letI : Algebra (ringFiber Φ A₁) (ringFiber Φ A₂) := stalkAlgebra θ Φ
  LinearEquiv.toModuleIso (changeOfRingsStalkEquiv θ G Φ rfl)

omit [Algebra (ringFiber Φ A₁) (ringFiber Φ A₂)] in
/-- `extendScalarsStalkObjIso` takes `1 ⊗ m` to the image of `m`. -/
lemma extendScalarsStalkObjIso_hom_one_tmul (m : ↑(moduleFiber Φ A₁ G)) :
    (extendScalarsStalkObjIso θ G Φ).hom
        ((1 : ringFiber Φ A₂) ⊗ₜ[ringFiber Φ A₁, stalkRingHom θ Φ] m) =
      toStalkAdd θ G Φ m := by
  let : Algebra (ringFiber Φ A₁) (ringFiber Φ A₂) := stalkAlgebra θ Φ
  change changeOfRingsStalkEquiv θ G Φ rfl ((1 : ringFiber Φ A₂) ⊗ₜ[ringFiber Φ A₁] m) = _
  rw [changeOfRingsStalkEquiv_tmul]
  exact (one_smul ..)

end Comparison

section NatIso

variable (Φ : J.Point.{w})

omit G in
/-- Stalks commute with extension of scalars, naturally. -/
def extendScalarsStalkNatIso :
    presheafModuleFiberOfCommRing Φ A₁ ⋙ ModuleCat.extendScalars (stalkRingHom θ Φ) ≅
      DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ ⋙
        presheafModuleFiberOfCommRing Φ A₂ :=
  NatIso.ofComponents (fun G ↦ extendScalarsStalkObjIso θ G Φ) (by
    intro G N α
    refine ModuleCat.ExtendScalars.hom_ext (fun m ↦ ?_)
    change (extendScalarsStalkObjIso θ N Φ).hom
        ((1 : ringFiber Φ A₂) ⊗ₜ[ringFiber Φ A₁, stalkRingHom θ Φ]
          ((presheafModuleFiberOfCommRing Φ A₁).map α m)) =
      (presheafModuleFiberOfCommRing Φ A₂).map ((changeOfRings θ).map α)
        ((extendScalarsStalkObjIso θ G Φ).hom
          ((1 : ringFiber Φ A₂) ⊗ₜ[ringFiber Φ A₁, stalkRingHom θ Φ] m))
    rw [extendScalarsStalkObjIso_hom_one_tmul, extendScalarsStalkObjIso_hom_one_tmul,
      toStalkAdd_naturality])

end NatIso

end DCAG.SitePointBaseChange
