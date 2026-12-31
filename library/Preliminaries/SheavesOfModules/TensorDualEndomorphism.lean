/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFiniteFreeSummand/TensorDualEndomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.SitesAndSheaves.SmallSiteSheafification
import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.ModulesOnSites.Differentials
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Defs

/-!
# The morphism `F ⊗ F^∨ ⟶ Hom(F, F)`

## Main definitions

* `DCAG.SheafOfModules.OnSpace.sheafHom`: the sheaf of homomorphisms `Hom(F, G)`.
* `DCAG.SheafOfModules.OnSpace.dualSheaf`: the dual `F^∨ = Hom(F, 𝒪_X)`.
* `DCAG.SheafOfModules.OnSpace.evaluation`: the evaluation `F^∨ ⊗ F ⟶ 𝒪_X`.
* `DCAG.SheafOfModules.OnSpace.rankOne`: the endomorphism `g ↦ l(g) • f` of `F|_U`.
* `DCAG.SheafOfModules.OnSpace.tensorDualToEndomorphism`: the morphism `F ⊗ F^∨ ⟶ Hom(F, F)` with `f
  ⊗ l ↦ (g ↦ l(g) • f)`.
* `DCAG.SheafOfModules.OnSpace.freeCoordinate`: the `j`-th coordinate of the free module of rank `n`
  over `U`.
* `DCAG.SheafOfModules.OnSpace.splittingBasisSection`: the image of the `j`-th basis vector under
  `𝒪_U^n ⟶ F|_U`, a section of `F` over `U`.
* `DCAG.SheafOfModules.OnSpace.splittingDualSection`: the `j`-th coordinate of a morphism `F|_U ⟶
  𝒪_U^n`, a section of the dual of `F` over `U`.

## Main results

* `DCAG.SheafOfModules.OnSpace.splitting_dualBasis`: if `F|_U` is a direct summand of `𝒪_U^n`, then
  a section `x` is the sum of the `f_j(x) • e_j`, for the sections `e_j` and the linear forms `f_j`
  of the summand.
* `DCAG.SheafOfModules.OnSpace.exists_dualBasis`: a direct summand of a finite free module over `U`
  has sections `e i` and linear forms `lam i` with `∑ lam i (g) • e i = g`.
* `DCAG.SheafOfModules.OnSpace.tensorDualToEndomorphism_tmul_apply`: the morphism `F ⊗ F^∨ ⟶ Hom(F,
  F)` sends `f ⊗ l` to `g ↦ l(g) • f`.
* `DCAG.SheafOfModules.OnSpace.tensorDualToEndomorphism_isIso`: if `F` is locally a direct summand
  of a finite free module, then `F ⊗ F^∨ ⟶ Hom(F, F)` is an isomorphism.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open CategoryTheory TensorProduct Opposite

universe u

namespace DCAG.SheafOfModules.OnSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- The sheaf of homomorphisms `Hom(F, G)`. -/
noncomputable abbrev sheafHom (F G : SheafOfModules.{u} (structureSheafRing X)) :
    SheafOfModules.{u} (structureSheafRing X) :=
  ⟨internalHom X.presheaf F.val G.val,
    internalHom_isSheaf X.presheaf F.val G.val G.isSheaf⟩

/-- The dual `F^∨ = Hom(F, 𝒪_X)`. -/
@[sga "3 I 4.6.5.1" "more general"]
noncomputable abbrev dualSheaf (F : SheafOfModules.{u} (structureSheafRing X)) :
    SheafOfModules.{u} (structureSheafRing X) :=
  sheafHom X F (SheafOfModules.unit (structureSheafRing X))

/-- The evaluation `F^∨ ⊗ F ⟶ 𝒪_X`. -/
noncomputable abbrev evaluation (F : SheafOfModules.{u} (structureSheafRing X)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
      ((dualSheaf X F))).obj (F)) ⟶ SheafOfModules.unit (structureSheafRing X) :=
  DCAG.SheafOfModules.evaluation X.presheaf (structureSheafRing X).property F

attribute [local implicit_reducible] restrFun ORestr PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀ ModuleCat.restrictScalars internalHom

/-- The value over an open subset `V` of `U` of a linear form on `F|_U`. -/
noncomputable abbrev dualValue (F : SheafOfModules.{u} (structureSheafRing X))
    {U : TopologicalSpace.Opens X.carrier} (lam : (dualSheaf X F).val.obj (op U))
    (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) :
    X.presheaf.obj (op V.unop.left) :=
  (lam.app V).hom g

/-- The restriction of a section of `F` over `U` to an open subset. -/
noncomputable abbrev resSection (F : SheafOfModules.{u} (structureSheafRing X))
    {U : TopologicalSpace.Opens X.carrier} (V : (Over U)ᵒᵖ) (x : F.val.obj (op U)) :
    F.val.obj (op V.unop.left) :=
  (F.val.map V.unop.hom.op).hom x

/-- The value over an open subset of `U` of a morphism `𝒪_U ⟶ F|_U`. -/
noncomputable abbrev unitMapValue (F : SheafOfModules.{u} (structureSheafRing X))
    {U : TopologicalSpace.Opens X.carrier}
    (a : SheafOfModules.unit ((structureSheafRing X).over U) ⟶ F.over U)
    (V : (Over U)ᵒᵖ) (r : X.presheaf.obj (op V.unop.left)) :
    F.val.obj (op V.unop.left) :=
  (a.val.app V).hom r

/-- The value over an open subset `V` of `U` of a morphism `F|_U ⟶ G|_U`. -/
noncomputable abbrev homApp (F G : SheafOfModules.{u} (structureSheafRing X))
    {U : TopologicalSpace.Opens X.carrier} (a : (sheafHom X F G).val.obj (op U))
    (V : (Over U)ᵒᵖ) (y : F.val.obj (op V.unop.left)) : G.val.obj (op V.unop.left) :=
  (a.app V).hom y

/-- The value of a linear form on `F|_U` at a section of `F` over `U`. -/
noncomputable abbrev dualEval (F : SheafOfModules.{u} (structureSheafRing X))
    {U : TopologicalSpace.Opens X.carrier} (lam : (dualSheaf X F).val.obj (op U))
    (x : F.val.obj (op U)) : X.presheaf.obj (op U) :=
  (lam.app (op (Over.mk (𝟙 U)))).hom x

/-- The value of a morphism `F|_U ⟶ G|_U` at a section of `F` over `U`. -/
noncomputable abbrev homValue (F G : SheafOfModules.{u} (structureSheafRing X))
    {U : TopologicalSpace.Opens X.carrier} (a : (sheafHom X F G).val.obj (op U))
    (x : F.val.obj (op U)) : G.val.obj (op U) :=
  (a.app (op (Over.mk (𝟙 U)))).hom x

/-- The endomorphism `g ↦ l(g) • f` of `F|_U`. -/
noncomputable def rankOne
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) (f : F.val.obj (op U))
    (lam : (dualSheaf X F).val.obj (op U)) :
    (sheafHom X F F).val.obj (op U) where
  app V := ModuleCat.ofHom
    { toFun := fun g ↦ dualValue X F lam V g • (F.val.map V.unop.hom.op).hom f
      map_add' := fun x y ↦
        (congrArg (fun r : X.presheaf.obj (op V.unop.left) ↦
            r • (F.val.map V.unop.hom.op).hom f)
          (map_add (lam.app V).hom x y)).trans (add_smul _ _ _)
      map_smul' := fun r x ↦
        (congrArg (fun c : X.presheaf.obj (op V.unop.left) ↦
            c • (F.val.map V.unop.hom.op).hom f)
          ((lam.app V).hom.map_smul r x)).trans (mul_smul _ _ _) }
  naturality {V W} k := by
    ext g
    have hval : dualValue X F lam W ((F.val.map k.unop.left.op).hom g) =
        (X.presheaf.map k.unop.left.op).hom (dualValue X F lam V g) :=
      congrArg (fun q ↦ q.hom g) (lam.naturality k)
    have hres : (F.val.map W.unop.hom.op).hom f =
        (F.val.map k.unop.left.op).hom ((F.val.map V.unop.hom.op).hom f) := by
      rw [← Over.w k.unop]
      exact F.val.map_comp_apply _ _ f
    have hsmul := PresheafOfModules.map_smul F.val k.unop.left.op
      (dualValue X F lam V g) ((F.val.map V.unop.hom.op).hom f)
    change dualValue X F lam W ((F.val.map k.unop.left.op).hom g) •
        (F.val.map W.unop.hom.op).hom f =
      (F.val.map k.unop.left.op).hom
        (dualValue X F lam V g • (F.val.map V.unop.hom.op).hom f)
    refine Eq.trans ?_ hsmul.symm
    exact congrArg₂ (fun (r : X.presheaf.obj (op W.unop.left))
      (y : F.val.obj (op W.unop.left)) => r • y) hval hres

/-- The endomorphism `rankOne f l` is additive in `f`. -/
theorem rankOne_add_left
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) (f f' : F.val.obj (op U))
    (l : (dualSheaf X F).val.obj (op U)) :
    rankOne X F U (f + f') l = rankOne X F U f l + rankOne X F U f' l := by
  apply PresheafOfModules.hom_ext
  intro V
  ext g
  exact (congrArg (fun y : F.val.obj (op V.unop.left) ↦ dualValue X F l V g • y)
    (map_add (F.val.map V.unop.hom.op).hom f f')).trans (smul_add _ _ _)

/-- The endomorphism `rankOne f l` is homogeneous in `f`. -/
theorem rankOne_smul_left
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) (r : X.presheaf.obj (op U)) (f : F.val.obj (op U))
    (l : (dualSheaf X F).val.obj (op U)) :
    rankOne X F U (r • f) l = r • rankOne X F U f l := by
  apply PresheafOfModules.hom_ext
  intro V
  ext g
  exact (congrArg (fun y : F.val.obj (op V.unop.left) ↦ dualValue X F l V g • y)
    (PresheafOfModules.map_smul F.val V.unop.hom.op r f)).trans
      (smul_comm (M := X.presheaf.obj (op V.unop.left)) (N := X.presheaf.obj (op V.unop.left))
        (α := F.val.obj (op V.unop.left)) _ _ _)

/-- The map `(f, l) ↦ rankOne f l` is bilinear. -/
noncomputable def rankOneBilinear
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) :
    F.val.obj (op U) →ₗ[X.presheaf.obj (op U)]
      (dualSheaf X F).val.obj (op U) →ₗ[X.presheaf.obj (op U)]
        (sheafHom X F F).val.obj (op U) where
  toFun f :=
    { toFun := rankOne X F U f
      map_add' := by
        intro a b
        apply PresheafOfModules.hom_ext
        intro V
        ext g
        let av : X.presheaf.obj (op V.unop.left) := (a.app V).hom g
        let bv : X.presheaf.obj (op V.unop.left) := (b.app V).hom g
        change (av + bv) • (F.val.map V.unop.hom.op).hom f =
          av • (F.val.map V.unop.hom.op).hom f + bv • (F.val.map V.unop.hom.op).hom f
        exact add_smul _ _ _
      map_smul' := by
        intro r a
        apply PresheafOfModules.hom_ext
        intro V
        ext g
        let av : X.presheaf.obj (op V.unop.left) := (a.app V).hom g
        let rv : X.presheaf.obj (op V.unop.left) := (X.presheaf.map V.unop.hom.op).hom r
        change (rv * av) • (F.val.map V.unop.hom.op).hom f =
          rv • (av • (F.val.map V.unop.hom.op).hom f)
        exact mul_smul _ _ _ }
  map_add' a b := LinearMap.ext fun l ↦ rankOne_add_left X F U a b l
  map_smul' r a := LinearMap.ext fun l ↦ rankOne_smul_left X F U r a l


/-- The morphism from the presheaf tensor product `F ⊗ F^∨` to `Hom(F, F)`. -/
noncomputable def tensorEndPresheafMap
    (F : SheafOfModules.{u} (structureSheafRing X)) :
    (PresheafOfModules.tensorObj (O := (X).presheaf) (F.val) ((dualSheaf X F).val)) ⟶
      (sheafHom X F F).val where
  app U := by
    letI := homModule X.presheaf F.val F.val U.unop
    exact ModuleCat.ofHom (TensorProduct.lift (rankOneBilinear X F U.unop))
  naturality {U W} k := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro lam
    apply PresheafOfModules.hom_ext
    intro V
    ext g
    refine congrArg (fun y : F.val.obj (op V.unop.left) ↦
      dualValue X F lam ((Over.map k.unop).op.obj V) g • y) ?_
    exact (F.val.map_comp_apply k V.unop.hom.op f).symm

/-- The value of a sum of morphisms is the sum of the values. -/
theorem sheafHom_sum_apply
    (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) {I : Type*} (s : Finset I)
    (a : I → (sheafHom X F G).val.obj (op U))
    (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) :
    ((∑ i ∈ s, a i : (sheafHom X F G).val.obj (op U)).app V).hom g =
      ∑ i ∈ s, ((a i).app V).hom g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change ((a i).app V).hom g + ((∑ i ∈ s, a i).app V).hom g = _
    rw [ih]

/-- The value of a multiple of a morphism is the multiple of the value. -/
theorem sheafHom_smul_apply
    (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) (r : X.presheaf.obj (op U))
    (a : (sheafHom X F G).val.obj (op U))
    (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) :
    ((r • a : (sheafHom X F G).val.obj (op U)).app V).hom g =
      (X.presheaf.map V.unop.hom.op).hom r • (a.app V).hom g := rfl

/-- The identity of a finite free module is the sum of the projections onto the summands. -/
theorem sum_desc_comp_ιFree (U : TopologicalSpace.Opens X.carrier) {I : Type u} [Fintype I]
    [DecidableEq I] :
    ∑ i, (Limits.Sigma.desc (fun j : I ↦
        if j = i then 𝟙 (SheafOfModules.unit ((structureSheafRing X).over U)) else 0) :
          SheafOfModules.free (R := (structureSheafRing X).over U) I ⟶ _) ≫
        SheafOfModules.ιFree i =
      𝟙 (SheafOfModules.free (R := (structureSheafRing X).over U) I) := by
  let R := (structureSheafRing X).over U
  let p (i : I) : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R :=
    Limits.Sigma.desc (fun j ↦ if j = i then 𝟙 _ else 0)
  have hp (i j : I) : SheafOfModules.ιFree j ≫ p i = if j = i then 𝟙 _ else 0 :=
    Limits.Sigma.ι_comp_desc _ _
  change ∑ i, p i ≫ SheafOfModules.ιFree i = 𝟙 (SheafOfModules.free (R := R) I)
  apply Limits.Sigma.hom_ext
  intro j
  change SheafOfModules.ιFree (R := R) j ≫ (∑ i, p i ≫ SheafOfModules.ιFree i) =
    SheafOfModules.ιFree (R := R) j ≫ 𝟙 (SheafOfModules.free (R := R) I)
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single j]
  · rw [← Category.assoc, hp j j]
    simp
  · intro i _ hij
    rw [← Category.assoc, hp i j]
    simp [Ne.symm hij]
  · simp

/-- The `j`-th coordinate of the free module of rank `n` over `U`. -/
noncomputable def freeCoordinate (U : TopologicalSpace.Opens X.carrier) (n : ℕ) (j : Fin n) :
    SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n)) ⟶
      SheafOfModules.unit ((structureSheafRing X).over U) :=
  Limits.Sigma.desc (fun k ↦ if k = ULift.up j then 𝟙 _ else 0)

/-- The image of the `j`-th basis vector under `𝒪_U^n ⟶ F|_U`, a section of `F` over `U`. -/
noncomputable def splittingBasisSection
    (F : SheafOfModules.{u} (structureSheafRing X)) (U : TopologicalSpace.Opens X.carrier) (n : ℕ)
    (p : SheafOfModules.free (R := (structureSheafRing X).over U)
      (ULift.{u} (Fin n)) ⟶ F.over U) (j : Fin n) : F.val.obj (op U) :=
  ((SheafOfModules.ιFree (R := (structureSheafRing X).over U) (ULift.up j) ≫ p).val.app
    (op (Over.mk (𝟙 U)))).hom (1 : X.presheaf.obj (op U))

/-- The `j`-th coordinate of a morphism `F|_U ⟶ 𝒪_U^n`, a section of the dual of `F` over `U`. -/
noncomputable def splittingDualSection
    (F : SheafOfModules.{u} (structureSheafRing X)) (U : TopologicalSpace.Opens X.carrier) (n : ℕ)
    (i : F.over U ⟶
      SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n)))
    (j : Fin n) : (dualSheaf X F).val.obj (op U) :=
  i.val ≫ (freeCoordinate X U n j).val

/-- The identity of a finite free module is the sum of the projections to its summands. -/
private theorem sum_freeCoordinate_comp_ιFree (U : TopologicalSpace.Opens X.carrier) (n : ℕ) :
    ∑ j : Fin n,
      freeCoordinate X U n j ≫
        SheafOfModules.ιFree (R := (structureSheafRing X).over U) (ULift.up j) =
      𝟙 (SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n))) :=
  (Fintype.sum_equiv Equiv.ulift.symm _ _ fun _ ↦ rfl).trans (sum_desc_comp_ιFree X U)

/-- The restriction of a section of the basis is the value at `1` of the corresponding morphism. -/
private theorem resSection_splittingBasisSection
    (F : SheafOfModules.{u} (structureSheafRing X)) (U : TopologicalSpace.Opens X.carrier) (n : ℕ)
    (p : SheafOfModules.free (R := (structureSheafRing X).over U)
      (ULift.{u} (Fin n)) ⟶ F.over U) (V : (Over U)ᵒᵖ) (j : Fin n) :
    resSection X F V (splittingBasisSection X F U n p j) =
      unitMapValue X F (SheafOfModules.ιFree (ULift.up j) ≫ p) V
        (1 : X.presheaf.obj (op V.unop.left)) := by
  have h := PresheafOfModules.naturality_apply (SheafOfModules.ιFree (ULift.up j) ≫ p).val
    (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U)).op (1 : X.presheaf.obj (op U))
  change unitMapValue X F (SheafOfModules.ιFree (ULift.up j) ≫ p) V
    ((X.presheaf.map V.unop.hom.op).hom 1) =
    resSection X F V (splittingBasisSection X F U n p j) at h
  rw [map_one] at h
  exact h.symm

/-- The composition `F|_U ⟶ 𝒪_U^n ⟶ F|_U` is the sum of its components. -/
private theorem sum_comp_freeCoordinate_comp_ιFree
    (F : SheafOfModules.{u} (structureSheafRing X)) (U : TopologicalSpace.Opens X.carrier) (n : ℕ)
    (i : F.over U ⟶
      SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n)))
    (p : SheafOfModules.free (R := (structureSheafRing X).over U)
      (ULift.{u} (Fin n)) ⟶ F.over U) (hip : i ≫ p = 𝟙 _) :
    ∑ j : Fin n, (i ≫ freeCoordinate X U n j) ≫ SheafOfModules.ιFree (ULift.up j) ≫ p =
      𝟙 (F.over U) := by
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum]
  simp_rw [← Category.assoc]
  rw [← Preadditive.sum_comp, sum_freeCoordinate_comp_ιFree X U n, Category.id_comp, hip]

/-- If `F|_U` is a direct summand of `𝒪_U^n`, then a section `x` is the sum of the `f_j(x) • e_j`,
for the sections `e_j` and the linear forms `f_j` of the summand. -/
theorem splitting_dualBasis
    (F : SheafOfModules.{u} (structureSheafRing X)) (U : TopologicalSpace.Opens X.carrier) (n : ℕ)
    (i : F.over U ⟶
      SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n)))
    (p : SheafOfModules.free (R := (structureSheafRing X).over U)
      (ULift.{u} (Fin n)) ⟶ F.over U) (hip : i ≫ p = 𝟙 _)
    (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) :
    ∑ j : Fin n, dualValue X F (splittingDualSection X F U n i j) V g •
      resSection X F V (splittingBasisSection X F U n p j) = g := by
  classical
  let R := (structureSheafRing X).over U
  let a (j : Fin n) : SheafOfModules.unit R ⟶ F.over U :=
    SheafOfModules.ιFree (ULift.up j) ≫ p
  let b (j : Fin n) : F.over U ⟶ SheafOfModules.unit R := i ≫ freeCoordinate X U n j
  have hab : ∑ j : Fin n, b j ≫ a j = 𝟙 (F.over U) :=
    sum_comp_freeCoordinate_comp_ιFree X F U n i p hip
  have ha := resSection_splittingBasisSection X F U n p V
  have hlin (j : Fin n) (c : X.presheaf.obj (op V.unop.left)) :
      unitMapValue X F (a j) V c = c • unitMapValue X F (a j) V 1 := by
    refine Eq.trans (congrArg (unitMapValue X F (a j) V)
      (mul_one (M := X.presheaf.obj (op V.unop.left)) c).symm) ?_
    exact ((a j).val.app V).hom.map_smul c (1 : X.presheaf.obj (op V.unop.left))
  have hterm (j : Fin n) :
      dualValue X F (splittingDualSection X F U n i j) V g •
        resSection X F V (splittingBasisSection X F U n p j) =
      ((b j ≫ a j).val.app V).hom g :=
    (congrArg (fun z : F.val.obj (op V.unop.left) ↦
      dualValue X F (splittingDualSection X F U n i j) V g • z) (ha j)).trans
        (hlin j (dualValue X F (splittingDualSection X F U n i j) V g)).symm
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ hterm j) ?_
  refine Eq.trans (_root_.SheafOfModules.sum_val_app_apply Finset.univ
    (fun j ↦ b j ≫ a j) V g).symm ?_
  exact congrArg (fun q : F.over U ⟶ F.over U ↦ (q.val.app V).hom g) hab

/-- A direct summand of a finite free module over `U` has sections `e i` and linear forms `lam i`
with `∑ lam i (g) • e i = g`. -/
theorem exists_dualBasis
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) (n : ℕ)
    (r : Retract (F.over U)
      (SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n)))) :
    ∃ (e : ULift.{u} (Fin n) → F.val.obj (op U))
      (lam : ULift.{u} (Fin n) → (dualSheaf X F).val.obj (op U)),
      ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
        ∑ i, dualValue X F (lam i) V g • resSection X F V (e i) = g :=
  ⟨fun i ↦ splittingBasisSection X F U n r.r i.down,
    fun i ↦ splittingDualSection X F U n r.i i.down, fun V g ↦
      (Fintype.sum_equiv Equiv.ulift _ _ fun _ ↦ rfl).trans
        (splitting_dualBasis X F U n r.i r.r r.retract V g)⟩


/-- The restriction of a dual basis is a dual basis. -/
theorem dualBasis_restrict
    (F : SheafOfModules.{u} (structureSheafRing X))
    {U W : TopologicalSpace.Opens X.carrier} (k : W ⟶ U)
    {I : Type u} [Fintype I]
    (e : I → F.val.obj (op U))
    (lam : I → (dualSheaf X F).val.obj (op U))
    (h : ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
      ∑ i, dualValue X F (lam i) V g • resSection X F V (e i) = g) :
    ∀ (V : (Over W)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
      ∑ i, dualValue X F (((dualSheaf X F).val.map k.op).hom (lam i)) V g •
        resSection X F V ((F.val.map k.op).hom (e i)) = g := by
  intro V g
  refine Eq.trans ?_ (h ((Over.map k).op.obj V) g)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun y : F.val.obj (op V.unop.left) ↦
    dualValue X F (((dualSheaf X F).val.map k.op).hom (lam i)) V g • y)
      (F.val.map_comp_apply k.op V.unop.hom.op (e i)).symm

/-- A morphism `a` satisfies `∑ lam i (g) • a (e i) = a g` for a dual basis. -/
private theorem sum_dualValue_smul_homApp
    (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) {I : Type u} [Fintype I]
    (e : I → F.val.obj (op U))
    (lam : I → (dualSheaf X F).val.obj (op U))
    (hb : ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
      ∑ i, dualValue X F (lam i) V g • resSection X F V (e i) = g)
    (a : (sheafHom X F G).val.obj (op U)) (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) :
    ∑ i, dualValue X F (lam i) V g • homApp X F G a V (resSection X F V (e i)) =
      homApp X F G a V g :=
  (Finset.sum_congr rfl fun _ _ ↦ ((a.app V).hom.map_smul _ _).symm).trans
    ((map_sum (a.app V).hom _ _).symm.trans (congrArg (homApp X F G a V) (hb V g)))

/-- A linear form `l` satisfies `∑ l (e i) • lam i = l` for a dual basis. -/
theorem dualBasis_sum_dualEval_smul
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) {I : Type u} [Fintype I]
    (e : I → F.val.obj (op U))
    (lam : I → (dualSheaf X F).val.obj (op U))
    (hb : ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
      ∑ i, dualValue X F (lam i) V g • resSection X F V (e i) = g)
    (l : (dualSheaf X F).val.obj (op U)) :
    ∑ i, dualEval X F l (e i) • lam i = l := by
  apply PresheafOfModules.hom_ext
  intro V
  ext g
  have hn (i : I) : dualValue X F l V (resSection X F V (e i)) =
      (X.presheaf.map V.unop.hom.op).hom (dualEval X F l (e i)) :=
    PresheafOfModules.naturality_apply l
      (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U)).op (e i)
  change dualValue X F (∑ i, dualEval X F l (e i) • lam i) V g = dualValue X F l V g
  refine (sheafHom_sum_apply X F _ U Finset.univ _ V g).trans (Eq.trans ?_
    (sum_dualValue_smul_homApp X F (SheafOfModules.unit (structureSheafRing X)) U e lam hb l V g))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Eq.trans (sheafHom_smul_apply X F _ U (dualEval X F l (e i)) (lam i) V g) ?_
  exact (mul_comm _ _).trans (congrArg
    (fun z : X.presheaf.obj (op V.unop.left) ↦ dualValue X F (lam i) V g * z) (hn i).symm)

/-- The morphism `F ⊗ F^∨ ⟶ Hom(F, F)` sends `∑ a (e i) ⊗ lam i` to `a` for a dual basis. -/
theorem tensorEndPresheafMap_app_sum_homValue_tmul
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) {I : Type u} [Fintype I]
    (e : I → F.val.obj (op U))
    (lam : I → (dualSheaf X F).val.obj (op U))
    (hb : ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
      ∑ i, dualValue X F (lam i) V g • resSection X F V (e i) = g)
    (a : (sheafHom X F F).val.obj (op U)) :
    ((tensorEndPresheafMap X F).app (op U)).hom
      (∑ i, homValue X F F a (e i) ⊗ₜ[X.presheaf.obj (op U)] lam i) = a := by
  let B := ((tensorEndPresheafMap X F).app (op U)).hom
  have hres (V : (Over U)ᵒᵖ) (x : F.val.obj (op U)) :
      resSection X F V (homValue X F F a x) = homApp X F F a V (resSection X F V x) :=
    (PresheafOfModules.naturality_apply a
      (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U)).op x).symm
  refine Eq.trans (map_sum B
    (fun i ↦ homValue X F F a (e i) ⊗ₜ[X.presheaf.obj (op U)] lam i) Finset.univ) ?_
  apply PresheafOfModules.hom_ext
  intro V
  ext g
  refine Eq.trans (sheafHom_sum_apply X F F U Finset.univ
    (fun i ↦ B (homValue X F F a (e i) ⊗ₜ[X.presheaf.obj (op U)] lam i)) V g) ?_
  have hterm (i : I) :
      homApp X F F (B (homValue X F F a (e i) ⊗ₜ[X.presheaf.obj (op U)] lam i)) V g =
        dualValue X F (lam i) V g • resSection X F V (homValue X F F a (e i)) :=
    congrArg (fun q ↦ homApp X F F q V g) (TensorProduct.lift.tmul _ _)
  change (∑ i, homApp X F F
    (B (homValue X F F a (e i) ⊗ₜ[X.presheaf.obj (op U)] lam i)) V g) =
      homApp X F F a V g
  calc
    _ = ∑ i, dualValue X F (lam i) V g • homApp X F F a V (resSection X F V (e i)) :=
      Finset.sum_congr rfl fun i _ ↦ (hterm i).trans
        (congrArg (fun z : F.val.obj (op V.unop.left) ↦
          dualValue X F (lam i) V g • z) (hres V (e i)))
    _ = _ := sum_dualValue_smul_homApp X F F U e lam hb a V g

/-- The map `a ↦ ∑ a (e i) ⊗ lam i` is a left inverse of `F ⊗ F^∨ ⟶ Hom(F, F)` for a dual basis. -/
theorem sum_homValue_tmul_tensorEndPresheafMap_app
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) {I : Type u} [Fintype I]
    (e : I → F.val.obj (op U))
    (lam : I → (dualSheaf X F).val.obj (op U))
    (hb : ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
      ∑ i, dualValue X F (lam i) V g • resSection X F V (e i) = g)
    (t : (PresheafOfModules.tensorObj (O := X.presheaf) F.val (dualSheaf X F).val).obj
      (op U)) :
    (∑ i, homValue X F F (((tensorEndPresheafMap X F).app (op U)).hom t) (e i) ⊗ₜ[
        X.presheaf.obj (op U)] lam i :
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val (dualSheaf X F).val).obj
        (op U)) = t := by
  let B := ((tensorEndPresheafMap X F).app (op U)).hom
  induction t using TensorProduct.inductionOn with
  | tmul f l =>
    have hf' : resSection X F (op (Over.mk (𝟙 U))) f = f :=
      Functor.map_id_apply F.val.presheaf (op U) f
    have hval (i : I) : homValue X F F (B (f ⊗ₜ[X.presheaf.obj (op U)] l)) (e i) =
        dualEval X F l (e i) • f :=
      congrArg (fun z : F.val.obj (op U) ↦ dualEval X F l (e i) • z) hf'
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦
      congrArg (fun z : F.val.obj (op U) ↦ z ⊗ₜ[X.presheaf.obj (op U)] lam i)
        (hval i)) ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦
      TensorProduct.smul_tmul (dualEval X F l (e i)) f (lam i)) ?_
    refine Eq.trans (TensorProduct.tmul_sum f Finset.univ
      (fun i ↦ dualEval X F l (e i) • lam i)).symm ?_
    exact congrArg (fun z : (dualSheaf X F).val.obj (op U) ↦
      f ⊗ₜ[X.presheaf.obj (op U)] z) (dualBasis_sum_dualEval_smul X F U e lam hb l)
  | add t s ht hs =>
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦
      (congrArg (fun z : F.val.obj (op U) ↦ z ⊗ₜ[X.presheaf.obj (op U)] lam i)
        (show homValue X F F (B (t + s)) (e i) =
          homValue X F F (B t) (e i) + homValue X F F (B s) (e i) from
            congrArg (fun q ↦ homValue X F F q (e i))
              (LinearMap.map_add B t s))).trans
          (add_tmul _ _ _)) ?_
    exact Finset.sum_add_distrib.trans (congrArg₂ (· + ·) ht hs)

/-- If `F` has a dual basis over `U`, then `F ⊗ F^∨ ⟶ Hom(F, F)` is bijective over `U`. -/
theorem tensorEnd_bijective_of_dualBasis
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier) {I : Type u} [Fintype I]
    (e : I → F.val.obj (op U))
    (lam : I → (dualSheaf X F).val.obj (op U))
    (hb : ∀ (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)),
      ∑ i, dualValue X F (lam i) V g • resSection X F V (e i) = g) :
    Function.Bijective ((tensorEndPresheafMap X F).app (op U)).hom := by
  let Q (a : (sheafHom X F F).val.obj (op U)) :
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val (dualSheaf X F).val).obj (op U) :=
    ∑ i, homValue X F F a (e i) ⊗ₜ[X.presheaf.obj (op U)] lam i
  exact ⟨Function.LeftInverse.injective (g := Q)
      (sum_homValue_tmul_tensorEndPresheafMap_app X F U e lam hb),
    Function.RightInverse.surjective (g := Q)
      (tensorEndPresheafMap_app_sum_homValue_tmul X F U e lam hb)⟩

/-- If `F` is locally a direct summand of a finite free module, then the presheaf morphism `F ⊗ F^∨
⟶ Hom(F, F)` is locally bijective. -/
theorem tensorEnd_locallyBijective
    (F : SheafOfModules.{u} (structureSheafRing X))
    (hF : IsLocallyFiniteFreeSummand X F) :
    Presheaf.IsLocallyInjective (JX X)
        ((PresheafOfModules.toPresheaf (O X)).map (tensorEndPresheafMap X F)) ∧
      Presheaf.IsLocallySurjective (JX X)
        ((PresheafOfModules.toPresheaf (O X)).map (tensorEndPresheafMap X F)) := by
  let phi := (PresheafOfModules.toPresheaf (O X)).map (tensorEndPresheafMap X F)
  have hlocal (U : TopologicalSpace.Opens X.carrier) (x : X.carrier) (hx : x ∈ U) :
      ∃ V : TopologicalSpace.Opens X.carrier, ∃ _ : V ⟶ U,
        Function.Bijective (phi.app (op V)) ∧ x ∈ V := by
    obtain ⟨W, hxW, n, ⟨r⟩⟩ := hF x
    obtain ⟨e, lam, hb⟩ := exists_dualBasis X F W n r
    let V := W ⊓ U
    let k : V ⟶ W := homOfLE inf_le_left
    refine ⟨V, homOfLE inf_le_right, ?_, ⟨hxW, hx⟩⟩
    exact tensorEnd_bijective_of_dualBasis X F V
      (fun i ↦ (F.val.map k.op).hom (e i))
      (fun i ↦ ((dualSheaf X F).val.map k.op).hom (lam i))
      (dualBasis_restrict X F k e lam hb)
  constructor
  · constructor
    intro U t s h
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨V, k, hbij, hxV⟩ := hlocal U.unop x hx
    refine ⟨V, k, ?_, hxV⟩
    apply hbij.injective
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
  · constructor
    intro U a
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨V, k, hbij, hxV⟩ := hlocal U x hx
    exact ⟨V, k, hbij.surjective _, hxV⟩

/-- The morphism `F ⊗ F^∨ ⟶ Hom(F, F)` with `f ⊗ l ↦ (g ↦ l(g) • f)`. -/
noncomputable def tensorDualToEndomorphism
    (F : SheafOfModules.{u} (structureSheafRing X)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
      ((dualSheaf X F))) ⟶ sheafHom X F F :=
  ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨X.presheaf, X.IsSheaf⟩).homEquiv _ _).symm (tensorEndPresheafMap X F)

/-- The morphism `tensorDualToEndomorphism` is the sheafification of `tensorEndPresheafMap`. -/
theorem tensorDualToEndomorphism_eq (F : SheafOfModules.{u} (structureSheafRing X)) :
    tensorDualToEndomorphism X F =
      (DCAG.SheafOfModules.Tensor.sheafification ⟨X.presheaf, X.IsSheaf⟩).map
          (tensorEndPresheafMap X F) ≫
        (DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨X.presheaf, X.IsSheaf⟩).counit.app
          (sheafHom X F F) :=
  Adjunction.homEquiv_counit _ _ _ _

/-- The morphism `F ⊗ F^∨ ⟶ Hom(F, F)` sends `f ⊗ l` to `g ↦ l(g) • f`. -/
@[stacks 0FNV "tensor_dual_endomorphism_iso"]
theorem tensorDualToEndomorphism_tmul_apply
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier)
    (f : F.val.obj (op U)) (lam : (dualSheaf X F).val.obj (op U))
    (V : (Over U)ᵒᵖ) (g : F.val.obj (op V.unop.left)) :
    ((((tensorDualToEndomorphism X F).val.app (op U)).hom
      (toTensorSheafSection X F (dualSheaf X F) (op U)
        (f ⊗ₜ[X.presheaf.obj (op U)] lam))).app V).hom g =
      dualValue X F lam V g • (F.val.map V.unop.hom.op).hom f := by
  have h := DCAG.SheafOfModules.Tensor.sheafificationAdjunction_unit_comp_homEquiv_symm
    (N := sheafHom X F F) (tensorEndPresheafMap X F)
  exact congrArg (fun q ↦ ((q.app (op U)).hom
    (f ⊗ₜ[X.presheaf.obj (op U)] lam)).app V |>.hom g) h

/-- If `F` is locally a direct summand of a finite free module, then `F ⊗ F^∨ ⟶ Hom(F, F)` is an
isomorphism. -/
@[stacks 0FNV "tensor_dual_endomorphism_iso"]
theorem tensorDualToEndomorphism_isIso
    (F : SheafOfModules.{u} (structureSheafRing X))
    (hF : IsLocallyFiniteFreeSummand X F) :
    IsIso (tensorDualToEndomorphism X F) := by
  obtain ⟨_, _⟩ := tensorEnd_locallyBijective X F hF
  have hmap : IsIso ((PresheafOfModules.sheafification
      (R := structureSheafRing X) (𝟙 (structureSheafRing X).obj)).map
        (tensorEndPresheafMap X F)) := by
    rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf (structureSheafRing X))]
    exact ((JX X).W_iff _).mp ((JX X).W_of_isLocallyBijective
      ((PresheafOfModules.toPresheaf (O X)).map (tensorEndPresheafMap X F)))
  rw [tensorDualToEndomorphism_eq]
  exact IsIso.comp_isIso'
    ((DCAG.SheafOfModules.Tensor.isIso_sheafification_map_iff _).mpr hmap)
    (NatIso.isIso_app_of_isIso _ _)

end DCAG.SheafOfModules.OnSpace
