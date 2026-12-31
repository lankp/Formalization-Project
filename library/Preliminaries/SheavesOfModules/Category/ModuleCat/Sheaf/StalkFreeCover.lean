/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkFreeCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Data.Matrix.Mul
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# A module of finite presentation is free near a point where its stalk is free

## Main definitions

* `DCAG.SheafOfModules.freeToOver`: the morphism from a free module to the restriction of `M` to `U`
  that sections of `M` over `U` give.
* `DCAG.SheafOfModules.LocalPresentation`: finitely many generators and relations of `M` near `x`.

## Main results

* `DCAG.SheafOfModules.freeCoord_bijective`: the sections of a finite free module are the families
  of coordinates.
* `DCAG.SheafOfModules.nonempty_localPresentation`: a module of finite presentation has finitely
  many generators and relations near every point.
* `DCAG.SheafOfModules.nonempty_over_iso_free_of_inj_of_surj`: if the `s i` generate `M` locally
  over `U` and have no relation, then the restriction of `M` to `U` is free.
* `DCAG.SheafOfModules.nonempty_over_iso_free_of_stalk_basis`: Let `M` be of finite presentation. If
  the stalk at `x` has a finite basis, then `M` is free near `x`.
* `DCAG.SheafOfModules.exists_iso_free_over_of_stalk_iso_free`: Let `M` be of finite presentation.
  If the stalk at `x` is free of rank `r`, then `M` is free of rank `r` near `x`.

## References

* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace SheafOfModules

universe u v u'

namespace DCAG.SheafOfModules

/-! ### Coordinates on a free sheaf of modules with finite index type -/

section FreeCoords

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {S : Sheaf J RingCat.{u}}

/-- The section `1` of the structure sheaf as a module. -/
def unitOne (V : Cᵒᵖ) : ToType ((unit S).val.obj V) := (1 : ToType (S.obj.obj V))

/-- A section of the sheaf of rings as one of the structure sheaf as a module. -/
def toUnit (V : Cᵒᵖ) (c : ToType (S.obj.obj V)) : ToType ((unit S).val.obj V) := c

/-- The action on `toUnit` is the multiplication. -/
lemma toUnit_smul (V : Cᵒᵖ) (a c : ToType (S.obj.obj V)) :
    a • toUnit (S := S) V c = toUnit (S := S) V (a * c) := rfl

/-- The map `toUnit` commutes with finite sums. -/
lemma toUnit_sum {κ : Type*} (V : Cᵒᵖ) (t : Finset κ) (c : κ → ToType (S.obj.obj V)) :
    toUnit (S := S) V (∑ j ∈ t, c j) = ∑ j ∈ t, toUnit (S := S) V (c j) := rfl

/-- The morphism of a global section `t` sends `1` to `t`. -/
lemma unitHomEquiv_symm_app_unitOne {N : SheafOfModules.{u} S} (t : N.sections) (V : Cᵒᵖ) :
    (N.unitHomEquiv.symm t).val.app V (unitOne V) = t.eval V := by
  rw [show (N.unitHomEquiv.symm t).val.app V (unitOne V)
    = (N.unitHomEquiv (N.unitHomEquiv.symm t)).eval V from
      (unitHomEquiv_apply_coe N _ V).symm, N.unitHomEquiv.apply_symm_apply]

/-- The zero morphism is zero on sections. -/
lemma zero_app_apply {N P : SheafOfModules.{u} S} (V : Cᵒᵖ) (e : ToType (N.val.obj V)) :
    (0 : N ⟶ P).val.app V e = 0 := rfl

/-- The value of a finite sum of morphisms is the sum of the values. -/
lemma app_sum {N P : SheafOfModules.{u} S} {ι : Type*} (t : Finset ι) (f : ι → (N ⟶ P)) (V : Cᵒᵖ)
    (e : ToType (N.val.obj V)) :
    (∑ i ∈ t, f i).val.app V e = ∑ i ∈ t, (f i).val.app V e := by
  classical
  induction t using Finset.induction with
  | empty => exact zero_app_apply V e
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp

/-- The section `toUnit c` is `c • 1`. -/
lemma toUnit_eq_smul (V : Cᵒᵖ) (c : ToType (S.obj.obj V)) :
    toUnit (S := S) V c = c • unitOne (S := S) V :=
  show (c : ToType (S.obj.obj V)) = c * 1 from (mul_one c).symm

/-- A morphism `f` out of the structure sheaf sends `c` to `c • f(1)`. -/
lemma app_unit_eq {N : SheafOfModules.{u} S} (f : unit S ⟶ N) (V : Cᵒᵖ)
    (c : ToType (S.obj.obj V)) :
    f.val.app V (toUnit V c) = c • f.val.app V (unitOne V) := by
  rw [toUnit_eq_smul, (f.val.app V).hom.map_smul c (unitOne (S := S) V)]

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The coordinate `i` of the free module on `ι`. -/
noncomputable def freeProj {ι : Type u} [DecidableEq ι] (i : ι) : free (R := S) ι ⟶ unit S :=
  (freeHomEquiv _).symm fun j ↦ (unit S).unitHomEquiv (if j = i then 𝟙 _ else 0)

/-- The coordinate `i` of the summand `j` is the identity for `i = j` and zero for `i ≠ j`. -/
lemma ιFree_comp_freeProj {ι : Type u} [DecidableEq ι] (i j : ι) :
    ιFree (R := S) j ≫ freeProj i = if j = i then 𝟙 _ else 0 := by
  refine (unit S).unitHomEquiv.injective ?_
  rw [show (unit S).unitHomEquiv (ιFree j ≫ freeProj i)
    = freeHomEquiv (unit S) (freeProj i) j from rfl, freeProj,
    (freeHomEquiv (unit S)).apply_symm_apply]

/-- The coordinate `i` of the summand `i` is the identity. -/
lemma ιFree_comp_freeProj_self {ι : Type u} [DecidableEq ι] (i : ι) :
    ιFree (R := S) i ≫ freeProj i = 𝟙 _ := by rw [ιFree_comp_freeProj]; simp

/-- The coordinate `i` of the summand `j ≠ i` is zero. -/
lemma ιFree_comp_freeProj_of_ne {ι : Type u} [DecidableEq ι] {i j : ι} (h : j ≠ i) :
    ιFree (R := S) j ≫ freeProj i = 0 := by rw [ιFree_comp_freeProj]; simp [h]

/-- The identity of a finite free module is the sum of the projections onto the summands. -/
lemma id_free_eq_sum {ι : Type u} [DecidableEq ι] [Fintype ι] :
    𝟙 (free (R := S) ι) = ∑ i : ι, freeProj i ≫ ιFree i := by
  refine Cofan.IsColimit.hom_ext (isColimitFreeCofan ι) _ _ fun j ↦ ?_
  have h : ∀ f : free (R := S) ι ⟶ free (R := S) ι,
      (freeCofan (R := S) ι).inj j ≫ f = ιFree j ≫ f := fun _ ↦ rfl
  rw [h, h, Category.comp_id, Preadditive.comp_sum,
    Finset.sum_eq_single j (fun b _ hb ↦ by
      rw [← Category.assoc, ιFree_comp_freeProj_of_ne (Ne.symm hb), zero_comp])
      (fun h ↦ absurd (Finset.mem_univ j) h), ← Category.assoc, ιFree_comp_freeProj_self,
    Category.id_comp]

/-- The coordinates of a section of a free module. -/
noncomputable def freeCoord {ι : Type u} [DecidableEq ι] (V : Cᵒᵖ)
    (e : ToType ((free (R := S) ι).val.obj V)) (i : ι) : ToType (S.obj.obj V) :=
  (freeProj i).val.app V e

/-- The section of a free module with given coordinates. -/
noncomputable def freeMk {ι : Type u} [Fintype ι] (V : Cᵒᵖ) (c : ι → ToType (S.obj.obj V)) :
    ToType ((free (R := S) ι).val.obj V) :=
  ∑ i : ι, (ιFree (R := S) i).val.app V (toUnit V (c i))

/-- The coordinates of `a • m` are the products with `a`. -/
lemma freeMk_smul {ι : Type u} [Fintype ι] (V : Cᵒᵖ) (a : ToType (S.obj.obj V))
    (c : ι → ToType (S.obj.obj V)) :
    a • freeMk (S := S) V c = freeMk (S := S) V (fun k ↦ a * c k) := by
  rw [freeMk, freeMk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (ιFree (R := S) i).val.app V |>.hom.map_smul a (toUnit V (c i)), toUnit_smul]

/-- The coordinates of a finite sum are the sums. -/
lemma freeMk_sum {ι : Type u} [Fintype ι] {κ : Type*} (V : Cᵒᵖ) (t : Finset κ)
    (c : κ → ι → ToType (S.obj.obj V)) :
    ∑ j ∈ t, freeMk (S := S) V (c j) = freeMk (S := S) V (fun k ↦ ∑ j ∈ t, c j k) := by
  simp only [freeMk, toUnit_sum, map_sum]
  rw [Finset.sum_comm]

/-- The coordinates commute with restriction. -/
lemma freeCoord_map {ι : Type u} [DecidableEq ι] {V W : Cᵒᵖ} (m : V ⟶ W)
    (e : ToType ((free (R := S) ι).val.obj V)) (i : ι) :
    freeCoord (S := S) W ((free (R := S) ι).val.map m e) i
      = S.obj.map m (freeCoord (S := S) V e i) :=
  PresheafOfModules.naturality_apply (freeProj (S := S) i).val m e

/-- The coordinates of `freeMk c` are `c`. -/
lemma freeCoord_freeMk {ι : Type u} [DecidableEq ι] [Fintype ι] (V : Cᵒᵖ)
    (c : ι → ToType (S.obj.obj V)) : freeCoord (S := S) V (freeMk V c) = c := by
  funext j
  have key : ∀ b : ι, (freeProj (S := S) j).val.app V
        ((ιFree (R := S) b).val.app V (toUnit V (c b)))
      = (ιFree (R := S) b ≫ freeProj j).val.app V (toUnit V (c b)) := fun _ ↦ rfl
  have h0 : ∀ b ∈ (Finset.univ : Finset ι), b ≠ j → (freeProj (S := S) j).val.app V
      ((ιFree (R := S) b).val.app V (toUnit V (c b))) = 0 := by
    intro b _ hb
    rw [key b, ιFree_comp_freeProj_of_ne hb]
    exact zero_app_apply V _
  have hj : (freeProj (S := S) j).val.app V
      ((ιFree (R := S) j).val.app V (toUnit V (c j))) = c j := by
    rw [key j, ιFree_comp_freeProj_self]; rfl
  change (freeProj j).val.app V (∑ i : ι, (ιFree (R := S) i).val.app V (toUnit V (c i))) = c j
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) h0, hj]

/-- A section of a finite free module is `freeMk` of its coordinates. -/
lemma freeMk_freeCoord {ι : Type u} [DecidableEq ι] [Fintype ι] (V : Cᵒᵖ)
    (e : ToType ((free (R := S) ι).val.obj V)) : freeMk V (freeCoord (S := S) V e) = e :=
  calc freeMk V (freeCoord (S := S) V e)
      = ∑ i : ι, (ιFree (R := S) i).val.app V (toUnit V (freeCoord (S := S) V e i)) := rfl
    _ = (∑ i : ι, freeProj (S := S) i ≫ ιFree i).val.app V e := by
        rw [app_sum]; exact Finset.sum_congr rfl fun i _ ↦ rfl
    _ = (SheafOfModules.Hom.val (𝟙 (free (R := S) ι))).app V e := by rw [id_free_eq_sum]
    _ = e := rfl

/-- The sections of a finite free module are the families of coordinates. -/
lemma freeCoord_bijective {ι : Type u} [DecidableEq ι] [Finite ι] (V : Cᵒᵖ) :
    Function.Bijective (freeCoord (S := S) (ι := ι) V) := by
  cases nonempty_fintype ι
  exact Function.bijective_iff_has_inverse.2
    ⟨freeMk V, freeMk_freeCoord V, freeCoord_freeMk V⟩

/-- A morphism `f` out of a finite free module sends the section with coordinates `c` to the sum of
the `c i • f(e i)`. -/
lemma app_freeMk {ι : Type u} [Fintype ι] {N : SheafOfModules.{u} S} (f : free ι ⟶ N) (V : Cᵒᵖ)
    (c : ι → ToType (S.obj.obj V)) :
    f.val.app V (freeMk V c) = ∑ i : ι, c i • (ιFree i ≫ f).val.app V (unitOne V) := by
  rw [freeMk, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (f.val.app V) ((ιFree (R := S) i).val.app V (toUnit V (c i)))
      = (ιFree (R := S) i ≫ f).val.app V (toUnit V (c i)) from rfl, app_unit_eq]

/-- The morphism out of a free module that sections `t` give is the morphism of `t i` on the summand
`i`. -/
lemma ιFree_comp_freeHomEquiv_symm {ι : Type u} {N : SheafOfModules.{u} S} (t : ι → N.sections)
    (i : ι) : ιFree i ≫ (freeHomEquiv N).symm t = N.unitHomEquiv.symm (t i) := by
  rw [show ιFree i ≫ (freeHomEquiv N).symm t
    = N.unitHomEquiv.symm (freeHomEquiv N ((freeHomEquiv N).symm t) i) from
      (unitHomEquiv_symm_freeHomEquiv_apply _ i).symm, (freeHomEquiv N).apply_symm_apply]

section Kernels

universe u₂

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A section that a morphism annihilates comes from the kernel. -/
lemma exists_kernel_section {N P : SheafOfModules.{u₂} S} (g : N ⟶ P) (V : Cᵒᵖ)
    (z : ToType (N.val.obj V)) (hz : g.val.app V z = 0) :
    ∃ w : ToType ((kernel g).val.obj V), (kernel.ι g).val.app V w = z := by
  have : (SheafOfModules.evaluation S V).Additive :=
    inferInstanceAs ((SheafOfModules.forget S) ⋙ PresheafOfModules.evaluation S.obj V).Additive
  let G := SheafOfModules.evaluation S V
  have hz' : (G.map g) z = 0 := hz
  let k : LinearMap.ker (ModuleCat.Hom.hom (G.map g)) := ⟨z, hz'⟩
  refine ⟨(PreservesKernel.iso G g).inv ((ModuleCat.kernelIsoKer (G.map g)).inv k), ?_⟩
  have h1 := ConcreteCategory.congr_hom (ModuleCat.kernelIsoKer_inv_kernel_ι (G.map g)) k
  have h2 := ConcreteCategory.congr_hom (PreservesKernel.iso_inv_ι G g)
    ((ModuleCat.kernelIsoKer (G.map g)).inv k)
  change (G.map (kernel.ι g)) ((PreservesKernel.iso G g).inv _) = z
  rw [show (G.map (kernel.ι g)) ((PreservesKernel.iso G g).inv
      ((ModuleCat.kernelIsoKer (G.map g)).inv k))
    = ((PreservesKernel.iso G g).inv ≫ G.map (kernel.ι g))
      ((ModuleCat.kernelIsoKer (G.map g)).inv k) from rfl, h2,
    ← ConcreteCategory.comp_apply, h1]
  rfl

end Kernels

end FreeCoords

/-! ### Restriction to a slice site, and coordinates with scalars in the base

Everything in this section is about an arbitrary site. A section of a sheaf of modules over an
object `U` is restricted along a morphism (`res`, `resR`) and read as a global section of the
slice `M.over U` (`overSection`), and the coordinates of a section of `free ι` over an object
`V` of the slice site are expressed with scalars in `S(V.left)` rather than in the structure
sheaf of the slice site (`coordsOver`, `ofCoordsOver`).

That second coordinate layer is the whole point of the section. `(S.over U).obj.obj (op V)` and
`S.obj.obj (op V.left)` are definitionally equal but *not* interchangeable for `rw` or for
instance synthesis — Lean reports "target expression is not type-correct under the `implicit`
transparency level" — so a statement that has to spell its scalars in the base, as the
sectionwise relations of Tag 03DL do, cannot be rewritten into the slice-site spelling that
`freeCoord`, `kernel` and `exists_kernel_section` use. The defining equations below cross that
boundary with `:=` and `exact`, which are defeq-tolerant, and every statement afterwards stays
on one side of it. -/

section Slice

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The restriction of a section of `M`. -/
noncomputable def res (M : SheafOfModules.{u} R) {U V : C} (f : V ⟶ U)
    (m : ToType (M.val.obj (op U))) : ToType (M.val.obj (op V)) :=
  M.val.map f.op m

/-- Two restrictions are the restriction along the composition. -/
lemma res_res (M : SheafOfModules.{u} R) {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (m : ToType (M.val.obj (op U))) : res M g (res M f m) = res M (g ≫ f) m :=
  (M.val.map_comp_apply f.op g.op m).symm

/-- The restriction along the identity is the identity. -/
lemma res_id (M : SheafOfModules.{u} R) {U : C} (m : ToType (M.val.obj (op U))) :
    res M (𝟙 U) m = m := by
  rw [res, show (𝟙 U).op = 𝟙 (op U) from rfl]
  exact congrFun (congrArg (fun h ↦ (ConcreteCategory.hom h : _ → _)) (M.val.map_id (op U))) m

/-- The restriction of a section of the sheaf of rings. -/
noncomputable def resR (R : Sheaf J RingCat.{u}) {U V : C} (f : V ⟶ U)
    (a : ToType (R.obj.obj (op U))) : ToType (R.obj.obj (op V)) :=
  R.obj.map f.op a

/-- Restriction is semilinear. -/
lemma res_smul (M : SheafOfModules.{u} R) {U V : C} (f : V ⟶ U)
    (a : ToType (R.obj.obj (op U))) (m : ToType (M.val.obj (op U))) :
    res M f (a • m) = resR R f a • res M f m :=
  M.val.map_smul f.op a m

/-- Restriction commutes with finite sums. -/
lemma res_sum (M : SheafOfModules.{u} R) {U V : C} (f : V ⟶ U) {ι : Type*}
    (t : Finset ι) (m : ι → ToType (M.val.obj (op U))) :
    res M f (∑ i ∈ t, m i) = ∑ i ∈ t, res M f (m i) :=
  map_sum (M.val.map f.op).hom m t

/-- The restriction of zero is zero. -/
lemma res_zero (M : SheafOfModules.{u} R) {U V : C} (f : V ⟶ U) :
    res M f (0 : ToType (M.val.obj (op U))) = 0 :=
  map_zero (M.val.map f.op).hom

/-- Restriction in the sheaf of rings is multiplicative. -/
lemma resR_mul (R : Sheaf J RingCat.{u}) {U V : C} (f : V ⟶ U)
    (a b : ToType (R.obj.obj (op U))) : resR R f (a * b) = resR R f a * resR R f b :=
  map_mul (R.obj.map f.op).hom a b

/-- Restriction in the sheaf of rings commutes with differences. -/
lemma resR_sub (R : Sheaf J RingCat.{u}) {U V : C} (f : V ⟶ U)
    (a b : ToType (R.obj.obj (op U))) : resR R f (a - b) = resR R f a - resR R f b :=
  map_sub (R.obj.map f.op).hom a b

/-- Restriction in the sheaf of rings sends `1` to `1`. -/
lemma resR_one (R : Sheaf J RingCat.{u}) {U V : C} (f : V ⟶ U) :
    resR R f (1 : ToType (R.obj.obj (op U))) = 1 :=
  map_one (R.obj.map f.op).hom

/-- Restriction in the sheaf of rings sends `0` to `0`. -/
lemma resR_zero (R : Sheaf J RingCat.{u}) {U V : C} (f : V ⟶ U) :
    resR R f (0 : ToType (R.obj.obj (op U))) = 0 :=
  map_zero (R.obj.map f.op).hom

/-- Restriction in the sheaf of rings commutes with finite sums. -/
lemma resR_sum (R : Sheaf J RingCat.{u}) {U V : C} (f : V ⟶ U) {ι : Type*} (t : Finset ι)
    (a : ι → ToType (R.obj.obj (op U))) :
    resR R f (∑ i ∈ t, a i) = ∑ i ∈ t, resR R f (a i) :=
  map_sum (R.obj.map f.op).hom a t

/-- Two restrictions in the sheaf of rings are the restriction along the composition. -/
lemma resR_resR (R : Sheaf J RingCat.{u}) {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (a : ToType (R.obj.obj (op U))) : resR R g (resR R f a) = resR R (g ≫ f) a :=
  (congrFun (congrArg (fun h ↦ (ConcreteCategory.hom h : _ → _))
    (R.obj.map_comp f.op g.op)) a).symm

/-- The restriction of a section of the sheaf of rings to an object over `U`. -/
noncomputable def resROver (R : Sheaf J RingCat.{u}) {U : C} (V : Over U)
    (a : ToType (R.obj.obj (op U))) : ToType ((R.over U).obj.obj (op V)) :=
  R.obj.map V.hom.op a

/-- A section of `M` over `U` as a global section of the restriction of `M` to `U`. -/
noncomputable def overSection (M : SheafOfModules.{u} R) {U : C}
    (m : ToType (M.val.obj (op U))) : (M.over U).sections :=
  PresheafOfModules.sectionsMk (fun V ↦ M.val.map (V.unop.hom).op m) (by
    intro V W f
    change M.val.map f.unop.left.op (M.val.map (V.unop.hom).op m) = _
    rw [← M.val.map_comp_apply]
    exact M.val.congr_map_apply (congrArg Quiver.Hom.op (Over.w f.unop)) m)

/-- A global section of the restriction of `M` to `U` is `overSection` of its value over `U`. -/
lemma overSection_eval_eq (M : SheafOfModules.{u} R) {U : C} (t : (M.over U).sections) :
    overSection M (t.eval (op (Over.mk (𝟙 U)))) = t :=
  PresheafOfModules.sections_ext _ _ fun V ↦
    t.property (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U)).op

/-- The morphism from a free module to the restriction of `M` to `U` that sections of `M` over `U`
give. -/
noncomputable def freeToOver (M : SheafOfModules.{u} R) {U : C}
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {ι : Type u}
    (s : ι → ToType (M.val.obj (op U))) : free (R := R.over U) ι ⟶ M.over U :=
  (freeHomEquiv _).symm fun i ↦ overSection M (s i)

/-- The morphism `freeToOver M s` sends the section with coordinates `c` to `∑ c i • s i`. -/
lemma freeToOver_app_freeMk (M : SheafOfModules.{u} R) {U : C}
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {ι : Type u} [Fintype ι]
    (s : ι → ToType (M.val.obj (op U))) (V : (Over U)ᵒᵖ)
    (c : ι → ToType ((R.over U).obj.obj V)) :
    (freeToOver M s).val.app V (freeMk V c)
      = ∑ i : ι, c i • (overSection M (s i)).eval V := by
  rw [app_freeMk]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [freeToOver, ιFree_comp_freeHomEquiv_symm, unitHomEquiv_symm_app_unitOne]

/-- Every morphism from a free module to the restriction of `M` to `U` is `freeToOver`. -/
lemma freeHomEquiv_symm_eq_freeToOver (M : SheafOfModules.{u} R) {U : C}
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {ι : Type u}
    (t : ι → (M.over U).sections) :
    (freeHomEquiv (M.over U)).symm t
      = freeToOver M (U := U) (fun i ↦ (t i).eval (op (Over.mk (𝟙 U)))) :=
  congrArg _ (funext fun i ↦ (overSection_eval_eq M (t i)).symm)

/-! #### Coordinates over an object of the slice site

`ofCoordsOver` and `coordsOver` repackage `freeMk` and `freeCoord` so that the coordinates live
in `R(V.left)` for an object `V` of the slice site rather than in the structure sheaf of that
site. This is the layer that crosses the transparency boundary described above; it is crossed
exactly in the two defining equations and in the two formulas that evaluate a morphism on such a
section, each of which is proved by `:=` or `exact`. -/

/-- The section of a free module over an object `V` over `U` with coordinates in `R(V)`. -/
noncomputable def ofCoordsOver {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [Fintype ι] (V : Over U)
    (c : ι → ToType (R.obj.obj (op V.left))) :
    ToType ((free (R := R.over U) ι).val.obj (op V)) :=
  freeMk (op V) c

/-- The coordinates in `R(V)` of a section of a free module over an object `V` over `U`. -/
noncomputable def coordsOver {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] (V : Over U)
    (e : ToType ((free (R := R.over U) ι).val.obj (op V))) (i : ι) :
    ToType (R.obj.obj (op V.left)) :=
  freeCoord (op V) e i

/-- The coordinates of `ofCoordsOver c` are `c`. -/
lemma coordsOver_ofCoordsOver {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] [Fintype ι] (V : Over U) (c : ι → ToType (R.obj.obj (op V.left))) :
    coordsOver V (ofCoordsOver V c) = c :=
  freeCoord_freeMk _ _

/-- A section of a finite free module is `ofCoordsOver` of its coordinates. -/
lemma ofCoordsOver_coordsOver {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] [Fintype ι] (V : Over U)
    (e : ToType ((free (R := R.over U) ι).val.obj (op V))) :
    ofCoordsOver V (coordsOver V e) = e :=
  freeMk_freeCoord _ _

/-- The sections of a finite free module over `V` are the families in `R(V)`. -/
lemma coordsOver_bijective {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] [Finite ι] (V : Over U) :
    Function.Bijective (coordsOver (R := R) (ι := ι) V) := by
  cases nonempty_fintype ι
  exact Function.bijective_iff_has_inverse.2
    ⟨ofCoordsOver V, ofCoordsOver_coordsOver V, coordsOver_ofCoordsOver V⟩

/-- The map `coordsOver` commutes with restriction. -/
lemma coordsOver_map {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] {V W : Over U} (g : W ⟶ V)
    (e : ToType ((free (R := R.over U) ι).val.obj (op V))) (i : ι) :
    coordsOver W ((free (R := R.over U) ι).val.map g.op e) i
      = resR R g.left (coordsOver V e i) :=
  freeCoord_map g.op e i

/-- The morphism `freeToOver M s` sends `ofCoordsOver c` to `∑ c i • s i`. -/
lemma freeToOver_app_ofCoordsOver (M : SheafOfModules.{u} R) {U : C}
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {ι : Type u} [Fintype ι]
    (s : ι → ToType (M.val.obj (op U))) (V : Over U)
    (c : ι → ToType (R.obj.obj (op V.left))) :
    (freeToOver M s).val.app (op V) (ofCoordsOver V c)
      = ∑ i : ι, c i • res M V.hom (s i) :=
  freeToOver_app_freeMk M s (op V) c

/-! #### Coordinates over a morphism of the site

The same layer indexed by a morphism `f : W ⟶ U` rather than by an object of the slice site.
`Over.mk f` and an arbitrary `V : Over U` with `V.hom = f` are definitionally but not
syntactically equal, so both forms are needed: a statement about sections over `W` wants the
first, and a statement quantified over the slice site wants the second. -/

/-- The section of a free module over `f : W ⟶ U` with coordinates in `R(W)`. -/
noncomputable def ofCoords {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [Fintype ι] {W : C}
    (f : W ⟶ U) (c : ι → ToType (R.obj.obj (op W))) :
    ToType ((free (R := R.over U) ι).val.obj (op (Over.mk f))) :=
  freeMk (op (Over.mk f)) c

/-- The coordinates in `R(W)` of a section of a free module over `f : W ⟶ U`. -/
noncomputable def coords {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] {W : C}
    (f : W ⟶ U) (e : ToType ((free (R := R.over U) ι).val.obj (op (Over.mk f)))) (i : ι) :
    ToType (R.obj.obj (op W)) :=
  freeCoord (op (Over.mk f)) e i

/-- The coordinates of `ofCoords f c` are `c`. -/
lemma coords_ofCoords {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] [Fintype ι] {W : C} (f : W ⟶ U)
    (c : ι → ToType (R.obj.obj (op W))) :
    coords f (ofCoords f c) = c :=
  freeCoord_freeMk _ _

/-- A section of a finite free module over `f` is `ofCoords` of its coordinates. -/
lemma ofCoords_coords {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] [Fintype ι] {W : C} (f : W ⟶ U)
    (e : ToType ((free (R := R.over U) ι).val.obj (op (Over.mk f)))) :
    ofCoords f (coords f e) = e :=
  freeMk_freeCoord _ _

/-- The map `coords` commutes with restriction. -/
lemma coords_map {U : C} [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {ι : Type u} [DecidableEq ι] {V W : C} (f : V ⟶ U) (h : W ⟶ V)
    (e : ToType ((free (R := R.over U) ι).val.obj (op (Over.mk f)))) (i : ι) :
    coords (h ≫ f) ((free (R := R.over U) ι).val.map
        (Over.homMk h : Over.mk (h ≫ f) ⟶ Over.mk f).op e) i = resR R h (coords f e i) :=
  freeCoord_map _ e i

/-- The morphism `freeToOver M s` sends `ofCoords f c` to `∑ c i • s i`. -/
lemma freeToOver_app_ofCoords (M : SheafOfModules.{u} R) {U : C}
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}] {ι : Type u} [Fintype ι]
    (s : ι → ToType (M.val.obj (op U))) {V : C} (f : V ⟶ U)
    (c : ι → ToType (R.obj.obj (op V))) :
    (freeToOver M s).val.app (op (Over.mk f)) (ofCoords f c)
      = ∑ i : ι, c i • res M f (s i) :=
  freeToOver_app_freeMk M s (op (Over.mk f)) c

end Slice

/-! ### Restricting a sheaf of modules on a space to an open subset -/

section Opens

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology (X : Type u)) RingCat.{u}}

/-- There is at most one morphism between two open sets over `U`. -/
instance subsingleton_over_hom (U : Opens X) (V W : Over U) : Subsingleton (V ⟶ W) :=
  ⟨fun _ _ ↦ by ext : 1; subsingleton⟩

/-! ### Local presentation data at a point -/

/-- Finitely many generators and relations of `M` near `x`. -/
@[ega "0 5.2.5" "local clause at a point"]
structure LocalPresentation (M : SheafOfModules.{u} R) (x : X) where
  /-- the neighbourhood on which the presentation lives -/
  nhd : Opens X
  /-- the neighbourhood contains the point -/
  mem_nhd : x ∈ nhd
  /-- index type of the generators -/
  Gen : Type u
  /-- index type of the relations -/
  Rel : Type u
  /-- there are finitely many generators -/
  fintypeGen : Fintype Gen
  /-- there are finitely many relations -/
  fintypeRel : Fintype Rel
  /-- the generating sections -/
  gens : Gen → ToType (M.val.obj (op nhd))
  /-- the relations, as a `Rel`-indexed family of `Gen`-tuples of sections of the structure
  sheaf -/
  rel : Rel → Gen → ToType (R.obj.obj (op nhd))
  /-- each relation is indeed a relation between the generators -/
  rel_apply : ∀ l, ∑ k : Gen, rel l k • gens k = 0
  /-- the generators generate locally -/
  generates : ∀ ⦃V : Opens X⦄ (f : V ⟶ nhd) (t : ToType (M.val.obj (op V))) (y : X), y ∈ V →
    ∃ (W : Opens X) (g : W ⟶ V), y ∈ W ∧ ∃ c : Gen → ToType (R.obj.obj (op W)),
      res M g t = ∑ k : Gen, c k • res M (g ≫ f) (gens k)
  /-- the relations generate all relations locally -/
  relations : ∀ ⦃V : Opens X⦄ (f : V ⟶ nhd) (z : Gen → ToType (R.obj.obj (op V))),
    (∑ k : Gen, z k • res M f (gens k) = 0) → ∀ y ∈ V,
    ∃ (W : Opens X) (g : W ⟶ V), y ∈ W ∧ ∃ b : Rel → ToType (R.obj.obj (op W)),
      ∀ k : Gen, resR R g (z k) = ∑ l : Rel, b l * resR R (g ≫ f) (rel l k)

attribute [instance] LocalPresentation.fintypeGen LocalPresentation.fintypeRel

/-! ### Extracting local presentation data from finite presentation -/

/-- A section lifts along an epimorphism near every point, over an open set `U`. -/
lemma exists_nbhd_mem_range_of_epi {U : Opens X} {N P : SheafOfModules.{u} (R.over U)}
    (f : N ⟶ P) [Epi f] (V : Over U) (t : ToType (P.val.obj (op V))) (y : X) (hy : y ∈ V.left) :
    ∃ (W : Opens X) (h : W ⟶ V.left), y ∈ W ∧
      ∃ z, f.val.app (op (Over.mk (h ≫ V.hom))) z
        = P.val.map (Over.homMk h : Over.mk (h ≫ V.hom) ⟶ V).op t := by
  have hS := EpiMono.imageSieve_mem_of_epi f t
  rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology] at hS
  obtain ⟨W, h, hmem, hyW⟩ := hS y hy
  rw [Sieve.overEquiv_iff] at hmem
  exact ⟨W, h, hyW, hmem⟩

/-- The statement of `exists_nbhd_mem_range_of_epi` for an inclusion of open sets. -/
lemma exists_nbhd_mem_range_of_epi' {U : Opens X} {N P : SheafOfModules.{u} (R.over U)}
    (φ : N ⟶ P) [Epi φ] {V : Opens X} (f : V ⟶ U)
    (t : ToType (P.val.obj (op (Over.mk f)))) (y : X) (hy : y ∈ V) :
    ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧
      ∃ z, φ.val.app (op (Over.mk (h ≫ f))) z
        = P.val.map (Over.homMk h : Over.mk (h ≫ f) ⟶ Over.mk f).op t :=
  exists_nbhd_mem_range_of_epi φ (Over.mk f) t y hy

/-- The matrix of a morphism of finite free modules over `U`. -/
noncomputable def freeMat {U : Opens X} {Rel Gen : Type u} [DecidableEq Gen]
    (χ : free (R := R.over U) Rel ⟶ free (R := R.over U) Gen) (l : Rel) (k : Gen) :
    ToType (R.obj.obj (op U)) :=
  coords (R := R) (𝟙 U) ((ιFree l ≫ χ).val.app (op (Over.mk (𝟙 U))) (unitOne _)) k

/-- The image of `1` commutes with restriction. -/
lemma app_unitOne_eq_map {U : Opens X} {N : SheafOfModules.{u} (R.over U)}
    (a : unit (R.over U) ⟶ N) {V W : (Over U)ᵒᵖ} (m : V ⟶ W) :
    a.val.app W (unitOne W) = N.val.map m (a.val.app V (unitOne V)) := by
  have h := PresheafOfModules.naturality_apply a.val m (unitOne (S := R.over U) V)
  rwa [show (unit (R.over U)).val.map m (unitOne (S := R.over U) V)
    = unitOne (S := R.over U) W from PresheafOfModules.unit_map_one _ m] at h

/-- The coordinates of the image of `1` over `V` are the restrictions of those over `U`. -/
lemma app_unitOne_eq_freeMk {U : Opens X} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (a : unit (R.over U) ⟶ free (R := R.over U) ι) (V : Over U) :
    a.val.app (op V) (unitOne _)
      = freeMk (op V) (fun k ↦ resROver R V
          (freeCoord (op (Over.mk (𝟙 U))) (a.val.app (op (Over.mk (𝟙 U))) (unitOne _)) k)) := by
  rw [← freeMk_freeCoord (S := R.over U) (ι := ι) (op V) (a.val.app (op V) (unitOne _))]
  refine congrArg _ (funext fun k ↦ ?_)
  rw [app_unitOne_eq_map a (Over.homMk V.hom : V ⟶ Over.mk (𝟙 U)).op]
  exact freeCoord_map ..

/-- A morphism of finite free modules is the multiplication by its matrix, over an object over `U`.
-/
lemma freeCoord_app_freeMk {U : Opens X} {Rel Gen : Type u} [Fintype Rel] [Finite Gen]
    [DecidableEq Gen] (χ : free (R := R.over U) Rel ⟶ free (R := R.over U) Gen) (V : Over U)
    (c : Rel → ToType ((R.over U).obj.obj (op V))) (k : Gen) :
    freeCoord (op V) (χ.val.app (op V) (freeMk (op V) c)) k
      = ∑ l : Rel, c l * resROver R V (freeMat χ l k) := by
  cases nonempty_fintype Gen
  rw [app_freeMk, show (∑ l : Rel, c l • (ιFree l ≫ χ).val.app (op V)
        (unitOne (S := R.over U) (op V)))
      = ∑ l : Rel, freeMk (op V) (fun k' ↦ c l * resROver R V (freeMat χ l k')) from
    Finset.sum_congr rfl fun l _ ↦ by
      rw [app_unitOne_eq_freeMk (ιFree l ≫ χ) V, freeMk_smul]
      rfl, freeMk_sum, freeCoord_freeMk]

/-- A morphism of finite free modules is the multiplication by its matrix. -/
lemma coords_app_ofCoords {U : Opens X} {Rel Gen : Type u} [Fintype Rel] [Finite Gen]
    [DecidableEq Gen] (χ : free (R := R.over U) Rel ⟶ free (R := R.over U) Gen) {V : Opens X}
    (f : V ⟶ U) (c : Rel → ToType (R.obj.obj (op V))) (k : Gen) :
    coords f (χ.val.app (op (Over.mk f)) (ofCoords f c)) k
      = ∑ l : Rel, c l * resR R f (freeMat χ l k) :=
  freeCoord_app_freeMk χ (Over.mk f) c k

/-- If the composition of a morphism of free modules with `g` is zero, then `g` annihilates the rows
of the matrix. -/
lemma app_ofCoords_freeMat {U : Opens X} {Rel Gen : Type u} [Fintype Gen] [DecidableEq Gen]
    {N : SheafOfModules.{u} (R.over U)}
    (χ : free (R := R.over U) Rel ⟶ free (R := R.over U) Gen)
    (g : free (R := R.over U) Gen ⟶ N) (hχ : χ ≫ g = 0) (l : Rel) :
    g.val.app (op (Over.mk (𝟙 U))) (ofCoords (𝟙 U) (freeMat χ l)) = 0 := by
  rw [show ofCoords (𝟙 U) (freeMat χ l)
      = (ιFree l ≫ χ).val.app (op (Over.mk (𝟙 U)))
          (unitOne (S := R.over U) (op (Over.mk (𝟙 U)))) from
    ofCoords_coords (ι := Gen) (𝟙 U) _,
    show g.val.app (op (Over.mk (𝟙 U))) ((ιFree l ≫ χ).val.app (op (Over.mk (𝟙 U)))
        (unitOne (S := R.over U) (op (Over.mk (𝟙 U)))))
      = ((ιFree l ≫ χ) ≫ g).val.app (op (Over.mk (𝟙 U)))
          (unitOne (S := R.over U) (op (Over.mk (𝟙 U)))) from rfl,
    show (ιFree l ≫ χ) ≫ g = 0 from by rw [Category.assoc, hχ, comp_zero]]
  exact zero_app_apply _ _

/-- If `freeToOver M s` is an epimorphism, then the `s i` generate `M` locally. -/
lemma generates_of_epi (M : SheafOfModules.{u} R) {U : Opens X} {ι : Type u} [Fintype ι]
    (u : ι → ToType (M.val.obj (op U))) [Epi (freeToOver M u)]
    ⦃V : Opens X⦄ (f : V ⟶ U) (t : ToType (M.val.obj (op V))) (y : X) (hy : y ∈ V) :
    ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧ ∃ c : ι → ToType (R.obj.obj (op W)),
      res M h t = ∑ k : ι, c k • res M (h ≫ f) (u k) := by
  classical
  obtain ⟨W, h, hyW, z, hz⟩ := exists_nbhd_mem_range_of_epi' (freeToOver M u) f t y hy
  refine ⟨W, h, hyW, coords (R := R) (h ≫ f) z, ?_⟩
  refine Eq.symm (Eq.trans (Eq.trans
    (freeToOver_app_ofCoords M u (h ≫ f) (coords (R := R) (ι := ι) (h ≫ f) z)).symm
    (congrArg (fun e ↦ (freeToOver M u).val.app (op (Over.mk (h ≫ f))) e)
      (ofCoords_coords (h ≫ f) z))) hz)

/-- Let `g` be the cokernel of a morphism of finite free modules.  A section that `g` annihilates is
locally a combination of the rows of the matrix. -/
lemma exists_nbhd_coords_eq {U : Opens X} {Rel Gen : Type u} [Fintype Rel] [Fintype Gen]
    [DecidableEq Gen] {N : SheafOfModules.{u} (R.over U)}
    (g : free (R := R.over U) Gen ⟶ N) (κ : free (R := R.over U) Rel ⟶ kernel g) [Epi κ]
    {V : Opens X} (f : V ⟶ U) (z : Gen → ToType (R.obj.obj (op V)))
    (hζ : g.val.app (op (Over.mk f)) (ofCoords f z) = 0) (y : X) (hy : y ∈ V) :
    ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧ ∃ b : Rel → ToType (R.obj.obj (op W)),
      ∀ k : Gen, resR R h (z k)
        = ∑ l : Rel, b l * resR R (h ≫ f) (freeMat (κ ≫ kernel.ι g) l k) := by
  classical
  obtain ⟨w, hw⟩ := exists_kernel_section g (op (Over.mk f)) (ofCoords f z) hζ
  obtain ⟨W, h, hyW, b, hb⟩ := exists_nbhd_mem_range_of_epi' κ f w y hy
  refine ⟨W, h, hyW, coords (R := R) (h ≫ f) b, fun k ↦ ?_⟩
  have e1 : (κ ≫ kernel.ι g).val.app (op (Over.mk (h ≫ f))) b
      = (kernel.ι g).val.app (op (Over.mk (h ≫ f)))
          (κ.val.app (op (Over.mk (h ≫ f))) b) := rfl
  have e2 := congrArg (fun e ↦ (kernel.ι g).val.app (op (Over.mk (h ≫ f))) e) hb
  have e3 := PresheafOfModules.naturality_apply (kernel.ι g).val
    (Over.homMk h : Over.mk (h ≫ f) ⟶ Over.mk f).op w
  have e4 := congrArg (fun e ↦ (free (R := R.over U) Gen).val.map
    (Over.homMk h : Over.mk (h ≫ f) ⟶ Over.mk f).op e) hw
  have hcoord := congrArg (fun e ↦ coords (ι := Gen) (h ≫ f) e k)
    (e1.trans (e2.trans (e3.trans e4)))
  have hA := (congrArg (fun e ↦ coords (R := R) (ι := Gen) (h ≫ f)
      ((κ ≫ kernel.ι g).val.app (op (Over.mk (h ≫ f))) e) k)
    (ofCoords_coords (h ≫ f) b)).symm.trans
      (coords_app_ofCoords (κ ≫ kernel.ι g) (h ≫ f) (coords (R := R) (ι := Rel) (h ≫ f) b) k)
  have hR : coords (ι := Gen) (h ≫ f)
        ((free (R := R.over U) Gen).val.map
          (Over.homMk h : Over.mk (h ≫ f) ⟶ Over.mk f).op (ofCoords f z)) k
      = resR R h (z k) :=
    (coords_map (R := R) f h (ofCoords f z) k).trans
      (congrArg (fun c : Gen → ToType (R.obj.obj (op V)) ↦ resR R h (c k))
        (coords_ofCoords f z))
  exact hR.symm.trans (hcoord.symm.trans hA)

section GeneratingSections

variable (M : SheafOfModules.{u} R) {U : Opens X} (σ : (M.over U).GeneratingSections)

/-- Generating sections of the restriction of `M` to `U`, as sections of `M` over `U`. -/
noncomputable def genGens (k : σ.I) : ToType (M.val.obj (op U)) :=
  (σ.s k).eval (op (Over.mk (𝟙 U)))

/-- The morphism from the free module of generating sections is that of `genGens`. -/
lemma genGens_π : σ.π = freeToOver M (genGens M σ) :=
  freeHomEquiv_symm_eq_freeToOver M _

/-- The morphism from the free module that `genGens` gives is an epimorphism. -/
lemma epi_freeToOver_genGens : Epi (freeToOver M (genGens M σ)) := by
  rw [← genGens_π]; exact σ.epi

end GeneratingSections

section Presentation

variable (M : SheafOfModules.{u} R) {U : Opens X} (P : (M.over U).Presentation)

/-- The matrix of the relations of a presentation. -/
noncomputable def presRel [DecidableEq P.generators.I] (l : P.relations.I)
    (k : P.generators.I) : ToType (R.obj.obj (op U)) :=
  freeMat (P.relations.π ≫ kernel.ι P.generators.π) l k

/-- The epimorphism of a presentation sends the section with coordinates `c` to `∑ c k • s k`. -/
lemma presGens_app [Fintype P.generators.I] {V : Opens X} (f : V ⟶ U)
    (c : P.generators.I → ToType (R.obj.obj (op V))) :
    P.generators.π.val.app (op (Over.mk f)) (ofCoords f c)
      = ∑ k : P.generators.I, c k • res M f (genGens M P.generators k) := by
  rw [genGens_π]
  exact freeToOver_app_ofCoords M _ f c

/-- The rows of the matrix of the relations are relations of the generators. -/
lemma presRel_apply [Fintype P.generators.I] [DecidableEq P.generators.I]
    (l : P.relations.I) : ∑ k : P.generators.I, presRel M P l k • genGens M P.generators k = 0 := by
  have hc : (P.relations.π ≫ kernel.ι P.generators.π) ≫ P.generators.π = 0 :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun g ↦ P.relations.π ≫ g) (kernel.condition P.generators.π)).trans comp_zero)
  have h0 := app_ofCoords_freeMat (P.relations.π ≫ kernel.ι P.generators.π) P.generators.π hc l
  rw [presGens_app] at h0
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h0
  exact congrArg (presRel M P l k • ·) (res_id _ _).symm

/-- A relation of the generators is locally a combination of the rows of the matrix of the
relations. -/
lemma presRel_relations [Fintype P.generators.I] [Fintype P.relations.I]
    [DecidableEq P.generators.I] ⦃V : Opens X⦄ (f : V ⟶ U)
    (z : P.generators.I → ToType (R.obj.obj (op V)))
    (hz : ∑ k : P.generators.I, z k • res M f (genGens M P.generators k) = 0) (y : X) (hy : y ∈ V) :
    ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧
      ∃ b : P.relations.I → ToType (R.obj.obj (op W)),
        ∀ k : P.generators.I, resR R h (z k)
          = ∑ l : P.relations.I, b l * resR R (h ≫ f) (presRel M P l k) := by
  classical
  have hζ : P.generators.π.val.app (op (Over.mk f)) (ofCoords f z) = 0 := by
    rw [presGens_app]; exact hz
  exact exists_nbhd_coords_eq P.generators.π P.relations.π f z hζ y hy

/-- Generators and relations near `x` from a finite presentation over `U`. -/
noncomputable def localPresentationOfPresentation [P.IsFinite] {x : X} (hx : x ∈ U) :
    LocalPresentation M x := by
  classical
  haveI : Fintype P.generators.I := Fintype.ofFinite _
  haveI : Fintype P.relations.I := Fintype.ofFinite _
  have := epi_freeToOver_genGens M P.generators
  exact
    { nhd := U
      mem_nhd := hx
      Gen := P.generators.I
      Rel := P.relations.I
      fintypeGen := inferInstance
      fintypeRel := inferInstance
      gens := genGens M P.generators
      rel := presRel M P
      rel_apply := presRel_apply M P
      generates := generates_of_epi M (genGens M P.generators)
      relations := presRel_relations M P }

end Presentation

/-- A module of finite presentation has finitely many generators and relations near every point. -/
theorem nonempty_localPresentation (M : SheafOfModules.{u} R) [M.IsFinitePresentation] (x : X) :
    Nonempty (LocalPresentation M x) := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  obtain ⟨i₀, hi₀⟩ : ∃ i, x ∈ q.X i := by
    have h : IsOpenCover q.X := (Opens.coversTop_iff (X : Type u) q.X).1 q.coversTop
    have hx : x ∈ (⨆ i, q.X i) := by rw [h.iSup_eq_top]; exact Opens.mem_top x
    simpa using hx
  have := hq.isFinite_presentation i₀
  exact ⟨localPresentationOfPresentation M (q.presentation i₀) hi₀⟩

/-! ### Germs of sections -/

section Germs

variable (M : SheafOfModules.{u} R) (x : X)

/-- The germ at `x` of a section of `M`. -/
noncomputable def germ {U : Opens X} (hx : x ∈ U) (m : ToType (M.val.obj (op U))) :
    ToType (TopCat.Presheaf.stalk M.val.presheaf x) :=
  TopCat.Presheaf.germ M.val.presheaf U x hx m

variable {M}

/-- The germ of `a • m` is the product of the germs. -/
lemma germ_smul {U : Opens X} (hx : x ∈ U) (a : ToType (R.obj.obj (op U)))
    (m : ToType (M.val.obj (op U))) :
    germ M x hx (a • m)
      = TopCat.Presheaf.germ R.obj U x hx a • germ M x hx m :=
  PresheafOfModules.germ_ringCat_smul M.val x U hx a m

/-- The germ of a finite sum is the sum of the germs. -/
lemma germ_sum {U : Opens X} (hx : x ∈ U) {ι : Type*} (t : Finset ι)
    (m : ι → ToType (M.val.obj (op U))) :
    germ M x hx (∑ i ∈ t, m i) = ∑ i ∈ t, germ M x hx (m i) :=
  map_sum (TopCat.Presheaf.germ M.val.presheaf U x hx).hom m t

/-- The germ of zero is zero. -/
lemma germ_zero {U : Opens X} (hx : x ∈ U) :
    germ M x hx (0 : ToType (M.val.obj (op U))) = 0 :=
  map_zero (TopCat.Presheaf.germ M.val.presheaf U x hx).hom

/-- The germ of a restriction is that of the section. -/
lemma germ_res {U V : Opens X} (h : V ⟶ U) (hx : x ∈ V) (m : ToType (M.val.obj (op U))) :
    germ M x hx (res M h m) = germ M x (h.le hx) m :=
  TopCat.Presheaf.germ_res_apply M.val.presheaf h x hx m

/-- Two sections with the same germ at `x` agree near `x`. -/
lemma exists_res_eq {U : Opens X} (hx : x ∈ U) (m m' : ToType (M.val.obj (op U)))
    (hmm : germ M x hx m = germ M x hx m') :
    ∃ (W : Opens X) (h : W ⟶ U), x ∈ W ∧ res M h m = res M h m' := by
  obtain ⟨W, hxW, i₁, i₂, he⟩ := TopCat.Presheaf.germ_eq M.val.presheaf x hx hx m m' hmm
  refine ⟨W, i₁, hxW, ?_⟩
  rw [show res M i₁ m = M.val.presheaf.map i₁.op m from rfl, he,
    Subsingleton.elim i₂ i₁]
  rfl

/-- Finitely many neighbourhoods of a point contain a common one. -/
lemma exists_nbhd_le {ι : Type*} [Finite ι] (W : ι → Opens X) (hW : ∀ i, x ∈ W i) :
    ∃ V : Opens X, x ∈ V ∧ ∀ i, V ≤ W i := by
  classical
  cases nonempty_fintype ι
  refine ⟨Finset.univ.inf W, ?_, fun i ↦ Finset.inf_le (Finset.mem_univ i)⟩
  have key : ∀ t : Finset ι, x ∈ t.inf W := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert a s _ ih => rw [Finset.inf_insert]; exact ⟨hW a, ih⟩
  exact key _

end Germs

/-! ### Trivialisation from injectivity plus local surjectivity -/

section Trivialise

variable (M : SheafOfModules.{u} R) {U : Opens X} {ι : Type u} [Fintype ι]
  (s : ι → ToType (M.val.obj (op U)))

/-- The morphism `freeToOver M s` on the coordinates of a section. -/
lemma freeToOver_app_eq_sum [DecidableEq ι] (V : (Over U)ᵒᵖ)
    (e : ToType ((free (R := R.over U) ι).val.obj V)) :
    (freeToOver M s).val.app V e
      = ∑ i : ι, freeCoord (S := R.over U) V e i • (overSection M (s i)).eval V := by
  conv_lhs => rw [← freeMk_freeCoord (S := R.over U) (ι := ι) V e]
  exact freeToOver_app_freeMk M s V _

/-- If `c ↦ ∑ c i • s i` is injective over every open set, then `freeToOver M s` is a monomorphism.
-/
lemma mono_freeToOver
    (hinj : ∀ ⦃V : Opens X⦄ (f : V ⟶ U), Function.Injective
      (fun c : ι → ToType (R.obj.obj (op V)) ↦ ∑ i : ι, c i • res M f (s i))) :
    Mono (freeToOver M s) := by
  classical
  refine (SheafOfModules.forget (R.over U)).mono_of_mono_map
    (PresheafOfModules.mono_of_injective fun V e e' hee ↦ ?_)
  refine (freeCoord_bijective (S := R.over U) (ι := ι) V).1 (hinj V.unop.hom ?_)
  exact (freeToOver_app_eq_sum M s V e).symm.trans
    (hee.trans (freeToOver_app_eq_sum M s V e'))

/-- If the `s i` generate `M` locally, then `freeToOver M s` is an epimorphism. -/
lemma epi_freeToOver
    (hsurj : ∀ ⦃V : Opens X⦄ (f : V ⟶ U) (t : ToType (M.val.obj (op V))) (y : X), y ∈ V →
      ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧ ∃ c : ι → ToType (R.obj.obj (op W)),
        res M h t = ∑ i : ι, c i • res M (h ≫ f) (s i)) :
    Epi (freeToOver M s) := by
  classical
  refine EpiMono.epi_of_isLocallySurjective (freeToOver M s) ⟨fun {V} t ↦ ?_⟩
  rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology]
  intro y hy
  obtain ⟨W, h, hyW, c, hc⟩ := hsurj V.hom t y hy
  refine ⟨W, h, ?_, hyW⟩
  rw [Sieve.overEquiv_iff]
  exact ⟨ofCoords (h ≫ V.hom) c,
    (freeToOver_app_ofCoords M s (h ≫ V.hom) c).trans hc.symm⟩

/-- If the `s i` generate `M` locally over `U` and have no relation, then the restriction of `M` to
`U` is free. -/
theorem nonempty_over_iso_free_of_inj_of_surj
    (hinj : ∀ ⦃V : Opens X⦄ (f : V ⟶ U), Function.Injective
      (fun c : ι → ToType (R.obj.obj (op V)) ↦ ∑ i : ι, c i • res M f (s i)))
    (hsurj : ∀ ⦃V : Opens X⦄ (f : V ⟶ U) (t : ToType (M.val.obj (op V))) (y : X), y ∈ V →
      ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧ ∃ c : ι → ToType (R.obj.obj (op W)),
        res M h t = ∑ i : ι, c i • res M (h ≫ f) (s i)) :
    Nonempty (M.over U ≅ free (R := R.over U) ι) :=
  have _ := mono_freeToOver M s hinj
  have _ := epi_freeToOver M s hsurj
  have _ : IsIso (freeToOver M s) := isIso_of_mono_of_epi _
  ⟨(asIso (freeToOver M s)).symm⟩

end Trivialise

/-! ### Spreading a free stalk to a neighbourhood -/

section StalkFree

/-- The restriction of a combination is the combination of the restrictions. -/
lemma res_sum_smul (M : SheafOfModules.{u} R) {U V : Opens X} (f : V ⟶ U) {ι : Type*}
    (t : Finset ι) (c : ι → ToType (R.obj.obj (op U))) (m : ι → ToType (M.val.obj (op U))) :
    res M f (∑ i ∈ t, c i • m i) = ∑ i ∈ t, resR R f (c i) • res M f (m i) := by
  rw [res_sum]
  exact Finset.sum_congr rfl fun i _ ↦ res_smul M f (c i) (m i)

/-- The germ of the restriction of a section of the sheaf of rings is that of the section. -/
lemma germR_res (x : X) {U V : Opens X} (h : V ⟶ U) (hx : x ∈ V)
    (a : ToType (R.obj.obj (op U))) :
    TopCat.Presheaf.germ R.obj V x hx (resR R h a)
      = TopCat.Presheaf.germ R.obj U x (h.le hx) a :=
  TopCat.Presheaf.germ_res_apply R.obj h x hx a

/-- A section of the sheaf of rings with germ zero at `x` is zero near `x`. -/
lemma exists_resR_eq_zero (x : X) {U : Opens X} (hx : x ∈ U)
    (a : ToType (R.obj.obj (op U))) (ha : TopCat.Presheaf.germ R.obj U x hx a = 0) :
    ∃ (W : Opens X) (h : W ⟶ U), x ∈ W ∧ resR R h a = 0 := by
  obtain ⟨W, hxW, i₁, i₂, he⟩ :=
    TopCat.Presheaf.germ_eq R.obj x hx hx a 0 (ha.trans (map_zero _).symm)
  exact ⟨W, i₁, hxW, he.trans (map_zero _)⟩

/-- A section of the sheaf of rings that is locally zero is zero. -/
lemma eq_zero_of_locally_zero {V : Opens X} (a : ToType (R.obj.obj (op V)))
    (ha : ∀ y ∈ V, ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧ resR R h a = 0) : a = 0 := by
  refine TopCat.Presheaf.section_ext R V a 0 fun y hy ↦ ?_
  obtain ⟨W, h, hyW, h0⟩ := ha y hy
  calc TopCat.Presheaf.germ R.obj V y hy a
      = TopCat.Presheaf.germ R.obj W y hyW (resR R h a) :=
        (TopCat.Presheaf.germ_res_apply R.obj h y hyW a).symm
    _ = 0 := by rw [h0]; exact map_zero _
    _ = TopCat.Presheaf.germ R.obj V y hy 0 := (map_zero _).symm

/-- Finitely many neighbourhoods of a point of `U` contain a common one inside `U`. -/
lemma exists_nbhd_le' (x : X) (U : Opens X) (hxU : x ∈ U) {ι : Type*} [Finite ι]
    (W : ι → Opens X) (hW : ∀ i, x ∈ W i) :
    ∃ (V : Opens X) (_ : V ⟶ U), x ∈ V ∧ ∀ i, V ≤ W i := by
  obtain ⟨V, hxV, hle⟩ := exists_nbhd_le x (fun o : Option ι ↦ o.elim U W)
    (by rintro (_ | i) <;> [exact hxU; exact hW i])
  exact ⟨V, homOfLE (hle none), hxV, fun i ↦ hle (some i)⟩

/-- A finite basis of the stalk consists of the germs of sections over one open set. -/
lemma exists_sections_germ_eq (M : SheafOfModules.{u} R) (x : X) {ρ : Type u} [Finite ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) (U₀ : Opens X) (hxU₀ : x ∈ U₀) :
    ∃ (U : Opens X) (_ : U ⟶ U₀) (hx : x ∈ U) (s : ρ → ToType (M.val.obj (op U))),
      ∀ i, germ M x hx (s i) = bas i := by
  choose V hV m hm using fun i : ρ ↦ TopCat.Presheaf.exists_germ_eq M.val.presheaf (bas i)
  obtain ⟨U, h, hxU, hle⟩ := exists_nbhd_le' x U₀ hxU₀ V hV
  exact ⟨U, h, hxU, fun i ↦ res M (homOfLE (hle i)) (m i), fun i ↦
    (germ_res x (homOfLE (hle i)) hxU (m i)).trans (hm i)⟩

/-- If the germs of the `s i` are a basis of the stalk at `x`, then every section is a combination
of the `s i` near `x`. -/
lemma exists_res_eq_sum_of_basis (M : SheafOfModules.{u} R) (x : X) {ρ : Type u} [Fintype ρ]
    {U : Opens X} (hxU : x ∈ U) (s : ρ → ToType (M.val.obj (op U)))
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)))
    (hs : ∀ i, germ M x hxU (s i) = bas i)
    (t : ToType (M.val.obj (op U))) :
    ∃ (W : Opens X) (h : W ⟶ U) (_ : x ∈ W) (c : ρ → ToType (R.obj.obj (op W))),
      res M h t = ∑ i : ρ, c i • res M h (s i) := by
  classical
  choose V hV a ha using fun i : ρ ↦
    TopCat.Presheaf.exists_germ_eq R.obj (bas.repr (germ M x hxU t) i)
  obtain ⟨W₀, h₀, hxW₀, hle⟩ := exists_nbhd_le' x U hxU V hV
  have hgerm : germ M x hxW₀ (∑ i : ρ, resR R (homOfLE (hle i)) (a i) • res M h₀ (s i))
      = germ M x hxW₀ (res M h₀ t) := by
    rw [germ_sum, germ_res]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (bas.sum_repr (germ M x hxU t))
    rw [germ_smul, germR_res, germ_res, ha i, hs i]
  obtain ⟨W, h, hxW, he⟩ := exists_res_eq x hxW₀ _ _ hgerm
  refine ⟨W, h ≫ h₀, hxW, fun i ↦ resR R h (resR R (homOfLE (hle i)) (a i)), ?_⟩
  rw [← res_res M h₀ h t, ← he, res_sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [res_res]

end StalkFree

/-! ### Finite-sum identities -/

section SumIdentities

variable {Rr : Type*} [Ring Rr] {Mm : Type*} [AddCommGroup Mm] [Module Rr Mm]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The combination `∑ a i • ∑ A i k • m k` is `∑ (∑ a i A i k) • m k`. -/
lemma sum_smul_sum_smul (a : ι → Rr) (A : ι → κ → Rr) (m : κ → Mm) :
    ∑ i : ι, a i • (∑ k : κ, A i k • m k) = ∑ k : κ, (∑ i : ι, a i * A i k) • m k := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end SumIdentities

/-! ### The chart -/

section Chart

/-- The restriction of a relation `m = ∑ c i • n i`. -/
private lemma res_eq_sum_smul_res (M : SheafOfModules.{u} R) {U V W : Opens X} (g : V ⟶ U)
    (f : W ⟶ V) {ι : Type*} {t : Finset ι} {c : ι → ToType (R.obj.obj (op V))}
    {n : ι → ToType (M.val.obj (op U))} {m : ToType (M.val.obj (op V))}
    (h : m = ∑ i ∈ t, c i • res M g (n i)) :
    res M f m = ∑ i ∈ t, resR R f (c i) • res M (f ≫ g) (n i) :=
  ((congrArg (res M f) h).trans (res_sum_smul M f t c _)).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [res_res])

/-- The germ of a combination is the combination of the germs. -/
private lemma germ_sum_smul (M : SheafOfModules.{u} R) (x : X) {U : Opens X} (hx : x ∈ U)
    {ι : Type*} (t : Finset ι) (c : ι → ToType (R.obj.obj (op U)))
    (m : ι → ToType (M.val.obj (op U))) :
    germ M x hx (∑ i ∈ t, c i • m i)
      = ∑ i ∈ t, TopCat.Presheaf.germ R.obj U x hx (c i) • germ M x hx (m i) :=
  (germ_sum x hx t _).trans (Finset.sum_congr rfl fun i _ ↦ germ_smul x hx (c i) (m i))

/-- The germ of a sum of products is the sum of the products of the germs. -/
private lemma germR_sum_mul (x : X) {U : Opens X} (hx : x ∈ U) {ι : Type*} (t : Finset ι)
    (a b : ι → ToType (R.obj.obj (op U))) :
    TopCat.Presheaf.germ R.obj U x hx (∑ i ∈ t, a i * b i)
      = ∑ i ∈ t, TopCat.Presheaf.germ R.obj U x hx (a i)
          * TopCat.Presheaf.germ R.obj U x hx (b i) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ map_mul _ _ _)

/-- The restriction of a sum of products is the sum of the products of the restrictions. -/
private lemma resR_sum_mul {U V : Opens X} (f : V ⟶ U) {ι : Type*} (t : Finset ι)
    (a b : ι → ToType (R.obj.obj (op U))) :
    resR R f (∑ i ∈ t, a i * b i) = ∑ i ∈ t, resR R f (a i) * resR R f (b i) :=
  (resR_sum R f t _).trans (Finset.sum_congr rfl fun _ _ ↦ resR_mul R f _ _)

/-- A section of the sheaf of rings with restriction zero along `g` has restriction zero along `f ≫
g`. -/
private lemma resR_comp_eq_zero {U V W : Opens X} {g : V ⟶ U} {a : ToType (R.obj.obj (op U))}
    (h : resR R g a = 0) (f : W ⟶ V) : resR R (f ≫ g) a = 0 :=
  (resR_resR R g f a).symm.trans ((congrArg (resR R f) h).trans (resR_zero R f))

/-- If the stalk at `x` is free, then near `x` there are sections `s i` with germs the basis, and
matrices that express the generators in the `s i` and conversely. -/
private lemma exists_sections_matrices (M : SheafOfModules.{u} R) (x : X)
    {ρ : Type u} [Fintype ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) (LP : LocalPresentation M x) :
    ∃ (U : Opens X) (fU : U ⟶ LP.nhd) (hx : x ∈ U) (s : ρ → ToType (M.val.obj (op U)))
      (A : ρ → LP.Gen → ToType (R.obj.obj (op U)))
      (B : LP.Gen → ρ → ToType (R.obj.obj (op U))),
      (∀ i, germ M x hx (s i) = bas i) ∧
      (∀ i, s i = ∑ k : LP.Gen, A i k • res M fU (LP.gens k)) ∧
      ∀ k, res M fU (LP.gens k) = ∑ i : ρ, B k i • s i := by
  obtain ⟨U₁, g₁, hxU₁, s₁, hs₁⟩ := exists_sections_germ_eq M x bas LP.nhd LP.mem_nhd
  choose Wa ga hxWa A₀ hA₀ using fun i : ρ ↦ LP.generates g₁ (s₁ i) x hxU₁
  obtain ⟨U₂, g₂₁, hxU₂, hle₂⟩ := exists_nbhd_le' x U₁ hxU₁ Wa hxWa
  have hs₂ : ∀ i, germ M x hxU₂ (res M g₂₁ (s₁ i)) = bas i := fun i ↦
    (germ_res x g₂₁ hxU₂ (s₁ i)).trans (hs₁ i)
  have hA₂ : ∀ i, res M g₂₁ (s₁ i) = ∑ k : LP.Gen,
      resR R (homOfLE (hle₂ i)) (A₀ i k) • res M (g₂₁ ≫ g₁) (LP.gens k) := fun i ↦
    (res_res M (ga i) (homOfLE (hle₂ i)) (s₁ i)).symm.trans
      (res_eq_sum_smul_res M _ _ (hA₀ i))
  choose Wb gb hxWb B₀ hB₀ using fun k : LP.Gen ↦
    exists_res_eq_sum_of_basis M x hxU₂ (fun i ↦ res M g₂₁ (s₁ i)) bas hs₂
      (res M (g₂₁ ≫ g₁) (LP.gens k))
  obtain ⟨U₃, g₃₂, hxU₃, hle₃⟩ := exists_nbhd_le' x U₂ hxU₂ Wb hxWb
  refine ⟨U₃, g₃₂ ≫ (g₂₁ ≫ g₁), hxU₃, fun i ↦ res M (g₃₂ ≫ g₂₁) (s₁ i),
    fun i k ↦ resR R (g₃₂ ≫ homOfLE (hle₂ i)) (A₀ i k),
    fun k i ↦ resR R (homOfLE (hle₃ k)) (B₀ k i), fun i ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
  · exact (germ_res x (g₃₂ ≫ g₂₁) hxU₃ (s₁ i)).trans (hs₁ i)
  · exact (res_res M g₂₁ g₃₂ (s₁ i)).symm.trans ((res_eq_sum_smul_res M _ _ (hA₂ i)).trans
      (Finset.sum_congr rfl fun k _ ↦ by rw [resR_resR]))
  · have h1 := res_eq_sum_smul_res M (gb k) (homOfLE (hle₃ k)) (hB₀ k)
    rw [res_res, res_res] at h1
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact congrArg (_ • ·) (res_res ..)

/-- The matrices of `exists_sections_matrices` satisfy the relations of a chart on germs. -/
private lemma germ_matrices_mul (M : SheafOfModules.{u} R) (x : X)
    {ρ : Type u} [Fintype ρ] [DecidableEq ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) (LP : LocalPresentation M x)
    {U : Opens X} (fU : U ⟶ LP.nhd) (hx : x ∈ U) (s : ρ → ToType (M.val.obj (op U)))
    (A : ρ → LP.Gen → ToType (R.obj.obj (op U))) (B : LP.Gen → ρ → ToType (R.obj.obj (op U)))
    (hgs : ∀ i, germ M x hx (s i) = bas i)
    (hA : ∀ i, s i = ∑ k : LP.Gen, A i k • res M fU (LP.gens k))
    (hB : ∀ k, res M fU (LP.gens k) = ∑ i : ρ, B k i • s i) :
    (∀ i i', TopCat.Presheaf.germ R.obj U x hx (∑ k : LP.Gen, A i k * B k i') =
      if i = i' then 1 else 0) ∧
    ∀ l i, TopCat.Presheaf.germ R.obj U x hx
      (∑ k : LP.Gen, resR R fU (LP.rel l k) * B k i) = 0 := by
  have hgu : ∀ k, germ M x hx (res M fU (LP.gens k))
      = ∑ i : ρ, TopCat.Presheaf.germ R.obj U x hx (B k i) • bas i := fun k ↦ by
    rw [hB k, germ_sum_smul]
    simp only [hgs]
  have hcomb : ∀ a : LP.Gen → ToType (R.obj.obj (op U)),
      germ M x hx (∑ k : LP.Gen, a k • res M fU (LP.gens k))
        = ∑ i' : ρ, (∑ k : LP.Gen, TopCat.Presheaf.germ R.obj U x hx (a k)
            * TopCat.Presheaf.germ R.obj U x hx (B k i')) • bas i' := fun a ↦ by
    rw [germ_sum_smul, ← sum_smul_sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hgu k]
  have hrepr : ∀ c c' : ρ → ToType (TopCat.Presheaf.stalk R.obj x),
      ∑ i, c i • bas i = ∑ i, c' i • bas i → c = c' := fun c c' h ↦
    bas.equivFun.symm.injective (by simpa only [Module.Basis.equivFun_symm_apply] using h)
  refine ⟨fun i i' ↦ ?_, fun l i ↦ ?_⟩ <;> rw [germR_sum_mul]
  · exact congrFun (hrepr _ (fun i'' ↦ if i = i'' then 1 else 0)
      (((hgs i).symm.trans ((congrArg (germ M x hx) (hA i)).trans (hcomb (A i)))).symm.trans
        (by simp))) i'
  · have hz : ∑ k : LP.Gen, resR R fU (LP.rel l k) • res M fU (LP.gens k) = 0 := by
      rw [← res_sum_smul, LP.rel_apply, res_zero]
    exact congrFun (hrepr _ 0 ((hcomb fun k ↦ resR R fU (LP.rel l k)).symm.trans
      (by rw [hz, germ_zero]; simp))) i

/-- Finitely many sections of the sheaf of rings with germ zero at `x` are zero near `x`. -/
private lemma exists_forall_resR_eq_zero (x : X) {U : Opens X} (hx : x ∈ U) {ι : Type*} [Finite ι]
    (r : ι → ToType (R.obj.obj (op U)))
    (hr : ∀ i, TopCat.Presheaf.germ R.obj U x hx (r i) = 0) :
    ∃ (V : Opens X) (f : V ⟶ U), x ∈ V ∧ ∀ i, resR R f (r i) = 0 := by
  choose W g hxW h using fun i ↦ exists_resR_eq_zero x hx (r i) (hr i)
  obtain ⟨V, f, hxV, hV⟩ := exists_nbhd_le' x U hx W hxW
  exact ⟨V, f, hxV, fun i ↦ resR_comp_eq_zero (h i) (homOfLE (hV i))⟩

/-- If the stalk at `x` is free, then near `x` there are sections `s i` and matrices that express
the generators in the `s i` and conversely. -/
lemma exists_chart (M : SheafOfModules.{u} R) [M.IsFinitePresentation] (x : X)
    {ρ : Type u} [Fintype ρ] [DecidableEq ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) :
    ∃ (LP : LocalPresentation M x) (U : Opens X) (fU : U ⟶ LP.nhd) (_ : x ∈ U)
      (s : ρ → ToType (M.val.obj (op U)))
      (A : ρ → LP.Gen → ToType (R.obj.obj (op U)))
      (B : LP.Gen → ρ → ToType (R.obj.obj (op U))),
      (∀ i, s i = ∑ k : LP.Gen, A i k • res M fU (LP.gens k)) ∧
      (∀ k, res M fU (LP.gens k) = ∑ i : ρ, B k i • s i) ∧
      (∀ i i', ∑ k : LP.Gen, A i k * B k i' = if i = i' then 1 else 0) ∧
      (∀ l i, ∑ k : LP.Gen, resR R fU (LP.rel l k) * B k i = 0) := by
  classical
  obtain ⟨LP⟩ := nonempty_localPresentation M x
  obtain ⟨U, fU, hx, s, A, B, hs, hA, hB⟩ := exists_sections_matrices M x bas LP
  obtain ⟨h₁, h₂⟩ := germ_matrices_mul M x bas LP fU hx s A B hs hA hB
  obtain ⟨V, g, hxV, hV⟩ := exists_forall_resR_eq_zero x hx
    (Sum.elim (fun p : ρ × ρ ↦ ∑ k : LP.Gen, A p.1 k * B k p.2 - if p.1 = p.2 then 1 else 0)
      fun p : LP.Rel × ρ ↦ ∑ k : LP.Gen, resR R fU (LP.rel p.1 k) * B k p.2) (by
      rintro (⟨i, i'⟩ | ⟨l, i⟩)
      · refine (map_sub (TopCat.Presheaf.germ R.obj U x hx).hom _ _).trans ?_
        rw [h₁ i i']
        by_cases hp : i = i' <;> simp [hp]
      · exact h₂ l i)
  refine ⟨LP, V, g ≫ fU, hxV, fun i ↦ res M g (s i),
    fun i k ↦ resR R g (A i k), fun k i ↦ resR R g (B k i),
    fun i ↦ res_eq_sum_smul_res M fU g (hA i), fun k ↦ ?_, fun i i' ↦ ?_, fun l i ↦ ?_⟩
  · have h := congrArg (res M g) (hB k)
    rwa [res_res, res_sum_smul] at h
  · have h := hV (Sum.inl (i, i'))
    dsimp only [Sum.elim_inl] at h
    rw [resR_sub, resR_sum_mul, sub_eq_zero] at h
    refine h.trans ?_
    by_cases hp : i = i' <;> simp [hp, resR_one, resR_zero]
  · have h := hV (Sum.inr (l, i))
    dsimp only [Sum.elim_inr] at h
    rw [resR_sum_mul] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [resR_resR]).trans h

end Chart

/-! ### Tag 0B8J -/

section Conclusion

/-- A row `a` with `a A = b r` is zero if `A B = 1` and `r B = 0`. -/
private lemma eq_zero_of_matrix_mul {S ρ κ l : Type*} [Ring S] [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Fintype l] (a : ρ → S) (A : ρ → κ → S) (B : κ → ρ → S) (r : l → κ → S)
    (b : l → S) (hAB : ∀ i i', ∑ k, A i k * B k i' = if i = i' then 1 else 0)
    (hrB : ∀ j i, ∑ k, r j k * B k i = 0) (h : ∀ k, ∑ i, a i * A i k = ∑ j, b j * r j k)
    (i : ρ) : a i = 0 := by
  have hA : Matrix.of A * Matrix.of B = 1 := Matrix.ext fun i i' ↦ (hAB i i').trans
    (Matrix.one_apply ..).symm
  have hr : Matrix.of r * Matrix.of B = 0 := Matrix.ext hrB
  have h' : Matrix.vecMul a (Matrix.of A) = Matrix.vecMul b (Matrix.of r) := funext h
  have := congrArg (Matrix.vecMul · (Matrix.of B)) h'
  simp only [Matrix.vecMul_vecMul, hA, hr, Matrix.vecMul_one, Matrix.vecMul_zero] at this
  exact congrFun this i

/-- The sections `s i` of `exists_chart` have no relation. -/
private lemma eq_zero_of_sum_smul_eq_zero_of_chart (M : SheafOfModules.{u} R) (x : X)
    {ρ : Type u} [Fintype ρ] [DecidableEq ρ]
    (LP : LocalPresentation M x) (U : Opens X) (fU : U ⟶ LP.nhd)
    (s : ρ → ToType (M.val.obj (op U)))
    (A : ρ → LP.Gen → ToType (R.obj.obj (op U)))
    (B : LP.Gen → ρ → ToType (R.obj.obj (op U)))
    (hA : ∀ i, s i = ∑ k : LP.Gen, A i k • res M fU (LP.gens k))
    (hid1 : ∀ i i', ∑ k : LP.Gen, A i k * B k i' = if i = i' then 1 else 0)
    (hid2 : ∀ l i, ∑ k : LP.Gen, resR R fU (LP.rel l k) * B k i = 0)
    ⦃V : Opens X⦄ (f : V ⟶ U) (a : ρ → ToType (R.obj.obj (op V)))
    (ha : ∑ i : ρ, a i • res M f (s i) = 0) : a = 0 := by
  funext i
  refine eq_zero_of_locally_zero (a i) fun y hy ↦ ?_
  have hzrel : (∑ k : LP.Gen,
      (∑ i' : ρ, a i' * resR R f (A i' k)) • res M (f ≫ fU) (LP.gens k)) = 0 := by
    rw [← sum_smul_sum_smul]
    exact (Finset.sum_congr rfl fun i' _ ↦ by
      rw [← res_eq_sum_smul_res M fU f (hA i')]).trans ha
  obtain ⟨W, h, hyW, b, hb⟩ :=
    LP.relations (f ≫ fU) (fun k ↦ ∑ i' : ρ, a i' * resR R f (A i' k)) hzrel y hy
  refine ⟨W, h, hyW, eq_zero_of_matrix_mul (fun i ↦ resR R h (a i))
    (fun i k ↦ resR R (h ≫ f) (A i k)) (fun k i ↦ resR R (h ≫ f) (B k i))
    (fun l k ↦ resR R (h ≫ (f ≫ fU)) (LP.rel l k)) b (fun i₁ i₂ ↦ ?_) (fun l i' ↦ ?_)
    (fun k ↦ ?_) i⟩
  · rw [← resR_sum_mul, hid1 i₁ i₂]
    by_cases hp : i₁ = i₂ <;> simp [hp, resR_one, resR_zero]
  · have h0 := congrArg (resR R (h ≫ f)) (hid2 l i')
    rw [resR_sum_mul, resR_zero] at h0
    simp only [resR_resR] at h0
    exact h0
  · rw [← hb k, resR_sum_mul]
    exact Finset.sum_congr rfl fun i' _ ↦ by rw [resR_resR]

/-- The sections `s i` of `exists_chart` generate `M` locally and have no relation. -/
lemma inj_and_locally_surj_of_chart (M : SheafOfModules.{u} R) (x : X)
    {ρ : Type u} [Fintype ρ] [DecidableEq ρ]
    (LP : LocalPresentation M x) (U : Opens X) (fU : U ⟶ LP.nhd)
    (s : ρ → ToType (M.val.obj (op U)))
    (A : ρ → LP.Gen → ToType (R.obj.obj (op U)))
    (B : LP.Gen → ρ → ToType (R.obj.obj (op U)))
    (hA : ∀ i, s i = ∑ k : LP.Gen, A i k • res M fU (LP.gens k))
    (hB : ∀ k, res M fU (LP.gens k) = ∑ i : ρ, B k i • s i)
    (hid1 : ∀ i i', ∑ k : LP.Gen, A i k * B k i' = if i = i' then 1 else 0)
    (hid2 : ∀ l i, ∑ k : LP.Gen, resR R fU (LP.rel l k) * B k i = 0) :
    (∀ ⦃V : Opens X⦄ (f : V ⟶ U), Function.Injective
        (fun c : ρ → ToType (R.obj.obj (op V)) ↦ ∑ i : ρ, c i • res M f (s i)))
    ∧ (∀ ⦃V : Opens X⦄ (f : V ⟶ U) (t : ToType (M.val.obj (op V))) (y : X), y ∈ V →
        ∃ (W : Opens X) (h : W ⟶ V), y ∈ W ∧ ∃ c : ρ → ToType (R.obj.obj (op W)),
          res M h t = ∑ i : ρ, c i • res M (h ≫ f) (s i)) := by
  classical
  refine ⟨fun V f a a' haa ↦ ?_, fun V f t y hy ↦ ?_⟩
  · have h0 : a - a' = 0 := by
      refine eq_zero_of_sum_smul_eq_zero_of_chart M x LP U fU s A B hA hid1 hid2 f (a - a') ?_
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [show (∑ i : ρ, a i • res M f (s i)) = ∑ i : ρ, a' i • res M f (s i) from haa, sub_self]
    exact sub_eq_zero.mp h0
  · obtain ⟨W, h, hyW, c, hc⟩ := LP.generates (f ≫ fU) t y hy
    refine ⟨W, h, hyW, fun i ↦ ∑ k : LP.Gen, c k * resR R (h ≫ f) (B k i), ?_⟩
    refine hc.trans (Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      (sum_smul_sum_smul c (fun k i ↦ resR R (h ≫ f) (B k i))
        (fun i ↦ res M (h ≫ f) (s i))))
    refine congrArg (fun y ↦ c k • y) ?_
    have h2 := congrArg (res M (h ≫ f)) (hB k)
    rw [res_res, res_sum_smul] at h2
    exact h2

/-- Let `M` be of finite presentation.  If the stalk at `x` has a finite basis, then `M` is free
near `x`. -/
theorem nonempty_over_iso_free_of_stalk_basis (M : SheafOfModules.{u} R)
    [M.IsFinitePresentation] (x : X) {ρ : Type u} [Finite ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) :
    ∃ U : Opens X, x ∈ U ∧ Nonempty (M.over U ≅ free (R := R.over U) ρ) := by
  classical
  cases nonempty_fintype ρ
  obtain ⟨LP, U, fU, hxU, s, A, B, hA, hB, hid1, hid2⟩ := exists_chart M x bas
  obtain ⟨hinj, hsurj⟩ :=
    inj_and_locally_surj_of_chart M x LP U fU s A B hA hB hid1 hid2
  exact ⟨U, hxU, nonempty_over_iso_free_of_inj_of_surj M s hinj hsurj⟩

end Conclusion

end Opens

/-! ### The statement of Tag 0B8J -/

/-- Let `M` be of finite presentation.  If the stalk at `x` is free of rank `r`, then `M` is free of
rank `r` near `x`. -/
@[stacks 0B8J, ega "0 5.2.7" "free case G = O^r"]
theorem exists_iso_free_over_of_stalk_iso_free {X : TopCat.{u}}
    {R : TopCat.Sheaf RingCat.{u} X} (M : SheafOfModules.{u} R)
    (hM : M.IsFinitePresentation) (x : X) (r : ℕ)
    (hx : Nonempty
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x) ≃ₗ[ToType (R.presheaf.stalk x)]
        (ULift.{u} (Fin r) →₀ ToType (R.presheaf.stalk x)))) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧
      Nonempty (M.over U ≅ SheafOfModules.free (ULift.{u} (Fin r))) := by
  have := hM
  obtain ⟨e⟩ := hx
  exact nonempty_over_iso_free_of_stalk_basis M x (Module.Basis.ofRepr e)

end DCAG.SheafOfModules
