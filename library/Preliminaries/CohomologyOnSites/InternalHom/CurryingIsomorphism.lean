/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CurryingIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.TensorComplex.LocalSections
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
import Preliminaries.Tags.StacksAttribute

/-!
# The currying isomorphism `SheafHom(K, SheafHom(L, M)) ≅ SheafHom(Tot(K ⊗ L), M)`

Let `X` be a ringed site and let `K`, `L`, `M` be complexes of `O`-modules. The isomorphism takes a
section `α` to the section with `k ⊗ l ↦ α(k)(l)`, without a sign.

## Main definitions

* `AlgebraicGeometry.RingedSite.curryFun`, `AlgebraicGeometry.RingedSite.uncurryFun`: currying of
  sections and its inverse.
* `AlgebraicGeometry.RingedSite.sheafHomTensorCurryIso`: the isomorphism of complexes.

## Main results

* `AlgebraicGeometry.RingedSite.curryCochain_delta`: currying commutes with the differentials.
* `AlgebraicGeometry.RingedSite.applyHomSectionOver_curryFun`: the values of a curried section on
  the sections `k ⊗ l`.
* `AlgebraicGeometry.RingedSite.homSection_tensor_ext`: a section of `SheafHom(Tot(K ⊗ L), M)` is
  determined by its values on the sections `k ⊗ l`.

## References

* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  ringSheafOverSectionsCommRing

/-- The signs of the two Leibniz rules agree. -/
private lemma negOnePow_leibniz_algebra {A : Type*} [AddCommGroup A] (t n : ℤ) (D c₂ c₃ : A) :
    D + ((n + 1).negOnePow : ℤ) • (c₂ + (t.negOnePow : ℤ) • c₃) =
      D + (t + n + 1).negOnePow • c₃ + (n + 1).negOnePow • c₂ := by
  have h : ((t + n + 1).negOnePow : ℤ) = ((n + 1).negOnePow : ℤ) * (t.negOnePow : ℤ) := by
    rw [show t + n + 1 = n + 1 + t by ring, Int.negOnePow_add, Units.val_mul]
  simp only [Units.smul_def, smul_add, smul_smul, h]
  abel

variable (X : RingedSite.{u, u, u})

/-- The value `f(x)` of a section `f` of `SheafHom` is compatible with signs in `f`. -/
lemma applyHomSection_units_zsmul_left
    {K' L' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (H : SheafHomComplex X K' L')
    (U : X.C) (n p q : ℤ) (hpq : p + n = q) (c : ℤˣ) (f : (H.obj.X n).val.obj (op U))
    (x : (K'.X p).val.obj (op U)) :
    applyHomSection X H U n p q hpq (c • f) x =
      c • applyHomSection X H U n p q hpq f x :=
  applyHomSectionOver_units_zsmul_left X H U U (𝟙 U) n p q hpq c f x

variable (U : X.C)

/-- The differential of a cochain of complexes over `U`, on sections. -/
private lemma delta_val_app_apply
    {A B : CochainComplex
      (SheafOfModules.{u} ((ringSheaf X.O).over U)) ℤ}
    (n m : ℤ) (hnm : n + 1 = m) (z : Cochain A B n) (p q a : ℤ) (hpq : p + m = q)
    (ha : a = q - 1) (V : (Over U)ᵒᵖ) (x : (A.X p).val.obj V) :
    ((δ n m z).v p q hpq).val.app V x =
      (B.d a q).val.app V ((z.v p a (by lia)).val.app V x) +
        m.negOnePow • ((z.v (p + 1) q (by lia)).val.app V
          ((A.d p (p + 1)).val.app V x)) := by
  rw [δ_v n m hnm z p q hpq a (p + 1) ha rfl]
  simp only [add_val_app_apply, units_zsmul_val_app_apply, comp_val_app_apply]

/-- The differential of `A|_U` is the one of `A` on sections. -/
private lemma restrictComplex_d_val_app
    (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (p q : ℤ) {W : X.C} (g : W ⟶ U)
    (x : (A.X p).val.obj (op W)) :
    ((restrictComplex X A U).d p q).val.app (op (Over.mk g)) x =
      (A.d p q).val.app (op W) x := rfl

variable
  {K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
  {n : ℤ}
variable (α : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U))

/-! ## The sections `α(k)(l)` -/

/-- The section `α(k)(l)`, with a name for the degree of `α(k)`. -/
lemma curryRule_degree (t r d q : ℤ) (htq : t + n = q) (hd : r + q = d) {W : X.C}
    (g : W ⟶ U) (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    applyHomSection X (sheafHomComplex X L M) W q r d hd
        (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g n t q
          htq α k) l =
      curryRule X U K L M n α t r d (by lia) g k l := by
  subst htq
  rfl

/-- The section `α(k)(l)` is additive in `α`. -/
lemma curryRule_add_section (t r d : ℤ) (hd : r + (t + n) = d) {W : X.C} (g : W ⟶ U)
    (α' : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U))
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    curryRule X U K L M n (α + α') t r d hd g k l =
      curryRule X U K L M n α t r d hd g k l + curryRule X U K L M n α' t r d hd g k l := by
  rw [curryRule, applyHomSectionOver_add_left, applyHomSection_add_left]

/-- The section `α(k)(l)` is semilinear in `α`. -/
lemma curryRule_smul_section (t r d : ℤ) (hd : r + (t + n) = d) {W : X.C} (g : W ⟶ U)
    (s : (ringSheaf X.O).obj.obj (op U)) (k : (K.X t).val.obj (op W))
    (l : (L.X r).val.obj (op W)) :
    curryRule X U K L M n (s • α) t r d hd g k l =
      (ringSheaf X.O).obj.map g.op s •
        curryRule X U K L M n α t r d hd g k l := by
  rw [← curryRule_degree X U (s • α) t r d (t + n) rfl hd g k l,
    ← curryRule_degree X U α t r d (t + n) rfl hd g k l,
    applyHomSectionOver_smul_left, applyHomSection_smul_left]

/-- The section `α(k)(l)` is compatible with the restriction of `α`. -/
lemma curryRule_restrict_section {V : X.C} (i : V ⟶ U) (t r d : ℤ) (hd : r + (t + n) = d)
    {W : X.C} (g : W ⟶ V) (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    curryRule X V K L M n (restrictSection X i α) t r d hd g k l =
      curryRule X U K L M n α t r d hd (g ≫ i) k l := by
  rw [← curryRule_degree X V (restrictSection X i α) t r d (t + n) rfl hd g k l,
    ← curryRule_degree X U α t r d (t + n) rfl hd (g ≫ i) k l,
    ← applyHomSectionOver_restrict_comp]

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ## Currying commutes with the differentials -/

/-- The differential of the curried cochain of `α` is the curried cochain of `dα`. -/
lemma curryCochain_delta :
    δ n (n + 1) (curryCochain α) =
      curryCochain (((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.d n (n + 1)).val.app
        (op U) α) := by
  refine Cochain.ext _ _ fun c p hcp ↦ ?_
  refine tensorComplexOverSection_hom_ext fun t r htr W g k l ↦ ?_
  rw [delta_val_app_apply X U n (n + 1) rfl (curryCochain α) c p (p - 1) hcp rfl,
    curryCochain_v_section α c (p - 1) (by lia) t r htr g k l,
    tensorComplexOverSection_d X U t r c (c + 1) htr rfl g k l]
  simp only [Units.smul_def, map_add, map_zsmul]
  rw [curryCochain_v_section α (c + 1) p (by lia) (t + 1) r (by lia) g _ l,
    curryCochain_v_section α (c + 1) p (by lia) t (r + 1) (by lia) g k _,
    curryCochain_v_section _ c p hcp t r htr g k l]
  rw [← curryRule_degree X U
      (((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.d n (n + 1)).val.app (op U) α)
      t r p (t + n + 1) (by lia) (by lia) g k l,
    applyHomSectionOver_differential X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g
      n t (t + n) (t + n + 1) rfl rfl α k,
    applyHomSection_add_left, applyHomSection_units_zsmul_left,
    applyHomSection_differential X (sheafHomComplex X L M) W (t + n) r (p - 1) p
      (by lia) (by lia)
      (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g n t (t + n)
        rfl α k) l,
    curryRule_degree X U α t r (p - 1) (t + n) rfl (by lia) g k l,
    curryRule_degree X U α t (r + 1) p (t + n) rfl (by lia) g k _,
    curryRule_degree X U α (t + 1) r p (t + n + 1) (by lia) (by lia) g _ l,
    ← restrictComplex_d_val_app X U M (p - 1) p g (curryRule X U K L M n α t r (p - 1)
      (by lia) g k l)]
  exact negOnePow_leibniz_algebra t n _ _ _

/-! ## Uncurrying -/

variable (β : Cochain (restrictComplex X (((tensorComplex X.O).obj
  K).obj L) U)
  (restrictComplex X M U) n)

/-- The value `β(y)` of a cochain `β : Tot(K ⊗ L)|_U ⟶ M|_U` on a section `y` over `V ⟶ W ⟶ U`. -/
abbrev cochainOutValue (c d : ℤ) (hcd : c + n = d) {W V : X.C} (g : W ⟶ U) (i : V ⟶ W)
    (y : ((((tensorComplex X.O).obj K).obj L).X c).val.obj (op V)) :
    (M.X d).val.obj (op V) :=
  (β.v c d hcd).val.app (op (Over.mk (i ≫ g))) y

/-- The value `β(y)` is additive in `y`. -/
lemma cochainOutValue_add (c d : ℤ) (hcd : c + n = d) {W V : X.C} (g : W ⟶ U) (i : V ⟶ W)
    (y y' : ((((tensorComplex X.O).obj K).obj L).X c).val.obj (op V)) :
    cochainOutValue X U β c d hcd g i (y + y') =
      cochainOutValue X U β c d hcd g i y + cochainOutValue X U β c d hcd g i y' :=
  map_add _ y y'

/-- The value `β(y)` is linear in `y`. -/
lemma cochainOutValue_smul (c d : ℤ) (hcd : c + n = d) {W V : X.C} (g : W ⟶ U) (i : V ⟶ W)
    (s : (ringSheaf X.O).obj.obj (op V))
    (y : ((((tensorComplex X.O).obj K).obj L).X c).val.obj (op V)) :
    cochainOutValue X U β c d hcd g i (s • y) = s • cochainOutValue X U β c d hcd g i y :=
  map_smul _ s y

/-- The value `β(y)` is compatible with the restriction of `y`. -/
lemma cochainOutValue_restrict (c d : ℤ) (hcd : c + n = d) {W V V' : X.C} (g : W ⟶ U)
    (i : V ⟶ W) (j : V' ⟶ V)
    (y : ((((tensorComplex X.O).obj K).obj L).X c).val.obj (op V)) :
    cochainOutValue X U β c d hcd g (j ≫ i) (restrictSection X j y) =
      restrictSection X j (cochainOutValue X U β c d hcd g i y) :=
  PresheafOfModules.naturality_apply (β.v c d hcd).val
    (Over.homMk j (by simp) : Over.mk ((j ≫ i) ≫ g) ⟶ Over.mk (i ≫ g)).op y

/-- The value `β(k|_V ⊗ l)` for a section `k` of `Kᵗ` over `W` and a section `l` of `Lʳ` over
`V ⟶ W`. -/
def uncurryValue (t : ℤ) {W : X.C} (g : W ⟶ U) (k : (K.X t).val.obj (op W))
    (r d : ℤ) (hd : t + r + n = d) {V : X.C} (i : V ⟶ W) (l : (L.X r).val.obj (op V)) :
    (M.X d).val.obj (op V) :=
  cochainOutValue X U β (t + r) d hd g i
    (tensorComplexSection X (K := K) (L := L) (W := V) t r (t + r) rfl
      (restrictSection X i k) l)

/-- The value `β(k|_V ⊗ l)` is additive in `l`. -/
lemma uncurryValue_add_right (t : ℤ) {W : X.C} (g : W ⟶ U) (k : (K.X t).val.obj (op W))
    (r d : ℤ) (hd : t + r + n = d) {V : X.C} (i : V ⟶ W) (l l' : (L.X r).val.obj (op V)) :
    uncurryValue X U β t g k r d hd i (l + l') =
      uncurryValue X U β t g k r d hd i l + uncurryValue X U β t g k r d hd i l' := by
  rw [uncurryValue, uncurryValue, uncurryValue, tensorComplexSection_add_right,
    cochainOutValue_add]

/-- The value `β(k|_V ⊗ l)` is linear in `l`. -/
lemma uncurryValue_smul_right (t : ℤ) {W : X.C} (g : W ⟶ U) (k : (K.X t).val.obj (op W))
    (r d : ℤ) (hd : t + r + n = d) {V : X.C} (i : V ⟶ W)
    (s : (ringSheaf X.O).obj.obj (op V)) (l : (L.X r).val.obj (op V)) :
    uncurryValue X U β t g k r d hd i (s • l) = s • uncurryValue X U β t g k r d hd i l := by
  rw [uncurryValue, uncurryValue, tensorComplexSection_smul_right, cochainOutValue_smul]

/-- The value `β(k|_V ⊗ l)` is additive in `k`. -/
lemma uncurryValue_add_left (t : ℤ) {W : X.C} (g : W ⟶ U) (k k' : (K.X t).val.obj (op W))
    (r d : ℤ) (hd : t + r + n = d) {V : X.C} (i : V ⟶ W) (l : (L.X r).val.obj (op V)) :
    uncurryValue X U β t g (k + k') r d hd i l =
      uncurryValue X U β t g k r d hd i l + uncurryValue X U β t g k' r d hd i l := by
  rw [uncurryValue, uncurryValue, uncurryValue, restrictSection_add,
    tensorComplexSection_add_left, cochainOutValue_add]

/-- The value `β(k|_V ⊗ l)` is semilinear in `k`. -/
lemma uncurryValue_smul_left (t : ℤ) {W : X.C} (g : W ⟶ U)
    (s : (ringSheaf X.O).obj.obj (op W)) (k : (K.X t).val.obj (op W))
    (r d : ℤ) (hd : t + r + n = d) {V : X.C} (i : V ⟶ W) (l : (L.X r).val.obj (op V)) :
    uncurryValue X U β t g (s • k) r d hd i l =
      (ringSheaf X.O).obj.map i.op s •
        uncurryValue X U β t g k r d hd i l := by
  rw [uncurryValue, uncurryValue, restrictSection_smul, tensorComplexSection_smul_left,
    cochainOutValue_smul]

/-- The value `β(k|_V ⊗ l)` is compatible with the restriction of `l`. -/
lemma uncurryValue_restrict (t : ℤ) {W : X.C} (g : W ⟶ U) (k : (K.X t).val.obj (op W))
    (r d : ℤ) (hd : t + r + n = d) {V V' : X.C} (i : V ⟶ W) (j : V' ⟶ V)
    (l : (L.X r).val.obj (op V)) :
    uncurryValue X U β t g k r d hd (j ≫ i) (restrictSection X j l) =
      restrictSection X j (uncurryValue X U β t g k r d hd i l) := by
  rw [uncurryValue, uncurryValue, restrictSection_comp, restrictSection,
    tensorComplexSection_restrict, ← restrictSection, cochainOutValue_restrict]

/-- The value `β(k|_V ⊗ l)` is compatible with the restriction of `k`. -/
lemma uncurryValue_restrict_left (t : ℤ) {W W' : X.C} (g : W ⟶ U) (h : W' ⟶ W)
    (k : (K.X t).val.obj (op W)) (r d : ℤ) (hd : t + r + n = d) {V : X.C} (i : V ⟶ W')
    (l : (L.X r).val.obj (op V)) :
    uncurryValue X U β t (h ≫ g) (restrictSection X h k) r d hd i l =
      uncurryValue X U β t g k r d hd (i ≫ h) l := by
  rw [uncurryValue, uncurryValue, ← restrictSection_comp, cochainOutValue, cochainOutValue,
    Category.assoc]

/-- The morphism `Lʳ|_W ⟶ Mᵈ|_W` of presheaves with `l ↦ β(k ⊗ l)`. -/
def uncurryInnerPresheafMap (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (r d : ℤ) (hrd : r + q = d) :
    ((SheafOfModules.overFunctor (ringSheaf X.O) W).obj
        (L.X r)).val.presheaf ⟶
      ((SheafOfModules.overFunctor (ringSheaf X.O) W).obj
        (M.X d)).val.presheaf where
  app Z := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun l ↦ uncurryValue X U β t g k r d (by lia) Z.unop.hom l)
      (fun l l' ↦ uncurryValue_add_right X U β t g k r d (by lia) Z.unop.hom l l'))
  naturality := by
    intro Z Z' f
    ext l
    have hw : Z'.unop.hom = f.unop.left ≫ Z.unop.hom := (Over.w f.unop).symm
    change uncurryValue X U β t g k r d (by lia) Z'.unop.hom
        (restrictSection X f.unop.left l) =
      restrictSection X f.unop.left (uncurryValue X U β t g k r d (by lia) Z.unop.hom l)
    rw [hw]
    exact uncurryValue_restrict X U β t g k r d (by lia) Z.unop.hom f.unop.left l

/-- The morphism `Lʳ|_W ⟶ Mᵈ|_W` of modules with `l ↦ β(k ⊗ l)`. -/
def uncurryInnerHom (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (r d : ℤ) (hrd : r + q = d) :
    (restrictComplex X L W).X r ⟶ (restrictComplex X M W).X d :=
  ⟨PresheafOfModules.homMk (uncurryInnerPresheafMap X U β t q htq g k r d hrd)
    (fun Z s l ↦ uncurryValue_smul_right X U β t g k r d (by lia) Z.unop.hom s l)⟩

/-- The morphism `Lʳ|_W ⟶ Mᵈ|_W` takes `l` to `β(k ⊗ l)`. -/
lemma uncurryInnerHom_app (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (r d : ℤ) (hrd : r + q = d) {V : X.C} (i : V ⟶ W)
    (l : (L.X r).val.obj (op V)) :
    (uncurryInnerHom X U β t q htq g k r d hrd).val.app (op (Over.mk i)) l =
      uncurryValue X U β t g k r d (by lia) i l := rfl

/-- The cochain `L|_W ⟶ M|_W` of degree `q` with `l ↦ β(k ⊗ l)`. -/
def uncurryInnerCochain (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) :
    Cochain (restrictComplex X L W) (restrictComplex X M W) q :=
  Cochain.mk fun r d hrd ↦ uncurryInnerHom X U β t q htq g k r d hrd

/-- The section over `W` of `SheafHom(L, M)` of degree `q` with `l ↦ β(k ⊗ l)`. -/
def uncurrySection (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) : ((sheafHomComplex X L M).obj.X q).val.obj (op W) :=
  ((sheafHomComplex X L M).sectionsEquiv W q).symm (uncurryInnerCochain X U β t q htq g k)

/-- The section `l ↦ β(k ⊗ l)` of `SheafHom(L, M)` takes `l` to `β(k ⊗ l)`. -/
lemma applyHomSectionOver_uncurrySection (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (r d : ℤ) (hrd : r + q = d) {V : X.C} (i : V ⟶ W)
    (l : (L.X r).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X L M) W V i q r d hrd
        (uncurrySection X U β t q htq g k) l =
      uncurryValue X U β t g k r d (by lia) i l := by
  rw [applyHomSectionOver, uncurrySection,
    ((sheafHomComplex X L M).sectionsEquiv W q).apply_symm_apply, uncurryInnerCochain,
    Cochain.mk_v]
  exact uncurryInnerHom_app X U β t q htq g k r d hrd i l

/-- The section `l ↦ β(k ⊗ l)` of `SheafHom(L, M)` is additive in `k`. -/
lemma uncurrySection_add (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k k' : (K.X t).val.obj (op W)) :
    uncurrySection X U β t q htq g (k + k') =
      uncurrySection X U β t q htq g k + uncurrySection X U β t q htq g k' := by
  refine homSection_ext X (sheafHomComplex X L M) W q fun r d hrd V i l ↦ ?_
  rw [applyHomSectionOver_uncurrySection, applyHomSectionOver_add_left,
    applyHomSectionOver_uncurrySection, applyHomSectionOver_uncurrySection,
    uncurryValue_add_left]

/-- The section `l ↦ β(k ⊗ l)` of `SheafHom(L, M)` is linear in `k`. -/
lemma uncurrySection_smul (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (s : (ringSheaf X.O).obj.obj (op W)) (k : (K.X t).val.obj (op W)) :
    uncurrySection X U β t q htq g (s • k) = s • uncurrySection X U β t q htq g k := by
  refine homSection_ext X (sheafHomComplex X L M) W q fun r d hrd V i l ↦ ?_
  rw [applyHomSectionOver_uncurrySection, applyHomSectionOver_smul_left,
    applyHomSectionOver_uncurrySection, uncurryValue_smul_left]

/-- The section `l ↦ β(k ⊗ l)` of `SheafHom(L, M)` is compatible with the restriction of `k`. -/
lemma uncurrySection_restrict (t q : ℤ) (htq : t + n = q) {W W' : X.C} (g : W ⟶ U) (h : W' ⟶ W)
    (k : (K.X t).val.obj (op W)) :
    uncurrySection X U β t q htq (h ≫ g) (restrictSection X h k) =
      restrictSection X h (uncurrySection X U β t q htq g k) := by
  refine homSection_ext X (sheafHomComplex X L M) W' q fun r d hrd V i l ↦ ?_
  rw [applyHomSectionOver_uncurrySection, ← applyHomSectionOver_restrict_comp,
    applyHomSectionOver_uncurrySection, uncurryValue_restrict_left]

/-- The morphism `Kᵗ|_U ⟶ SheafHom(L, M)^q|_U` of presheaves with `k ↦ (l ↦ β(k ⊗ l))`. -/
def uncurryComponentPresheafMap (t q : ℤ) (htq : t + n = q) :
    ((SheafOfModules.overFunctor (ringSheaf X.O) U).obj
        (K.X t)).val.presheaf ⟶
      ((SheafOfModules.overFunctor (ringSheaf X.O) U).obj
        ((sheafHomComplex X L M).obj.X q)).val.presheaf where
  app V := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun k ↦ uncurrySection X U β t q htq V.unop.hom k)
      (fun k k' ↦ uncurrySection_add X U β t q htq V.unop.hom k k'))
  naturality := by
    intro V V' f
    ext k
    have hw : V'.unop.hom = f.unop.left ≫ V.unop.hom := (Over.w f.unop).symm
    change uncurrySection X U β t q htq V'.unop.hom (restrictSection X f.unop.left k) =
      restrictSection X f.unop.left (uncurrySection X U β t q htq V.unop.hom k)
    rw [hw]
    exact uncurrySection_restrict X U β t q htq V.unop.hom f.unop.left k

/-- The morphism `Kᵗ|_U ⟶ SheafHom(L, M)^q|_U` of modules with `k ↦ (l ↦ β(k ⊗ l))`. -/
def uncurryComponent (t q : ℤ) (htq : t + n = q) :
    (restrictComplex X K U).X t ⟶
      (restrictComplex X (sheafHomComplex X L M).obj U).X q :=
  ⟨PresheafOfModules.homMk (uncurryComponentPresheafMap X U β t q htq)
    (fun V s k ↦ uncurrySection_smul X U β t q htq V.unop.hom s k)⟩

/-- The morphism `Kᵗ|_U ⟶ SheafHom(L, M)^q|_U` takes `k` to `l ↦ β(k ⊗ l)`. -/
lemma uncurryComponent_app (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) :
    (uncurryComponent X U β t q htq).val.app (op (Over.mk g)) k =
      uncurrySection X U β t q htq g k := rfl

/-- The cochain `K|_U ⟶ SheafHom(L, M)|_U` of degree `n` with `k ↦ (l ↦ β(k ⊗ l))`. -/
def uncurryCochain :
    Cochain (restrictComplex X K U) (restrictComplex X (sheafHomComplex X L M).obj U) n :=
  Cochain.mk fun t q htq ↦ uncurryComponent X U β t q htq

/-- The uncurried cochain takes `k` to `l ↦ β(k ⊗ l)`. -/
lemma uncurryCochain_v (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) :
    ((uncurryCochain X U β).v t q htq).val.app (op (Over.mk g)) k =
      uncurrySection X U β t q htq g k := by
  rw [uncurryCochain, Cochain.mk_v]
  exact uncurryComponent_app X U β t q htq g k

/-! ## Currying and uncurrying on local sections -/

variable (φ : ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
  M).obj.X
  n).val.obj (op U))

/-- The section over `U` of `SheafHom(Tot(K ⊗ L), M)` with `k ⊗ l ↦ α(k)(l)`. -/
def curryFun :
    ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M).obj.X
      n).val.obj (op U) :=
  ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
    M).sectionsEquiv
    U n).symm (curryCochain α)

/-- The section over `U` of `SheafHom(K, SheafHom(L, M))` with `k ↦ (l ↦ φ(k ⊗ l))`. -/
def uncurryFun : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U) :=
  ((sheafHomComplex X K (sheafHomComplex X L M).obj).sectionsEquiv U n).symm
    (uncurryCochain X U
      ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
        M).sectionsEquiv
        U n φ))

/-- The curried section of `α` takes `k ⊗ l` to `α(k)(l)`. -/
lemma applyHomSectionOver_curryFun (c d : ℤ) (hcd : c + n = d) (t r : ℤ) (htr : t + r = c)
    {W : X.C} (g : W ⟶ U) (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    applyHomSectionOver X
        (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M) U W g
          n c d hcd
        (curryFun X U α) (tensorComplexSection X t r c htr k l) =
      curryRule X U K L M n α t r d (by lia) g k l := by
  rw [applyHomSectionOver, curryFun,
    ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
      M).sectionsEquiv
      U n).apply_symm_apply, ← tensorComplexOverSection_eq X U t r c htr g k l]
  exact curryCochain_v_section α c d hcd t r htr g k l

/-- The uncurried section of `φ` takes `k` to `l ↦ φ(k ⊗ l)`. -/
lemma applyHomSectionOver_uncurryFun (t q : ℤ) (htq : t + n = q) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) :
    applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g n t q htq
        (uncurryFun X U φ) k =
      uncurrySection X U
        ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
          M).sectionsEquiv
          U n φ) t q htq g k := by
  rw [applyHomSectionOver, uncurryFun,
    ((sheafHomComplex X K (sheafHomComplex X L M).obj).sectionsEquiv U n).apply_symm_apply]
  exact uncurryCochain_v X U _ t q htq g k

/-- The values of the uncurried section of `φ` on `k` and on a section `l` over a smaller object are
`φ(k ⊗ l)`. -/
lemma applyHomSectionOver_applyHomSectionOver_uncurryFun (t q : ℤ) (htq : t + n = q) (r d : ℤ)
    (hrd : r + q = d) {W V : X.C} (g : W ⟶ U) (i : V ⟶ W) (k : (K.X t).val.obj (op W))
    (l : (L.X r).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X L M) W V i q r d hrd
        (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U W g n t q htq
          (uncurryFun X U φ) k) l =
      applyHomSectionOver X
        (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M) U V
          (i ≫ g) n
        (t + r) d (by lia) φ
        (tensorComplexSection X t r (t + r) rfl (restrictSection X i k) l) := by
  rw [applyHomSectionOver_uncurryFun, applyHomSectionOver_uncurrySection, uncurryValue]

/-- The values of the uncurried section of `φ` on `k` and `l` are `φ(k ⊗ l)`. -/
lemma curryRule_uncurryFun (t r d : ℤ) (hd : r + (t + n) = d) {W : X.C} (g : W ⟶ U)
    (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)) :
    curryRule X U K L M n (uncurryFun X U φ) t r d hd g k l =
      applyHomSectionOver X
        (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M) U W g
          n
        (t + r) d (by lia) φ (tensorComplexSection X t r (t + r) rfl k l) := by
  rw [← curryRule_degree X U (uncurryFun X U φ) t r d (t + n) rfl hd g k l, applyHomSection,
    applyHomSectionOver_applyHomSectionOver_uncurryFun, Category.id_comp, restrictSection_id]

/-- A section of `SheafHom(Tot(K ⊗ L), M)` is determined by its values on the sections `k ⊗ l`. -/
lemma homSection_tensor_ext
    {f f' : ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
      M).obj.X
      n).val.obj (op U)}
    (h : ∀ (c d : ℤ) (hcd : c + n = d) (t r : ℤ) (htr : t + r = c) (W : X.C) (g : W ⟶ U)
      (k : (K.X t).val.obj (op W)) (l : (L.X r).val.obj (op W)),
      applyHomSectionOver X
          (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M) U W
            g n c d hcd
          f (tensorComplexSection X t r c htr k l) =
        applyHomSectionOver X
          (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M) U W
            g n c d hcd
          f' (tensorComplexSection X t r c htr k l)) : f = f' := by
  refine ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
    M).sectionsEquiv
    U n).injective (Cochain.ext _ _ fun c d hcd ↦ ?_)
  exact tensorComplexOverSection_hom_ext fun t r htr W g k l ↦ h c d hcd t r htr W g k l

/-- Uncurrying after currying is the identity. -/
lemma uncurryFun_curryFun : uncurryFun X U (curryFun X U α) = α := by
  refine homSection_ext X (sheafHomComplex X K (sheafHomComplex X L M).obj) U n
    fun t q htq V i k ↦ ?_
  subst htq
  refine homSection_ext X (sheafHomComplex X L M) V (t + n) fun r d hrd V' j l ↦ ?_
  rw [applyHomSectionOver_applyHomSectionOver_uncurryFun,
    applyHomSectionOver_curryFun X U α (t + r) d (by lia) t r rfl (j ≫ i)
      (restrictSection X j k) l,
    ← curryRule_degree X U α t r d (t + n) rfl (by lia) (j ≫ i) (restrictSection X j k) l,
    applyHomSectionOver_restrict_comp X (sheafHomComplex X K (sheafHomComplex X L M).obj)
      U V V' i j n t (t + n) rfl α (restrictSection X j k),
    applyHomSectionOver_map X (sheafHomComplex X K (sheafHomComplex X L M).obj) V V' j n t
      (t + n) rfl (restrictSection X i α) k,
    ← applyHomSectionOver_restrict X (sheafHomComplex X K (sheafHomComplex X L M).obj) U V i n t
      (t + n) rfl α k,
    ← applyHomSectionOver_restrict X (sheafHomComplex X L M) V V' j (t + n) r d hrd
      (applyHomSectionOver X (sheafHomComplex X K (sheafHomComplex X L M).obj) U V i n t (t + n)
        rfl α k) l]

/-- Currying after uncurrying is the identity. -/
lemma curryFun_uncurryFun : curryFun X U (uncurryFun X U φ) = φ := by
  refine homSection_tensor_ext X U fun c d hcd t r htr W g k l ↦ ?_
  rw [applyHomSectionOver_curryFun, curryRule_uncurryFun]
  subst htr
  rfl

/-! ## The isomorphism in each degree -/

/-- The cochain of the curried section of `α` is the curried cochain of `α`. -/
lemma sectionsEquiv_curryFun :
    (sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
      M).sectionsEquiv U n
        (curryFun X U α) = curryCochain α :=
  ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
    M).sectionsEquiv
    U n).apply_symm_apply _

/-- Currying of sections is injective. -/
lemma curryFun_injective
    {a a' : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U)}
    (h : curryFun X U a = curryFun X U a') : a = a' := by
  rw [← uncurryFun_curryFun X U a, ← uncurryFun_curryFun X U a', h]

/-- Currying of sections is additive. -/
lemma curryFun_add
    (a a' : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U)) :
    curryFun X U (a + a') = curryFun X U a + curryFun X U a' := by
  refine homSection_tensor_ext X U fun c d hcd t r htr W g k l ↦ ?_
  rw [applyHomSectionOver_curryFun, applyHomSectionOver_add_left, applyHomSectionOver_curryFun,
    applyHomSectionOver_curryFun, curryRule_add_section]

/-- Currying of sections is linear. -/
lemma curryFun_smul (s : (ringSheaf X.O).obj.obj (op U))
    (a : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U)) :
    curryFun X U (s • a) = s • curryFun X U a := by
  refine homSection_tensor_ext X U fun c d hcd t r htr W g k l ↦ ?_
  rw [applyHomSectionOver_curryFun, applyHomSectionOver_smul_left, applyHomSectionOver_curryFun,
    curryRule_smul_section]

/-- Currying of sections is compatible with restriction. -/
lemma curryFun_restrict {V : X.C} (i : V ⟶ U)
    (a : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op U)) :
    curryFun X V (restrictSection X i a) = restrictSection X i (curryFun X U a) := by
  refine homSection_tensor_ext X V fun c d hcd t r htr W g k l ↦ ?_
  rw [applyHomSectionOver_curryFun, curryRule_restrict_section,
    ← applyHomSectionOver_restrict_comp, applyHomSectionOver_curryFun]

/-- Uncurrying of sections is additive. -/
lemma uncurryFun_add
    (ψ ψ' : ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
      M).obj.X
      n).val.obj (op U)) :
    uncurryFun X U (ψ + ψ') = uncurryFun X U ψ + uncurryFun X U ψ' := by
  refine curryFun_injective X U ?_
  rw [curryFun_uncurryFun, curryFun_add, curryFun_uncurryFun, curryFun_uncurryFun]

/-- Uncurrying of sections is linear. -/
lemma uncurryFun_smul (s : (ringSheaf X.O).obj.obj (op U))
    (ψ : ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
      M).obj.X
      n).val.obj (op U)) :
    uncurryFun X U (s • ψ) = s • uncurryFun X U ψ := by
  refine curryFun_injective X U ?_
  rw [curryFun_uncurryFun, curryFun_smul, curryFun_uncurryFun]

/-- Uncurrying of sections is compatible with restriction. -/
lemma uncurryFun_restrict {V : X.C} (i : V ⟶ U)
    (ψ : ((sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
      M).obj.X
      n).val.obj (op U)) :
    uncurryFun X V (restrictSection X i ψ) = restrictSection X i (uncurryFun X U ψ) := by
  refine curryFun_injective X V ?_
  rw [curryFun_uncurryFun, curryFun_restrict, curryFun_uncurryFun]

variable (K L M n)

/-- Currying in degree `n`: the morphism `SheafHom(K, SheafHom(L, M))ⁿ ⟶ SheafHom(Tot(K ⊗ L), M)ⁿ`.
-/
def curryHom : (sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n ⟶
    (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M).obj.X n
      :=
  ⟨{ app := fun V ↦ ModuleCat.ofHom
      { toFun := fun a ↦ curryFun X V.unop a
        map_add' := fun a a' ↦ curryFun_add X V.unop a a'
        map_smul' := fun s a ↦ curryFun_smul X V.unop s a }
     naturality := by
       rintro ⟨V⟩ ⟨V'⟩ ⟨i : V' ⟶ V⟩
       exact ModuleCat.hom_ext (LinearMap.ext (curryFun_restrict X V i)) }⟩

/-- Uncurrying in degree `n`: the morphism
`SheafHom(Tot(K ⊗ L), M)ⁿ ⟶ SheafHom(K, SheafHom(L, M))ⁿ`. -/
def uncurryHom : (sheafHomComplex X (((tensorComplex X.O).obj K).obj L)
  M).obj.X n ⟶
    (sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n :=
  ⟨{ app := fun V ↦ ModuleCat.ofHom
      { toFun := fun ψ ↦ uncurryFun X V.unop ψ
        map_add' := fun ψ ψ' ↦ uncurryFun_add X V.unop ψ ψ'
        map_smul' := fun s ψ ↦ uncurryFun_smul X V.unop s ψ }
     naturality := by
       rintro ⟨V⟩ ⟨V'⟩ ⟨i : V' ⟶ V⟩
       exact ModuleCat.hom_ext (LinearMap.ext (uncurryFun_restrict X V i)) }⟩

/-- The morphism `curryHom` on sections. -/
lemma curryHom_app (V : X.C)
    (a : ((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n).val.obj (op V)) :
    (curryHom X K L M n).val.app (op V) a = curryFun X V a := rfl

/-- The isomorphism `SheafHom(K, SheafHom(L, M))ⁿ ≅ SheafHom(Tot(K ⊗ L), M)ⁿ`. -/
def curryIsoX : (sheafHomComplex X K (sheafHomComplex X L M).obj).obj.X n ≅
    (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M).obj.X n
      where
  hom := curryHom X K L M n
  inv := uncurryHom X K L M n
  hom_inv_id := sheafOfModules_hom_ext_apply fun U a ↦ uncurryFun_curryFun X U.unop a
  inv_hom_id := sheafOfModules_hom_ext_apply fun U ψ ↦ curryFun_uncurryFun X U.unop ψ

variable {n}

/-- The morphism of `curryIsoX` is currying. -/
@[simp] lemma curryIsoX_hom : (curryIsoX X K L M n).hom = curryHom X K L M n := rfl

/-- The inverse of `curryIsoX` is uncurrying. -/
@[simp] lemma curryIsoX_inv : (curryIsoX X K L M n).inv = uncurryHom X K L M n := rfl

/-- The isomorphism `SheafHom(K, SheafHom(L, M)) ≅ SheafHom(Tot(K ⊗ L), M)` of complexes, with
`α ↦ (k ⊗ l ↦ α(k)(l))`. -/
@[stacks 0A90 "the currying isomorphism"]
def sheafHomTensorCurryIso :
    (sheafHomComplex X K (sheafHomComplex X L M).obj).obj ≅
      (sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M).obj :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ curryIsoX X K L M n) (by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    refine sheafOfModules_hom_ext_apply fun ⟨V⟩ a ↦ ?_
    let H := sheafHomComplex X (((tensorComplex X.O).obj K).obj L) M
    refine (H.sectionsEquiv V (i + 1)).injective ?_
    rw [comp_val_app_apply, comp_val_app_apply]
    change H.sectionsEquiv V (i + 1) ((H.obj.d i (i + 1)).val.app (op V) (curryFun X V a)) =
      H.sectionsEquiv V (i + 1) (curryFun X V
        (((sheafHomComplex X K (sheafHomComplex X L M).obj).obj.d i (i + 1)).val.app (op V) a))
    rw [SheafHomComplex.sectionsEquiv_d, sectionsEquiv_curryFun, sectionsEquiv_curryFun,
      curryCochain_delta])

/-- The currying isomorphism in degree `n`. -/
@[simp] lemma sheafHomTensorCurryIso_hom_f (n : ℤ) :
    (sheafHomTensorCurryIso X K L M).hom.f n = curryHom X K L M n := rfl

/-- The inverse of the currying isomorphism in degree `n`. -/
@[simp] lemma sheafHomTensorCurryIso_inv_f (n : ℤ) :
    (sheafHomTensorCurryIso X K L M).inv.f n = uncurryHom X K L M n := rfl

end AlgebraicGeometry.RingedSite

end
