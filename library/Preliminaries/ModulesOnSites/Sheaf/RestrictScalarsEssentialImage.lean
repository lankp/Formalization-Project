/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RestrictScalarsEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.Tags.StacksAttribute

/-!
# Sheaves of modules annihilated by the kernel of a morphism of ring sheaves

## References

* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public section

open CategoryTheory Opposite

universe v v' u u'

namespace DCAG.SheafOfModules.ChangeOfRings

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}

/-- The presheaf of sets of a sheaf of abelian groups is a sheaf. -/
theorem isSheafOfTypes_of_isSheaf (P : Cᵒᵖ ⥤ AddCommGrpCat.{v}) (h : Presheaf.IsSheaf J P) :
    Presieve.IsSheaf J (P ⋙ forget AddCommGrpCat.{v}) :=
  Presieve.isSheaf_iso J (Functor.isoWhiskerLeft P AddCommGrpCat.coyonedaObjIsoForget)
    (h (AddCommGrpCat.of (ULift.{v} ℤ)))

section Restriction

variable {R : Sheaf J RingCat.{u}} (G : SheafOfModules.{v} R)

/-- The restriction of a section, as a section over the source. -/
noncomputable def sectionRestrict {X : Cᵒᵖ} (m : G.val.obj X) {Y : C} (g : Y ⟶ X.unop) :
    G.val.obj (op Y) :=
  G.val.map g.op m

/-- The restriction map of the underlying presheaf of abelian groups of `G` applied to a section
is `sectionRestrict`. -/
@[simp]
lemma coe_map_sectionRestrict {X : Cᵒᵖ} (m : G.val.obj X) {Y : C} (g : Y ⟶ X.unop) :
    (G.val.presheaf ⋙ forget AddCommGrpCat.{v}).map g.op m = sectionRestrict G m g :=
  rfl

/-- Restricting a section along the identity leaves it unchanged. -/
@[simp]
lemma sectionRestrict_id {X : Cᵒᵖ} (m : G.val.obj X) :
    sectionRestrict G m (𝟙 X.unop) = m :=
  CategoryTheory.congr_fun (G.val.presheaf.map_id X) m

/-- Restricting along `g` and then along `h` is restricting along `h ≫ g`. -/
lemma sectionRestrict_sectionRestrict {X : Cᵒᵖ} (m : G.val.obj X) {Y Z : C} (g : Y ⟶ X.unop)
    (h : Z ⟶ Y) : sectionRestrict G (sectionRestrict G m g) h = sectionRestrict G m (h ≫ g) :=
  (G.val.map_comp_apply g.op h.op m).symm

/-- The restriction of the zero section is zero. -/
@[simp]
lemma sectionRestrict_zero {X : Cᵒᵖ} {Y : C} (g : Y ⟶ X.unop) :
    sectionRestrict G (0 : G.val.obj X) g = 0 :=
  map_zero (G.val.map g.op).hom

/-- Restriction of sections is additive. -/
@[simp]
lemma sectionRestrict_add {X : Cᵒᵖ} (m m' : G.val.obj X) {Y : C} (g : Y ⟶ X.unop) :
    sectionRestrict G (m + m') g = sectionRestrict G m g + sectionRestrict G m' g :=
  map_add (G.val.map g.op).hom m m'

/-- The restriction of `b • m` is the restriction of `b` acting on the restriction of `m`. -/
lemma sectionRestrict_smul {X : Cᵒᵖ} (b : R.obj.obj X) (m : G.val.obj X) {Y : C}
    (g : Y ⟶ X.unop) :
    sectionRestrict G (b • m) g = R.obj.map g.op b • sectionRestrict G m g :=
  G.val.map_smul g.op b m

/-- Separatedness: two sections of a sheaf of modules over `X` that have the same restriction to
every member of a covering sieve of `X` are equal. -/
theorem sections_ext {X : Cᵒᵖ} {S : Sieve X.unop} (hS : S ∈ J X.unop) {t t' : G.val.obj X}
    (h : ∀ ⦃Y : C⦄ ⦃g : Y ⟶ X.unop⦄, S.arrows g →
      sectionRestrict G t g = sectionRestrict G t' g) :
    t = t' :=
  (isSheafOfTypes_of_isSheaf G.val.presheaf G.isSheaf S hS).isSeparatedFor.ext h

end Restriction

section Lift

variable {R R' : Sheaf J RingCat.{u}} (α : R ⟶ R') (G : SheafOfModules.{v} R)
  (hG : ∀ (X : Cᵒᵖ) (a : R.obj.obj X), a ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : G.val.obj X, a • m = 0)

include hG in
/-- Two sections of `R` with the same image under `α` act in the same way on a sheaf of modules
annihilated by the kernel of `α`: their difference is killed by `α`, hence acts by zero. -/
theorem smul_eq_of_app_eq {X : Cᵒᵖ} {b b' : R.obj.obj X}
    (h : (α.hom.app X).hom b = (α.hom.app X).hom b') (m : G.val.obj X) : b • m = b' • m := by
  have h0 : (b - b') • m = 0 := hG X (b - b') (by simp [RingHom.mem_ker, h]) m
  rw [sub_smul, sub_eq_zero] at h0
  exact h0

/-- The family of local products used to define the lifted action: over a member `g` of the image
sieve of the scalar `a`, the action of a chosen lift of `a` on the restriction of `m`. -/
noncomputable def liftedFamily {X : Cᵒᵖ} (a : R'.obj.obj X) (m : G.val.obj X) :
    Presieve.FamilyOfElements (G.val.presheaf ⋙ forget AddCommGrpCat.{v})
      (Presheaf.imageSieve α.hom a).arrows :=
  fun _ g hg ↦ Presheaf.localPreimage α.hom a g hg • sectionRestrict G m g

include hG in
/-- The family `liftedFamily α G a m` is compatible. -/
lemma liftedFamily_compatible {X : Cᵒᵖ} (a : R'.obj.obj X) (m : G.val.obj X) :
    (liftedFamily α G a m).Compatible := by
  refine (Presieve.compatible_iff_sieveCompatible _).2 (fun Y Z g h hg ↦ ?_)
  have hb : (α.hom.app (op Z)).hom
      (R.obj.map h.op (Presheaf.localPreimage α.hom a g hg)) =
      (α.hom.app (op Z)).hom (Presheaf.localPreimage α.hom a (h ≫ g)
        ((Presheaf.imageSieve α.hom a).downward_closed hg h)) := by
    have h1 := Presheaf.app_localPreimage α.hom a g hg
    have h2 := Presheaf.app_localPreimage α.hom a (h ≫ g)
      ((Presheaf.imageSieve α.hom a).downward_closed hg h)
    have h3 := ConcreteCategory.congr_hom (α.hom.naturality h.op)
      (Presheaf.localPreimage α.hom a g hg)
    simp only [ConcreteCategory.comp_apply] at h3
    rw [h3, h1, h2, op_comp, R'.obj.map_comp, ConcreteCategory.comp_apply]
  change Presheaf.localPreimage α.hom a (h ≫ g) _ • sectionRestrict G m (h ≫ g) =
    sectionRestrict G (Presheaf.localPreimage α.hom a g hg • sectionRestrict G m g) h
  rw [sectionRestrict_smul, sectionRestrict_sectionRestrict]
  exact (smul_eq_of_app_eq α G hG hb _).symm

variable [Sheaf.IsLocallySurjective α]

include hG in
/-- The action of a section `a` of `R'` on a section of `G`: locally that of a lift of `a` to `R`.
-/
noncomputable def liftedSMul {X : Cᵒᵖ} (a : R'.obj.obj X) (m : G.val.obj X) : G.val.obj X :=
  (isSheafOfTypes_of_isSheaf G.val.presheaf G.isSheaf _
      (Presheaf.imageSieve_mem J α.hom a)).amalgamate
    (liftedFamily α G a m) (liftedFamily_compatible α G hG a m)

/-- If `b` lifts `a` over `Y`, then the restriction of `a • m` is `b` times that of `m`. -/
theorem map_liftedSMul {X : Cᵒᵖ} (a : R'.obj.obj X) (m : G.val.obj X) {Y : C} (g : Y ⟶ X.unop)
    (b : R.obj.obj (op Y)) (hb : (α.hom.app (op Y)).hom b = (R'.obj.map g.op).hom a) :
    sectionRestrict G (liftedSMul α G hG a m) g = b • sectionRestrict G m g := by
  have hg : (Presheaf.imageSieve α.hom a).arrows g := ⟨b, hb⟩
  have key := (isSheafOfTypes_of_isSheaf G.val.presheaf G.isSheaf _
    (Presheaf.imageSieve_mem J α.hom a)).valid_glue
      (liftedFamily_compatible α G hG a m) g hg
  have h2 : sectionRestrict G (liftedSMul α G hG a m) g =
      Presheaf.localPreimage α.hom a g hg • sectionRestrict G m g := key
  rw [h2]
  refine smul_eq_of_app_eq α G hG ?_ _
  rw [Presheaf.app_localPreimage α.hom a g hg, hb]

/-- The lifted action of a section of the form `α b` is the original action of `b`: take the
identity as the covering and `b` as its own lift. -/
theorem liftedSMul_app {X : Cᵒᵖ} (b : R.obj.obj X) (m : G.val.obj X) :
    liftedSMul α G hG ((α.hom.app X).hom b) m = b • m := by
  have key := map_liftedSMul α G hG ((α.hom.app X).hom b) m (𝟙 X.unop) b (by simp)
  simpa using key

/-- Separatedness over the image sieve of `a`: sections of `G` are equal if their restrictions
agree along every `g` over which `a` admits a lift `b`. -/
private theorem sections_ext_of_lift {X : Cᵒᵖ} (a : R'.obj.obj X) {t t' : G.val.obj X}
    (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X.unop) (b : R.obj.obj (op Y)),
      (α.hom.app (op Y)).hom b = (R'.obj.map g.op).hom a →
      sectionRestrict G t g = sectionRestrict G t' g) : t = t' :=
  sections_ext G (Presheaf.imageSieve_mem J α.hom a) fun _ g ⟨b, hb⟩ ↦ h g b hb

/-- Separatedness over the intersection of the image sieves of `a` and `a'`. -/
private theorem sections_ext_of_lift₂ {X : Cᵒᵖ} (a a' : R'.obj.obj X) {t t' : G.val.obj X}
    (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X.unop) (b b' : R.obj.obj (op Y)),
      (α.hom.app (op Y)).hom b = (R'.obj.map g.op).hom a →
      (α.hom.app (op Y)).hom b' = (R'.obj.map g.op).hom a' →
      sectionRestrict G t g = sectionRestrict G t' g) : t = t' :=
  sections_ext G (J.intersection_covering (Presheaf.imageSieve_mem J α.hom a)
    (Presheaf.imageSieve_mem J α.hom a')) fun _ g ⟨⟨b, hb⟩, ⟨b', hb'⟩⟩ ↦ h g b b' hb hb'

/-! ### The module axioms for the lifted action -/

/-- The section `1` of `R'` acts as the identity under the lifted action. -/
theorem one_liftedSMul {X : Cᵒᵖ} (m : G.val.obj X) : liftedSMul α G hG 1 m = m := by
  refine sections_ext G (J.top_mem X.unop) (fun Y g _ ↦ ?_)
  rw [map_liftedSMul α G hG _ _ g 1 (by simp), one_smul]

/-- The lifted action of a product is the composite of the lifted actions. -/
theorem mul_liftedSMul {X : Cᵒᵖ} (a a' : R'.obj.obj X) (m : G.val.obj X) :
    liftedSMul α G hG (a * a') m = liftedSMul α G hG a (liftedSMul α G hG a' m) := by
  refine sections_ext_of_lift₂ α G a a' (fun Y g b b' hb hb' ↦ ?_)
  rw [map_liftedSMul α G hG _ _ g (b * b') (by simp [hb, hb']),
    map_liftedSMul α G hG a _ g b hb, map_liftedSMul α G hG a' m g b' hb', mul_smul]

/-- The lifted action of any scalar on the zero section is zero. -/
theorem liftedSMul_zero {X : Cᵒᵖ} (a : R'.obj.obj X) :
    liftedSMul α G hG a (0 : G.val.obj X) = 0 := by
  refine sections_ext_of_lift α G a (fun Y g b hb ↦ ?_)
  rw [map_liftedSMul α G hG a _ g b hb, sectionRestrict_zero, smul_zero]

/-- The lifted action of a scalar is additive in the section. -/
theorem liftedSMul_add {X : Cᵒᵖ} (a : R'.obj.obj X) (m m' : G.val.obj X) :
    liftedSMul α G hG a (m + m') = liftedSMul α G hG a m + liftedSMul α G hG a m' := by
  refine sections_ext_of_lift α G a (fun Y g b hb ↦ ?_)
  rw [map_liftedSMul α G hG a _ g b hb, sectionRestrict_add, sectionRestrict_add,
    map_liftedSMul α G hG a m g b hb, map_liftedSMul α G hG a m' g b hb, smul_add]

/-- The lifted action is additive in the scalar. -/
theorem add_liftedSMul {X : Cᵒᵖ} (a a' : R'.obj.obj X) (m : G.val.obj X) :
    liftedSMul α G hG (a + a') m = liftedSMul α G hG a m + liftedSMul α G hG a' m := by
  refine sections_ext_of_lift₂ α G a a' (fun Y g b b' hb hb' ↦ ?_)
  rw [map_liftedSMul α G hG _ _ g (b + b') (by simp [hb, hb']), sectionRestrict_add,
    map_liftedSMul α G hG a m g b hb, map_liftedSMul α G hG a' m g b' hb', add_smul]

/-- The section `0` of `R'` acts as zero under the lifted action. -/
theorem zero_liftedSMul {X : Cᵒᵖ} (m : G.val.obj X) : liftedSMul α G hG 0 m = 0 := by
  refine sections_ext G (J.top_mem X.unop) (fun Y g _ ↦ ?_)
  rw [map_liftedSMul α G hG _ _ g 0 (by simp), zero_smul, sectionRestrict_zero]

include hG in
/-- The `R'`-module structure on the sections of `G` given by the lifted action. -/
@[instance_reducible]
noncomputable def liftedModule (X : Cᵒᵖ) :
    Module (R'.obj.obj X) (G.val.presheaf.obj X) where
  smul a m := liftedSMul α G hG a m
  one_smul := one_liftedSMul α G hG
  mul_smul := mul_liftedSMul α G hG
  smul_zero := liftedSMul_zero α G hG
  smul_add := liftedSMul_add α G hG
  add_smul := add_liftedSMul α G hG
  zero_smul := zero_liftedSMul α G hG

/-- The semilinearity of the restriction maps of `G` for the lifted action: the restriction of
`a • m` is `(R'.map f a) • (restriction of m)`. Proved by separatedness over the pullback of the
image sieve of `a`. -/
theorem map_smul_liftedSMul ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y) (a : R'.obj.obj X) (m : G.val.obj X) :
    sectionRestrict G (liftedSMul α G hG a m) f.unop =
      liftedSMul α G hG ((R'.obj.map f).hom a) (sectionRestrict G m f.unop) := by
  refine sections_ext G (J.pullback_stable f.unop (Presheaf.imageSieve_mem J α.hom a))
    (fun Z g hg ↦ ?_)
  obtain ⟨b, hb⟩ := hg
  have hb' : (α.hom.app (op Z)).hom b = (R'.obj.map g.op).hom ((R'.obj.map f).hom a) := by
    rw [hb, op_comp, R'.obj.map_comp, ConcreteCategory.comp_apply]
    rfl
  rw [sectionRestrict_sectionRestrict, map_liftedSMul α G hG a m (g ≫ f.unop) b hb,
    map_liftedSMul α G hG _ _ g b hb', sectionRestrict_sectionRestrict]

include hG in
/-- The sheaf of `R'`-modules obtained from an `I`-annihilated sheaf of `R`-modules: the same
underlying presheaf of abelian groups, with the lifted action. -/
noncomputable def liftedSheaf : SheafOfModules.{v} R' where
  val :=
    @PresheafOfModules.ofPresheaf C _ R'.obj G.val.presheaf (liftedModule α G hG)
      (fun _ _ f a m ↦ map_smul_liftedSMul α G hG f a m)
  isSheaf := G.isSheaf

/-- The identity of the presheaf of abelian groups of `G`, as a morphism from that of `liftedSheaf`.
-/
noncomputable def liftedPresheafId :
    ((PresheafOfModules.restrictScalars.{v} α.hom).obj (liftedSheaf α G hG).val).presheaf ⟶
      G.val.presheaf :=
  𝟙 _

/-- Restriction of scalars along `α` takes `liftedSheaf` back to `G`: the underlying presheaves of
abelian groups are the same, and the two actions of a section `b` of `R` agree because the lifted
action of `α b` is the action of `b`. -/
noncomputable def restrictScalarsLiftedSheafIso :
    (SheafOfModules.restrictScalars.{v} α).obj (liftedSheaf α G hG) ≅ G where
  hom := ⟨PresheafOfModules.homMk (liftedPresheafId α G hG)
    (fun X b m ↦ liftedSMul_app α G hG b m)⟩
  inv := ⟨PresheafOfModules.homMk (M₂ := (PresheafOfModules.restrictScalars.{v} α.hom).obj
      (liftedSheaf α G hG).val) (liftedPresheafId α G hG)
    (fun X b m ↦ (liftedSMul_app α G hG b m).symm)⟩
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

end Lift

end DCAG.SheafOfModules.ChangeOfRings
