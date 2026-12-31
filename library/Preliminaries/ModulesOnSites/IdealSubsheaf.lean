/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/IdealSubsheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Powers of a sheaf of ideals and its products with modules

Let `O` be a sheaf of commutative rings on a site. A sheaf of ideals `I` is a submodule of `O`. The
power `Iⁿ` and the product `I · N` with a submodule `N` of a sheaf of modules are the smallest
submodules that contain the objectwise power and product.

## Main definitions

* `DCAG.SheafOfModules.sheafifySubmodule`: the smallest submodule of a sheaf of modules that
  contains a submodule of the underlying presheaf.
* `DCAG.Sites.IdealSubsheaf`: sheaves of ideals.
* `DCAG.Sites.idealPow`, `DCAG.Sites.idealSmul`: the power `Iⁿ` and the product `I · N`.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v₁ u₁ u

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- The zero submodule of a sheaf of modules. -/
def zero (M : SheafOfModules.{w} R) : M.Submodule where
  toSubmodule := ⊥
  isSheaf := by
    intro U s hs
    have hM : Presieve.IsSheaf J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
      (isSheaf_iff_isSheaf_of_type _ _).mp
        (Presheaf.isSheaf_comp_of_isSheaf _ _ _ (SheafOfModules.isSheaf M))
    have hz : (show (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj U from s) = 0 := by
      refine (hM _ hs).isSeparatedFor.ext (t₂ := 0) fun V f hf ↦ ?_
      have hmem : (M.val.presheaf.map f.op).hom s ∈ (⊥ : M.val.Submodule).obj (Opposite.op V) := by
        convert hf using 1
        rfl
      change (M.val.presheaf.map f.op).hom s = (M.val.presheaf.map f.op).hom 0
      rw [map_zero]
      exact (_root_.Submodule.mem_bot _).mp hmem
    exact (_root_.Submodule.mem_bot _).mpr (by change s = 0; exact hz)

/-- The sections of the smallest submodule of a sheaf of modules are zero. -/
@[simp]
lemma bot_obj (M : SheafOfModules.{w} R) (U : Cᵒᵖ) : (⊥ : M.Submodule).obj U = ⊥ :=
  le_antisymm (le_iff.mp (bot_le : (⊥ : M.Submodule) ≤ zero M) U) bot_le

/-- The smallest submodule of a sheaf of modules is a zero object. -/
theorem isZero_toSheafOfModules_bot (M : SheafOfModules.{w} R) :
    Limits.IsZero (⊥ : M.Submodule).toSheafOfModules := by
  rw [Limits.IsZero.iff_id_eq_zero]
  ext U x
  have : Subsingleton ((⊥ : M.Submodule).toSheafOfModules.val.obj U) :=
    (show Subsingleton ((⊥ : M.Submodule).obj U) by rw [bot_obj]; infer_instance)
  exact Subsingleton.elim _ _

/-- A submodule of a sheaf of modules equal to `⊥` is a zero object. -/
theorem isZero_toSheafOfModules_of_eq_bot {M : SheafOfModules.{w} R} {N : M.Submodule}
    (h : N = ⊥) : Limits.IsZero N.toSheafOfModules :=
  h ▸ isZero_toSheafOfModules_bot M

end SheafOfModules.Submodule

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{w} R}

/-- The largest submodule of a sheaf of modules has all sections. -/
theorem toSubmodule_top : (⊤ : M.Submodule).toSubmodule = ⊤ :=
  top_unique (show (⊤ : M.val.Submodule) ≤ _ from
    le_of_eq_of_le rfl
      (_root_.SheafOfModules.Submodule.le_iff.1
        (le_top (a := ({ toSubmodule := ⊤, isSheaf := fun _ _ _ => trivial } : M.Submodule)))))

/-- The smallest submodule of the sheaf of modules `M` that contains the submodule `N` of the
underlying presheaf. -/
noncomputable def sheafifySubmodule (N : M.val.Submodule) : M.Submodule :=
  sInf {P : M.Submodule | N ≤ P.toSubmodule}

/-- The submodule `N` is contained in `sheafifySubmodule N`. -/
theorem le_sheafifySubmodule (N : M.val.Submodule) :
    N ≤ (sheafifySubmodule N).toSubmodule := by
  rw [sheafifySubmodule, _root_.SheafOfModules.Submodule.toSubmodule_sInf]
  exact le_sInf (by rintro _ ⟨P, hP, rfl⟩; exact hP)

/-- The submodule `sheafifySubmodule N` is the smallest submodule of `M` that contains `N`. -/
theorem sheafifySubmodule_le {N : M.val.Submodule} {P : M.Submodule}
    (h : N ≤ P.toSubmodule) : sheafifySubmodule N ≤ P :=
  sInf_le h

/-- The map `sheafifySubmodule` is monotone. -/
theorem sheafifySubmodule_mono {N N' : M.val.Submodule} (h : N ≤ N') :
    sheafifySubmodule N ≤ sheafifySubmodule N' :=
  sheafifySubmodule_le (h.trans (le_sheafifySubmodule N'))

/-- A submodule of the sheaf of modules `M` is equal to its own sheafification. -/
@[simp]
theorem sheafifySubmodule_toSubmodule (P : M.Submodule) :
    sheafifySubmodule P.toSubmodule = P :=
  le_antisymm (sheafifySubmodule_le le_rfl)
    (_root_.SheafOfModules.Submodule.le_iff.2 (le_sheafifySubmodule P.toSubmodule))

end DCAG.SheafOfModules

namespace DCAG.Sites

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}

/-- A sheaf of ideals of `O` is a submodule of the sheaf of `O`-modules `O`. -/
@[ega "0 4.1.3" "special case"]
abbrev IdealSubsheaf (O : Sheaf J CommRingCat.{u}) :=
  (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O)).Submodule

variable {O : Sheaf J CommRingCat.{u}}

/-- The ideal of sections of a sheaf of ideals over an object. -/
def sectionIdeal (I : IdealSubsheaf O) (X : Cᵒᵖ) : Ideal (O.obj.obj X) :=
  I.obj X

/-- Membership in the ideal of sections is membership in the sheaf of ideals. -/
theorem mem_sectionIdeal {I : IdealSubsheaf O} {X : Cᵒᵖ} {a : O.obj.obj X} :
    a ∈ sectionIdeal I X ↔ a ∈ I.obj X :=
  Iff.rfl

/-- The restriction maps of `O` preserve a sheaf of ideals. -/
theorem map_mem_sectionIdeal (I : IdealSubsheaf O) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    {a : O.obj.obj X} (ha : a ∈ sectionIdeal I X) : O.obj.map f a ∈ sectionIdeal I Y :=
  I.map_mem f ha

/-- The objectwise `n`-th power of a sheaf of ideals. -/
noncomputable def presheafIdealPow (I : IdealSubsheaf O) (n : ℕ) :
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O)).val.Submodule where
  obj X := sectionIdeal I X ^ n
  map {X Y} f a ha := by
    have h : Ideal.map (O.obj.map f).hom (sectionIdeal I X ^ n) ≤ sectionIdeal I Y ^ n := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono
        (Ideal.map_le_iff_le_comap.2 fun _ h => map_mem_sectionIdeal I f h) n
    exact h (Ideal.mem_map_of_mem _ ha)

/-- The sections of the objectwise `n`-th power are the `n`-th power of the ideal of sections. -/
theorem presheafIdealPow_obj (I : IdealSubsheaf O) (n : ℕ) (X : Cᵒᵖ) :
    (presheafIdealPow I n).obj X = sectionIdeal I X ^ n :=
  rfl

/-- The objectwise first power of `I` is `I`. -/
theorem presheafIdealPow_one (I : IdealSubsheaf O) : presheafIdealPow I 1 = I.toSubmodule :=
  PresheafOfModules.Submodule.ext fun X => (presheafIdealPow_obj I 1 X).trans (Submodule.pow_one _)

/-- The objectwise powers of a sheaf of ideals are antitone. -/
theorem presheafIdealPow_antitone (I : IdealSubsheaf O) {m n : ℕ} (h : m ≤ n) :
    presheafIdealPow I n ≤ presheafIdealPow I m :=
  fun _ => Ideal.pow_le_pow_right h

/-- The `n`-th power `Iⁿ` of a sheaf of ideals, the smallest sheaf of ideals that contains the
objectwise power. -/
noncomputable def idealPow (I : IdealSubsheaf O) (n : ℕ) : IdealSubsheaf O :=
  DCAG.SheafOfModules.sheafifySubmodule (presheafIdealPow I n)

/-- The objectwise `n`-th power is contained in `Iⁿ`. -/
theorem presheafIdealPow_le_idealPow (I : IdealSubsheaf O) (n : ℕ) :
    presheafIdealPow I n ≤ (idealPow I n).toSubmodule :=
  DCAG.SheafOfModules.le_sheafifySubmodule _

/-- An element of the `n`-th power of the ideal of sections of `I` is a section of `Iⁿ`. -/
theorem mem_idealPow_of_mem_pow (I : IdealSubsheaf O) (n : ℕ) {X : Cᵒᵖ} {a : O.obj.obj X}
    (ha : a ∈ sectionIdeal I X ^ n) : a ∈ (idealPow I n).obj X :=
  presheafIdealPow_le_idealPow I n X ha

/-- The sheaf of ideals `Iⁿ` is the smallest one whose sections contain the `n`-th powers of the
ideals of sections. -/
theorem idealPow_le (I : IdealSubsheaf O) (n : ℕ) {P : IdealSubsheaf O}
    (h : ∀ X : Cᵒᵖ, sectionIdeal I X ^ n ≤ P.obj X) : idealPow I n ≤ P :=
  DCAG.SheafOfModules.sheafifySubmodule_le h

/-- We have `I¹ = I`. -/
@[simp]
theorem idealPow_one (I : IdealSubsheaf O) : idealPow I 1 = I := by
  rw [idealPow, presheafIdealPow_one, DCAG.SheafOfModules.sheafifySubmodule_toSubmodule]

/-- The powers of a sheaf of ideals are antitone. -/
theorem idealPow_antitone (I : IdealSubsheaf O) {m n : ℕ} (h : m ≤ n) :
    idealPow I n ≤ idealPow I m :=
  DCAG.SheafOfModules.sheafifySubmodule_mono (presheafIdealPow_antitone I h)

variable {M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)}

/-- The objectwise product `I · N`: over each object, the submodule spanned by the products of
sections of `I` and `N`. -/
noncomputable def presheafIdealSmul (I : IdealSubsheaf O) (N : M.val.Submodule) :
    M.val.Submodule where
  obj X := Submodule.span ((DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj X)
    {z : M.val.obj X | ∃ a : (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj X,
      a ∈ I.obj X ∧ ∃ m ∈ N.obj X, z = a • m}
  map {X Y} f := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨a, ha, m, hm, rfl⟩
    refine Submodule.mem_comap.2 ?_
    change M.val.map f (a • m) ∈ _
    rw [M.val.map_smul]
    exact Submodule.subset_span ⟨_, I.map_mem f ha, _, N.map_mem f hm, rfl⟩

/-- A product of sections of `I` and `N` is a section of the objectwise product. -/
theorem smul_mem_presheafIdealSmul (I : IdealSubsheaf O) {N : M.val.Submodule} {X : Cᵒᵖ}
    {a : (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj X} (ha : a ∈ I.obj X)
    {m : M.val.obj X} (hm : m ∈ N.obj X) : a • m ∈ (presheafIdealSmul I N).obj X :=
  Submodule.subset_span ⟨a, ha, m, hm, rfl⟩

/-- The objectwise product is the smallest submodule that contains all products of sections of `I`
and `N`. -/
theorem presheafIdealSmul_le (I : IdealSubsheaf O) {N : M.val.Submodule}
    {P : M.val.Submodule}
    (h : ∀ (X : Cᵒᵖ) (a : (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj X), a ∈ I.obj X →
      ∀ m ∈ N.obj X, a • m ∈ P.obj X) : presheafIdealSmul I N ≤ P :=
  fun X => Submodule.span_le.2 (by rintro z ⟨a, ha, m, hm, rfl⟩; exact h X a ha m hm)

/-- The objectwise product `I · N` is contained in `N`. -/
theorem presheafIdealSmul_le_self (I : IdealSubsheaf O) (N : M.val.Submodule) :
    presheafIdealSmul I N ≤ N :=
  presheafIdealSmul_le I fun X a _ _ hm => (N.obj X).smul_mem a hm

/-- The objectwise product is monotone in `N`. -/
theorem presheafIdealSmul_mono_right (I : IdealSubsheaf O) {N N' : M.val.Submodule}
    (h : N ≤ N') : presheafIdealSmul I N ≤ presheafIdealSmul I N' :=
  presheafIdealSmul_le I fun _ _ ha _ hm => smul_mem_presheafIdealSmul I ha (h _ hm)

/-- The objectwise product is monotone in `I`. -/
theorem presheafIdealSmul_mono_left {I I' : IdealSubsheaf O} (h : I ≤ I')
    (N : M.val.Submodule) : presheafIdealSmul I N ≤ presheafIdealSmul I' N :=
  presheafIdealSmul_le I fun _ _ ha _ hm =>
    smul_mem_presheafIdealSmul I' (_root_.SheafOfModules.Submodule.le_iff.1 h _ ha) hm

/-- The product `I · N`, the smallest submodule of the sheaf of modules `M` that contains the
objectwise product. -/
@[ega "0 4.1.6" "special case", ega "0 5.3.6"]
noncomputable def idealSmul (I : IdealSubsheaf O) (N : M.Submodule) : M.Submodule :=
  DCAG.SheafOfModules.sheafifySubmodule (presheafIdealSmul I N.toSubmodule)

/-- A product of sections of `I` and `N` is a section of `I · N`. -/
theorem smul_mem_idealSmul (I : IdealSubsheaf O) {N : M.Submodule} {X : Cᵒᵖ}
    {a : (DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj X} (ha : a ∈ I.obj X)
    {m : M.val.obj X} (hm : m ∈ N.obj X) : a • m ∈ (idealSmul I N).obj X :=
  DCAG.SheafOfModules.le_sheafifySubmodule _ X (smul_mem_presheafIdealSmul I ha hm)

/-- The product `I · N` is contained in `N`. -/
theorem idealSmul_le (I : IdealSubsheaf O) (N : M.Submodule) : idealSmul I N ≤ N :=
  DCAG.SheafOfModules.sheafifySubmodule_le (presheafIdealSmul_le_self I N.toSubmodule)

/-- The product `I · N` is monotone in `N`. -/
theorem idealSmul_mono_right (I : IdealSubsheaf O) {N N' : M.Submodule} (h : N ≤ N') :
    idealSmul I N ≤ idealSmul I N' :=
  DCAG.SheafOfModules.sheafifySubmodule_mono
    (presheafIdealSmul_mono_right I (_root_.SheafOfModules.Submodule.le_iff.1 h))

/-- The product `I · N` is monotone in `I`. -/
theorem idealSmul_mono_left {I I' : IdealSubsheaf O} (h : I ≤ I') (N : M.Submodule) :
    idealSmul I N ≤ idealSmul I' N :=
  DCAG.SheafOfModules.sheafifySubmodule_mono (presheafIdealSmul_mono_left h N.toSubmodule)

end DCAG.Sites

end
