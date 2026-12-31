/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/ShortComplex/InverseLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Inverse limits of short exact sequences

## Main results

* `CategoryTheory.ShortComplex.shortExact_map_lim_of_isMittagLeffler`: the inverse limit of short
  exact sequences of modules is short exact if the first system is Mittag-Leffler.
* `Ab.isMittagLeffler_X₃_of_shortExact`, `Ab.shortExact_lim_of_isMittagLeffler`: a quotient of a
  Mittag-Leffler system of abelian groups is Mittag-Leffler, and the same exactness.

## References

* [Stacks Project, Tag 02N1](https://stacks.math.columbia.edu/tag/02N1)
* [Stacks Project, Tag 03CA](https://stacks.math.columbia.edu/tag/03CA)
-/

@[expose] public section

universe u v w

open CategoryTheory Limits

/-- The system of the fibres of a morphism of systems of sets over a compatible family. -/
private def fibreTower {J : Type*} [Category J] {X₂ X₃ : J ⥤ Type w} (g : X₂ ⟶ X₃)
    (c : X₃.sections) : J ⥤ Type w where
  obj n := {b : X₂.obj n // g.app n b = c.val n}
  map {m n} φ := ↾(fun b ↦ (⟨X₂.map φ b.1, by
    have h1 := ConcreteCategory.congr_hom (g.naturality φ) b.1
    simp only [ConcreteCategory.comp_apply] at h1
    rw [h1, b.2, c.property φ]⟩ : {b : X₂.obj n // g.app n b = c.val n}))
  map_id n := by ext b; simp
  map_comp φ ψ := by ext b; simp

/-- The transition maps of the system of fibres are those of the source. -/
private theorem fibreTower_coe_map {J : Type*} [Category J] {X₂ X₃ : J ⥤ Type w} (g : X₂ ⟶ X₃)
    (c : X₃.sections) {m n : J} (φ : m ⟶ n) (b : (fibreTower g c).obj m) :
    ((fibreTower g c).map φ b).1 = X₂.map φ b.1 :=
  rfl

/-- For short exact sequences of modules, the system of the fibres of `S.g` over a compatible
family is Mittag-Leffler if `S.X₁` is. -/
private theorem isMittagLeffler_fibreTower {R : Type u} [Ring R]
    (S : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{v} R))
    (hS : ∀ n : ℕᵒᵖ, (S.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj n)).ShortExact)
    (hML : (S.X₁ ⋙ forget (ModuleCat.{v} R)).IsMittagLeffler)
    (c : (S.X₃ ⋙ forget (ModuleCat.{v} R)).sections) :
    (fibreTower (Functor.whiskerRight S.g (forget (ModuleCat.{v} R))) c).IsMittagLeffler := by
  have hsurj : ∀ n : ℕᵒᵖ, Function.Surjective (S.g.app n) :=
    fun n ↦ (ModuleCat.epi_iff_surjective _).1 (hS n).epi_g
  have hex : ∀ (n : ℕᵒᵖ) (x : S.X₂.obj n), S.g.app n x = 0 → ∃ y : S.X₁.obj n, S.f.app n y = x :=
    fun n ↦ (S.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj n)).moduleCat_exact_iff.1 (hS n).exact
  have hzero : ∀ (n : ℕᵒᵖ) (y : S.X₁.obj n), S.g.app n (S.f.app n y) = 0 :=
    fun n ↦ (S.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj n)).moduleCat_zero_apply
  refine (Functor.isMittagLeffler_iff_subset_range_comp _).2 fun n ↦ ?_
  obtain ⟨m, φ₀, hφ₀⟩ := hML n
  refine ⟨m, φ₀, fun k χ y hy ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨b', hb'⟩ := hsurj k (c.val k)
  have hw : S.g.app m (S.X₂.map χ b') = c.val m := by
    rw [NatTrans.naturality_apply S.g χ b', hb']
    exact c.property χ
  obtain ⟨a, ha⟩ := hex m (@id (S.X₂.obj m) b.1 - S.X₂.map χ b') (by
    rw [_root_.map_sub, hw, sub_eq_zero]
    exact b.2)
  obtain ⟨a', ha' : S.X₁.map (χ ≫ φ₀) a' = S.X₁.map φ₀ a⟩ := hφ₀ (χ ≫ φ₀) ⟨a, rfl⟩
  refine ⟨⟨b' + S.f.app k a', ?_⟩, Subtype.ext ?_⟩
  · change S.g.app k (b' + S.f.app k a') = c.val k
    rw [_root_.map_add, hb', hzero k a', add_zero]
  · change S.X₂.map (χ ≫ φ₀) (b' + S.f.app k a') = S.X₂.map φ₀ b.1
    have h₁ : S.X₂.map (χ ≫ φ₀) (S.f.app k a') = S.X₂.map φ₀ (S.f.app m a) := by
      rw [← NatTrans.naturality_apply S.f (χ ≫ φ₀) a', ha', NatTrans.naturality_apply S.f φ₀ a]
    have h₂ : S.X₂.map (χ ≫ φ₀) b' = S.X₂.map φ₀ (S.X₂.map χ b') := Functor.map_comp_apply _ _ _ _
    rw [_root_.map_add, h₁, h₂, ha, ← _root_.map_add]
    congr 1
    abel

/-- A compatible family of elements of a system of modules is given by an element of the inverse
limit. -/
private theorem exists_limit_π_eq {R : Type u} [Ring R] (F : ℕᵒᵖ ⥤ ModuleCat.{v} R)
    (s : (F ⋙ forget (ModuleCat.{v} R)).sections) :
    ∃ x : ToType (limit F), ∀ n, limit.π F n x = s.val n := by
  refine ⟨(Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat.{v} R))
    (limit.isLimit F))).symm s, fun n ↦ ?_⟩
  simpa using Types.isLimitEquivSections_symm_apply
    (isLimitOfPreserves (forget (ModuleCat.{v} R)) (limit.isLimit F)) s n

/-- The morphism of inverse limits given by `α` is `α` on the components. -/
private theorem limit_π_limMap {R : Type u} [Ring R] {F G : ℕᵒᵖ ⥤ ModuleCat.{v} R} (α : F ⟶ G)
    (n : ℕᵒᵖ) (x : ToType (limit F)) :
    limit.π G n (limMap α x) = α.app n (limit.π F n x) := by
  simp

/-- The components of an element of the inverse limit form a compatible family. -/
private theorem map_limit_π {R : Type u} [Ring R] (F : ℕᵒᵖ ⥤ ModuleCat.{v} R) {m n : ℕᵒᵖ}
    (φ : m ⟶ n) (x : ToType (limit F)) : F.map φ (limit.π F m x) = limit.π F n x := by
  simp

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex

/-- A short complex of systems of modules that is short exact at each index is short exact. -/
private theorem shortExact_of_evaluation {R : Type u} [Ring R]
    (S : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{v} R))
    (hS : ∀ n : ℕᵒᵖ, (S.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj n)).ShortExact) :
    S.ShortExact where
  exact := S.exact_iff_isZero_homology.2 <| Functor.isZero _ fun n ↦
    ((S.map _).exact_iff_isZero_homology.1 (hS n).exact).of_iso
      (S.mapHomologyIso ((evaluation _ _).obj n)).symm
  mono_f := (NatTrans.mono_iff_mono_app _).2 fun n ↦ (hS n).mono_f
  epi_g := (NatTrans.epi_iff_epi_app _).2 fun n ↦ (hS n).epi_g

/-- The inverse limit of a system of short exact sequences of modules indexed by `ℕ` is short
exact if the system `S.X₁` is Mittag-Leffler. -/
@[stacks 03CA, ega "0 13.2.2" "ℕ-indexed systems", ega "III 4.1.7.21" "more general"]
theorem shortExact_map_lim_of_isMittagLeffler {R : Type u} [Ring R]
    (S : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{v} R))
    (hS : ∀ n : ℕᵒᵖ, (S.map ((evaluation ℕᵒᵖ (ModuleCat.{v} R)).obj n)).ShortExact)
    (hML : (S.X₁ ⋙ forget (ModuleCat.{v} R)).IsMittagLeffler) :
    (S.map (lim : (ℕᵒᵖ ⥤ ModuleCat.{v} R) ⥤ ModuleCat.{v} R)).ShortExact := by
  have h := shortExact_of_evaluation S hS
  have := h.mono_f
  have hsurj : ∀ n : ℕᵒᵖ, Function.Surjective (S.g.app n) :=
    fun n ↦ (ModuleCat.epi_iff_surjective _).1 (hS n).epi_g
  refine { exact := h.exact.map_of_mono_of_preservesKernel _ h.mono_f inferInstance
           mono_f := inferInstanceAs (Mono (lim.map S.f))
           epi_g := (ModuleCat.epi_iff_surjective _).2 fun z ↦ ?_ }
  obtain ⟨c, hc⟩ : ∃ c : (S.X₃ ⋙ forget (ModuleCat.{v} R)).sections,
      ∀ n, c.val n = limit.π S.X₃ n z :=
    ⟨⟨fun n ↦ limit.π S.X₃ n z, fun φ ↦ map_limit_π S.X₃ φ z⟩, fun n ↦ rfl⟩
  obtain ⟨sec⟩ := nonempty_sections_of_isMittagLeffler
    (isMittagLeffler_fibreTower S hS hML c)
    (fun n ↦ let ⟨b, hb⟩ := hsurj n (c.val n); ⟨⟨b, hb⟩⟩)
  have hcompat : ∀ {m n : ℕᵒᵖ} (φ : m ⟶ n), S.X₂.map φ (sec.val m).1 = (sec.val n).1 :=
    fun {_ _} φ ↦ (fibreTower_coe_map _ _ φ (sec.val _)).symm.trans
      (congrArg (fun t ↦ t.1) (sec.property φ))
  obtain ⟨x, hx⟩ := exists_limit_π_eq S.X₂ ⟨fun n ↦ (sec.val n).1, fun φ ↦ hcompat φ⟩
  refine ⟨x, Concrete.limit_ext S.X₃ _ _ fun n ↦ ?_⟩
  have hxn : limit.π S.X₂ n x = (sec.val n).1 := hx n
  refine (limit_π_limMap S.g n x).trans ?_
  rw [hxn, ← hc n]
  exact (sec.val n).2

end CategoryTheory.ShortComplex

section

open CategoryTheory CategoryTheory.Limits

/-- The image of a Mittag-Leffler system of sets under a surjective morphism of systems is
Mittag-Leffler. -/
lemma IsMittagLeffler_of_surjective_natTrans
    {B C : ℕᵒᵖ ⥤ Type u} (α : B ⟶ C)
    (hα : ∀ i, Function.Surjective (α.app i))
    (hB : B.IsMittagLeffler) : C.IsMittagLeffler := by
  apply (C.isMittagLeffler_iff_subset_range_comp).2
  intro j
  obtain ⟨i, f, hf⟩ := (B.isMittagLeffler_iff_subset_range_comp).1 hB j
  refine ⟨i, f, fun k g y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨a, rfl⟩ := hα i x
  obtain ⟨b, hb⟩ := hf g ⟨a, rfl⟩
  refine ⟨α.app k b, ?_⟩
  rw [← NatTrans.naturality_apply α (g ≫ f), hb,
    NatTrans.naturality_apply α f]

/-- The functor from abelian groups to `ℤ`-modules. -/
@[implicit_reducible]
private def abToIntModules : Ab.{u} ⥤ ModuleCat.{u} ℤ where
  obj A := ModuleCat.of ℤ A
  map f := ModuleCat.ofHom f.hom.toIntLinearMap

/-- The functor from abelian groups to `ℤ`-modules followed by the forgetful functor is the
identity. -/
private def abToIntModulesCompForget₂ :
    abToIntModules ⋙ forget₂ (ModuleCat.{u} ℤ) Ab.{u} ≅ 𝟭 Ab.{u} :=
  NatIso.ofComponents (fun A ↦ Iso.refl A)

/-- The functor from abelian groups to `ℤ`-modules is an equivalence. -/
private instance : abToIntModules.{u}.IsEquivalence :=
  Functor.isEquivalence_of_iso
    ((Functor.isoWhiskerLeft _ (forget₂ (ModuleCat.{u} ℤ) Ab.{u}).asEquivalence.unitIso).trans
      ((Functor.associator _ _ _).symm.trans
        ((Functor.isoWhiskerRight abToIntModulesCompForget₂ _).trans
          (Functor.leftUnitor _)))).symm

/-- The inverse limit of abelian groups is that of the `ℤ`-modules. -/
private noncomputable def limIsoOfIntModules :
    ((Functor.whiskeringRight ℕᵒᵖ Ab.{u} (ModuleCat.{u} ℤ)).obj abToIntModules.{u} ⋙ lim) ⋙
      forget₂ (ModuleCat.{u} ℤ) Ab.{u} ≅ (lim : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ Ab.{u}) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (preservesLimitNatIso (forget₂ (ModuleCat.{u} ℤ) Ab.{u})) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.whiskeringRightObjCompIso _ _ ≪≫
        (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso abToIntModulesCompForget₂.{u} ≪≫
        Functor.whiskeringRightObjIdIso) lim ≪≫
    Functor.leftUnitor _

/-- A quotient of a Mittag-Leffler system of abelian groups is Mittag-Leffler. -/
@[stacks 02N1 "ML_quotient", ega "0 13.2.1" "(i), systems over ℕ", sga "5 V 2.1.2" "(i)"]
theorem Ab.isMittagLeffler_X₃_of_shortExact
    (S : ShortComplex (ℕᵒᵖ ⥤ Ab.{u})) (h : S.ShortExact)
    (hB : (S.X₂ ⋙ forget Ab).IsMittagLeffler) : (S.X₃ ⋙ forget Ab).IsMittagLeffler :=
  IsMittagLeffler_of_surjective_natTrans (Functor.whiskerRight S.g (forget Ab))
    (fun i ↦ (AddCommGrpCat.epi_iff_surjective _).1
      (h.map_of_exact ((evaluation ℕᵒᵖ Ab.{u}).obj i)).epi_g) hB

/-- The inverse limit of short exact sequences `0 ⟶ Aₙ ⟶ Bₙ ⟶ Cₙ ⟶ 0` of abelian groups is short
exact if the system of the `Aₙ` is Mittag-Leffler. -/
@[stacks 02N1 "ML_short_exact", ega "0 13.2.2" "systems over ℕ"]
theorem Ab.shortExact_lim_of_isMittagLeffler
    (S : ShortComplex (ℕᵒᵖ ⥤ Ab.{u})) (h : S.ShortExact)
    (hA : (S.X₁ ⋙ forget Ab).IsMittagLeffler) :
    (S.map (lim : (ℕᵒᵖ ⥤ Ab.{u}) ⥤ Ab.{u})).ShortExact := by
  let L := (Functor.whiskeringRight ℕᵒᵖ Ab.{u} (ModuleCat.{u} ℤ)).obj abToIntModules
  have hT := h.map_of_exact L
  have hlim := (S.map L).shortExact_map_lim_of_isMittagLeffler
    (fun i ↦ hT.map_of_exact ((evaluation ℕᵒᵖ (ModuleCat.{u} ℤ)).obj i)) hA
  refine ShortComplex.shortExact_of_iso (S.mapNatIso limIsoOfIntModules) ?_
  rw [ShortComplex.map_comp, ShortComplex.map_comp]
  exact hlim.map_of_exact _

end
