/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedCategory/FibreProductsCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Preliminaries.Tags.StacksAttribute

/-!
# Fibre products along strongly cartesian morphisms

Let `p : 𝒮 ⥤ 𝒞` be a category over `𝒞`, and `φ : x ⟶ y`, `g : z ⟶ y` morphisms of `𝒮` with `φ`
strongly cartesian. If `p x ×_{p y} p z` exists and `a : w ⟶ z` is strongly cartesian over its
projection to `p z`, then `w` is the fibre product of `x` and `z` over `y`.

## References

* [Stacks Project, Tag 06N4](https://stacks.math.columbia.edu/tag/06N4)
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒮 : Type u₂} [Category.{v₂} 𝒮]

/-- The morphism `eqToHom hw ≫ pr₁` lifts through the strongly cartesian morphism `φ`
to a morphism `b : w ⟶ x` with `b ≫ φ = a ≫ g`. -/
private lemma exists_lift_of_pullbackFst
    (p : 𝒮 ⥤ 𝒞) {x y z : 𝒮} (φ : x ⟶ y) (g : z ⟶ y)
    [Functor.IsStronglyCartesian p (p.map φ) φ]
    [Limits.HasPullback (p.map φ) (p.map g)]
    (w : 𝒮) (a : w ⟶ z)
    (hw : p.obj w = Limits.pullback (p.map φ) (p.map g))
    (ha : p.map a = eqToHom hw ≫ Limits.pullback.snd (p.map φ) (p.map g)) :
    ∃ b : w ⟶ x,
      b ≫ φ = a ≫ g ∧
      p.map b = eqToHom hw ≫ Limits.pullback.fst (p.map φ) (p.map g) := by
  have heq : p.map (a ≫ g) =
      (eqToHom hw ≫ Limits.pullback.fst (p.map φ) (p.map g)) ≫ p.map φ := by
    simp [p.map_comp, ha, Limits.pullback.condition]
  have : p.IsHomLift (p.map (a ≫ g)) (a ≫ g) := Functor.IsHomLift.map (a ≫ g)
  obtain ⟨b, ⟨_, hb2⟩, _⟩ :=
    Functor.IsStronglyCartesian.universal_property p (p.map φ) φ
      (eqToHom hw ≫ Limits.pullback.fst (p.map φ) (p.map g))
      (p.map (a ≫ g)) heq (a ≫ g)
  refine ⟨b, hb2, ?_⟩
  simpa using IsHomLift.fac' p (eqToHom hw ≫ Limits.pullback.fst (p.map φ) (p.map g)) b

/-- A competing pair `f' : t ⟶ x`, `k : t ⟶ z` with `f' ≫ φ = k ≫ g` induces a
morphism `p t ⟶ p w` in the base, which lifts through the strongly cartesian
morphism `a` to a morphism `u : t ⟶ w` with `u ≫ a = k`. -/
private lemma exists_lift_of_commSq
    (p : 𝒮 ⥤ 𝒞) {x y z : 𝒮} (φ : x ⟶ y) (g : z ⟶ y)
    [Limits.HasPullback (p.map φ) (p.map g)]
    (w : 𝒮) (a : w ⟶ z)
    (hw : p.obj w = Limits.pullback (p.map φ) (p.map g))
    (ha : p.map a = eqToHom hw ≫ Limits.pullback.snd (p.map φ) (p.map g))
    [Functor.IsStronglyCartesian p (p.map a) a]
    {t : 𝒮} (f' : t ⟶ x) (k : t ⟶ z) (hfk : f' ≫ φ = k ≫ g) :
    ∃ u : t ⟶ w,
      u ≫ a = k ∧
      p.map u = Limits.pullback.lift (p.map f') (p.map k)
          (by rw [← Functor.map_comp, ← Functor.map_comp, hfk]) ≫ eqToHom hw.symm := by
  set α : p.obj t ⟶ p.obj w :=
    Limits.pullback.lift (p.map f') (p.map k)
      (by rw [← Functor.map_comp, ← Functor.map_comp, hfk]) ≫ eqToHom hw.symm with hα_def
  have hα_eq : α ≫ p.map a = p.map k := by
    simp [hα_def, ha]
  obtain ⟨u, ⟨_, huComp⟩, _⟩ :=
    Functor.IsStronglyCartesian.universal_property p (p.map a) a
      (R' := p.obj t) (a' := t) α (p.map k) hα_eq.symm k
  exact ⟨u, huComp, (IsHomLift.eq_of_isHomLift p α u).symm⟩

/-- Two morphisms into the source of a strongly cartesian morphism are equal if their images under
`p` and their composites with it are. -/
private lemma eq_of_map_eq_of_comp_eq
    (p : 𝒮 ⥤ 𝒞) {x y : 𝒮} (φ : x ⟶ y) [Functor.IsStronglyCartesian p (p.map φ) φ]
    {t : 𝒮} {u u' : t ⟶ x} (hmap : p.map u = p.map u') (h : u ≫ φ = u' ≫ φ) : u = u' := by
  have : p.IsHomLift (p.map u) u := Functor.IsHomLift.map u
  have : p.IsHomLift (p.map u) u' := hmap ▸ Functor.IsHomLift.map u'
  exact Functor.IsStronglyCartesian.ext p (p.map φ) φ (p.map u) h

/-- Two morphisms `t ⟶ w` are equal if their composites with `a` and with `b` are. -/
private lemma eq_of_comp_eq_of_isStronglyCartesian
    (p : 𝒮 ⥤ 𝒞) {x y z : 𝒮} (φ : x ⟶ y) (g : z ⟶ y)
    [Limits.HasPullback (p.map φ) (p.map g)]
    (w : 𝒮) (a : w ⟶ z) (b : w ⟶ x)
    (hw : p.obj w = Limits.pullback (p.map φ) (p.map g))
    (ha : p.map a = eqToHom hw ≫ Limits.pullback.snd (p.map φ) (p.map g))
    (hb : p.map b = eqToHom hw ≫ Limits.pullback.fst (p.map φ) (p.map g))
    [Functor.IsStronglyCartesian p (p.map a) a]
    {t : 𝒮} {u u' : t ⟶ w}
    (hub : u ≫ b = u' ≫ b) (hua : u ≫ a = u' ≫ a) :
    u = u' := by
  have hpmap : p.map u = p.map u' := by
    refine (cancel_mono (eqToHom hw)).mp (Limits.pullback.hom_ext ?_ ?_)
    · simp [← hb, ← Functor.map_comp, hub]
    · simp [← ha, ← Functor.map_comp, hua]
  exact eq_of_map_eq_of_comp_eq p a hpmap hua

/-- The lift `u` produced by `exists_lift_of_commSq` also factors `f'` through `b`, by
uniqueness in the universal property of the strongly cartesian morphism `φ`. -/
private lemma lift_comp_eq_of_isStronglyCartesian
    (p : 𝒮 ⥤ 𝒞) {x y z : 𝒮} (φ : x ⟶ y) (g : z ⟶ y)
    [Functor.IsStronglyCartesian p (p.map φ) φ]
    [Limits.HasPullback (p.map φ) (p.map g)]
    (w : 𝒮) (a : w ⟶ z) (b : w ⟶ x)
    (hw : p.obj w = Limits.pullback (p.map φ) (p.map g))
    (hb : p.map b = eqToHom hw ≫ Limits.pullback.fst (p.map φ) (p.map g))
    (hba : b ≫ φ = a ≫ g)
    [Functor.IsStronglyCartesian p (p.map a) a]
    {t : 𝒮} {f' : t ⟶ x} {k : t ⟶ z} (hfk : f' ≫ φ = k ≫ g)
    {u : t ⟶ w} (hua : u ≫ a = k)
    (hu : p.map u = Limits.pullback.lift (p.map f') (p.map k)
          (by rw [← Functor.map_comp, ← Functor.map_comp, hfk]) ≫ eqToHom hw.symm) :
    u ≫ b = f' := by
  have h_comp : (u ≫ b) ≫ φ = f' ≫ φ := by
    rw [Category.assoc, hba, ← Category.assoc, hua, hfk]
  have h_map : p.map (u ≫ b) = p.map f' := by
    simp [p.map_comp, hu, hb]
  exact eq_of_map_eq_of_comp_eq p φ h_map h_comp

/-- Let `φ : x ⟶ y` be strongly cartesian and `a : w ⟶ z` strongly cartesian over the second
projection of `p x ×_{p y} p z`. There is `b : w ⟶ x` over the first projection that makes `w` the
fibre product `x ×_y z`. -/
theorem exists_isLimit_pullbackCone_of_isStronglyCartesian
    (p : 𝒮 ⥤ 𝒞) {x y z : 𝒮} (φ : x ⟶ y) (g : z ⟶ y)
    [Functor.IsStronglyCartesian p (p.map φ) φ]
    [Limits.HasPullback (p.map φ) (p.map g)]
    (w : 𝒮) (a : w ⟶ z)
    (hw : p.obj w = Limits.pullback (p.map φ) (p.map g))
    (ha : p.map a = eqToHom hw ≫ Limits.pullback.snd (p.map φ) (p.map g))
    [Functor.IsStronglyCartesian p (p.map a) a] :
    ∃ (b : w ⟶ x) (hba : b ≫ φ = a ≫ g),
      p.map b = eqToHom hw ≫ Limits.pullback.fst (p.map φ) (p.map g) ∧
      Nonempty (Limits.IsLimit (Limits.PullbackCone.mk b a hba)) := by
  obtain ⟨b, hba, hbmap⟩ := exists_lift_of_pullbackFst p φ g w a hw ha
  choose u hua hu using fun s : Limits.PullbackCone φ g ↦
    exists_lift_of_commSq p φ g w a hw ha s.fst s.snd s.condition
  refine ⟨b, hba, hbmap, ⟨Limits.PullbackCone.IsLimit.mk hba u ?_ hua ?_⟩⟩
  · exact fun s ↦ lift_comp_eq_of_isStronglyCartesian p φ g w a b hw hbmap hba
      s.condition (hua s) (hu s)
  · intro s m hmb hma
    refine eq_of_comp_eq_of_isStronglyCartesian p φ g w a b hw ha hbmap ?_ (by rw [hma, hua])
    rw [hmb]
    exact (lift_comp_eq_of_isStronglyCartesian p φ g w a b hw hbmap hba
      s.condition (hua s) (hu s)).symm

end CategoryTheory
