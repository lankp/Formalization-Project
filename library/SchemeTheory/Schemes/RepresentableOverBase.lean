/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.Tags.StacksAttribute

/-!
# Representability of sheaves on schemes over a base

A Zariski sheaf on the schemes over `S` that is covered by representable open subfunctors is
representable. Mathlib has this for sheaves on all schemes; a sheaf `P` on schemes over `S` is
compared with the sheaf on all schemes whose sections over `T` are the pairs of a morphism
`f : T ⟶ S` and a section of `P` over `T`, seen as a scheme over `S` by `f`.

## Main definitions

* `AlgebraicGeometry.Scheme.totalPresheaf`: this presheaf of pairs.

## Main results

* `AlgebraicGeometry.Scheme.isRepresentable_of_isOpenImmersion_presheaf`: the criterion.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (P : (Over S)ᵒᵖ ⥤ Type u)

/-- The base change of a pair along `a`, over a base morphism `g` that is equal to `a ≫ f`. -/
private theorem mk_map_homMk {T T' : Scheme.{u}} (a : T' ⟶ T) {f : T ⟶ S}
    (s : P.obj (op (Over.mk f))) {g : T' ⟶ S} (h : a ≫ f = g) :
    (⟨a ≫ f, P.map (Over.homMk a rfl : Over.mk (a ≫ f) ⟶ Over.mk f).op s⟩ :
      Σ g : T' ⟶ S, P.obj (op (Over.mk g))) =
      ⟨g, P.map (Over.homMk a h : Over.mk g ⟶ Over.mk f).op s⟩ := by
  subst h
  rfl

/-- The presheaf on all schemes whose sections over `T` are the pairs of a morphism `f : T ⟶ S` and
a section of `P` over `T`, seen as a scheme over `S` by `f`. -/
def totalPresheaf : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := Σ f : T.unop ⟶ S, P.obj (op (Over.mk f))
  map a := ↾fun x ↦
    ⟨a.unop ≫ x.1, P.map (Over.homMk a.unop rfl : Over.mk (a.unop ≫ x.1) ⟶ Over.mk x.1).op x.2⟩
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    refine (mk_map_homMk P (𝟙 T.unop) x.2 (Category.id_comp x.1)).trans ?_
    exact congrArg (Sigma.mk x.1) (P.map_id_apply _ _)
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro x
    refine (mk_map_homMk P (b.unop ≫ a.unop) x.2 (Category.assoc _ _ _)).trans ?_
    exact congrArg (Sigma.mk _) (P.map_comp_apply
      (Over.homMk a.unop rfl : Over.mk (a.unop ≫ x.1) ⟶ Over.mk x.1).op
      (Over.homMk b.unop rfl : Over.mk (b.unop ≫ a.unop ≫ x.1) ⟶ Over.mk (a.unop ≫ x.1)).op x.2)

variable {P}

/-- The pair of the structure morphism of a scheme `T` over `S` and a section of `P` over `T`. -/
abbrev totalMk {T : Over S} (s : P.obj (op T)) : (totalPresheaf P).obj (op T.left) :=
  ⟨T.hom, s⟩

/-- A section of `P` over `T` is determined by its pair. -/
theorem totalMk_injective {T : Over S} : Function.Injective (totalMk (P := P) (T := T)) :=
  fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2

/-- The base change of a pair along the underlying morphism of a morphism over `S`. -/
theorem totalPresheaf_map_left {T' T : Over S} (a : T' ⟶ T) (s : P.obj (op T)) :
    (totalPresheaf P).map a.left.op (totalMk s) = totalMk (P.map a.op s) :=
  mk_map_homMk P a.left s (Over.w a)

/-- The base change of a pair along `a` is another pair if and only if `a` is a morphism over `S`
that carries the one section to the other. -/
theorem totalPresheaf_map_eq_iff {T' T : Scheme.{u}} (a : T' ⟶ T) {f : T ⟶ S}
    (s : P.obj (op (Over.mk f))) {g : T' ⟶ S} (s' : P.obj (op (Over.mk g))) :
    (totalPresheaf P).map a.op (totalMk s) = totalMk s' ↔
      ∃ h : a ≫ f = g, P.map (Over.homMk a h : Over.mk g ⟶ Over.mk f).op s = s' := by
  refine ⟨fun h ↦ ?_, fun ⟨h, hs⟩ ↦ (mk_map_homMk P a s h).trans (congrArg totalMk hs)⟩
  obtain rfl : a ≫ f = g := congrArg Sigma.fst h
  exact ⟨rfl, totalMk_injective h⟩

/-- The presheaf of pairs of a Zariski sheaf is a Zariski sheaf. -/
theorem isSheaf_totalPresheaf (hP : Presieve.IsSheaf (zariskiTopology.over S) P) :
    Presieve.IsSheaf zariskiTopology (totalPresheaf P) := by
  intro X R hR x hx
  have hS : Presieve.IsSheaf zariskiTopology (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨f, hf, hf'⟩ := hS R hR (fun T a ha ↦ (x a ha).1)
    fun T₁ T₂ T g₁ g₂ a₁ a₂ h₁ h₂ e ↦ congrArg Sigma.fst (hx g₁ g₂ h₁ h₂ e)
  replace hf : ∀ {T} (a : T ⟶ X) (ha : R a), a ≫ f = (x a ha).1 := fun a ha ↦ hf a ha
  have hs (T : Over S) (a : T ⟶ Over.mk f) (ha : R a.left) :
      ∃ s : P.obj (op T), x a.left ha = totalMk s := by
    have e : (x a.left ha).1 = T.hom := (hf a.left ha).symm.trans (Over.w a)
    generalize x a.left ha = y at e
    obtain ⟨g, s⟩ := y
    obtain rfl : g = T.hom := e
    exact ⟨s, rfl⟩
  choose s hs using hs
  let R' : Sieve (Over.mk f) := (Sieve.overEquiv (Over.mk f)).symm R
  have hR' {T : Over S} (a : T ⟶ Over.mk f) : R' a ↔ R a.left := Sieve.overEquiv_symm_iff R a
  obtain ⟨z, hz, hz'⟩ := hP R' (zariskiTopology.overEquiv_symm_mem_over _ _ hR)
    (fun T a ha ↦ s T a ((hR' a).1 ha)) fun T₁ T₂ T g₁ g₂ a₁ a₂ h₁ h₂ e ↦ by
      have h := hx g₁.left g₂.left ((hR' a₁).1 h₁) ((hR' a₂).1 h₂) (congrArg CommaMorphism.left e)
      rw [hs, hs, totalPresheaf_map_left, totalPresheaf_map_left] at h
      exact totalMk_injective h
  refine ⟨totalMk (T := Over.mk f) z, fun T a ha ↦ ?_, ?_⟩
  · let a' : Over.mk (a ≫ f) ⟶ Over.mk f := Over.homMk a rfl
    exact (congrArg totalMk (hz a' ((hR' a').2 ha))).trans (hs _ a' ha).symm
  · rintro ⟨f', z'⟩ h
    obtain rfl : f' = f := hf' f' fun T a ha ↦ congrArg Sigma.fst (h a ha)
    refine congrArg (Sigma.mk f') (hz' z' fun T a ha ↦ totalMk_injective ?_)
    exact (totalPresheaf_map_left (T := Over.mk f') a z').symm.trans
      ((h a.left ((hR' a).1 ha)).trans (hs T a _))

/-- The morphism to the presheaf of pairs of `P` that a morphism `yoneda.obj Y ⟶ P` induces. -/
def yonedaToTotalPresheaf {Y : Over S} (φ : yoneda.obj Y ⟶ P) :
    yoneda.obj Y.left ⟶ totalPresheaf P :=
  yonedaEquiv.symm (totalMk (yonedaEquiv φ))

/-- The value of `yonedaToTotalPresheaf φ` at a morphism over `S` is the value of `φ`. -/
theorem yonedaToTotalPresheaf_app_left {Y T : Over S} (φ : yoneda.obj Y ⟶ P) (a : T ⟶ Y) :
    (yonedaToTotalPresheaf φ).app (op T.left) a.left = totalMk (φ.app (op T) a) := by
  refine (yonedaEquiv_symm_app_apply _ _ _).trans ((totalPresheaf_map_left a _).trans ?_)
  exact congrArg totalMk ((NatTrans.naturality_apply φ a.op (𝟙 Y)).symm.trans
    (congrArg _ (Category.comp_id a)))

/-- Points of `Y` and of `T` over `S` have the same image in the total presheaf if and only if they
have the same image in `P`. -/
private theorem yonedaToTotalPresheaf_app_eq_iff {Y : Over S} (φ : yoneda.obj Y ⟶ P)
    {T : Scheme.{u}} {t : T ⟶ S} (x : P.obj (op (Over.mk t))) {W : Over S} (α : W ⟶ Y)
    (β : W ⟶ Over.mk t) :
    (yonedaToTotalPresheaf φ).app (op W.left) α.left =
        (yonedaEquiv.symm (totalMk (T := Over.mk t) x)).app (op W.left) β.left ↔
      φ.app (op W) α = (yonedaEquiv.symm x : yoneda.obj (Over.mk t) ⟶ P).app (op W) β := by
  have h : (yonedaEquiv.symm (totalMk (T := Over.mk t) x)).app (op W.left) β.left =
      totalMk ((yonedaEquiv.symm x : yoneda.obj (Over.mk t) ⟶ P).app (op W) β) :=
    (yonedaEquiv_symm_app_apply _ _ _).trans ((totalPresheaf_map_left β x).trans
      (congrArg totalMk (yonedaEquiv_symm_app_apply x (op W) β).symm))
  rw [yonedaToTotalPresheaf_app_left, h]
  exact totalMk_injective.eq_iff

/-- If `φ : yoneda.obj Y ⟶ P` is relatively representable by open immersions over `S`, then the
induced morphism to the presheaf of pairs is relatively representable by open immersions. -/
theorem isOpenImmersion_presheaf_yonedaToTotalPresheaf {Y : Over S} (φ : yoneda.obj Y ⟶ P)
    (hφ : (IsOpenImmersion.over (X := S)).presheaf φ) :
    IsOpenImmersion.presheaf (yonedaToTotalPresheaf φ) := by
  refine MorphismProperty.relative.of_exists fun T g ↦ ?_
  obtain ⟨⟨t, x⟩, rfl⟩ := yonedaEquiv.symm.surjective g
  obtain ⟨Z, p, q, hpq⟩ := hφ.rep (yonedaEquiv.symm x : yoneda.obj (Over.mk t) ⟶ P)
  obtain ⟨q, rfl⟩ := yoneda.map_surjective q
  have hp : IsOpenImmersion p.left := hφ.property _ _ _ hpq
  refine ⟨Z.left, yoneda.map q.left, p.left, ?_, hp⟩
  have hw : yoneda.map q.left ≫ yonedaToTotalPresheaf φ =
      yoneda.map p.left ≫ yonedaEquiv.symm (totalMk (T := Over.mk t) x) := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    refine (yonedaToTotalPresheaf_app_eq_iff φ x q p).2 ?_
    have h := congrArg yonedaEquiv hpq.w
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at h
  refine IsPullback.of_forall_isPullback_app fun W ↦ (Types.isPullback_iff _ _ _ _).mpr
    ⟨NatTrans.congr_app hw W, fun _ _ ⟨_, h⟩ ↦ (cancel_mono p.left).mp h, ?_⟩
  intro (α : W.unop ⟶ Y.left) (β : W.unop ⟶ T) h
  have hb : β ≫ t = α ≫ Y.hom := by
    have h₁ := congrArg Sigma.fst (yonedaEquiv_symm_app_apply
      (totalMk (yonedaEquiv φ)) W α)
    have h₂ := congrArg Sigma.fst (yonedaEquiv_symm_app_apply
      (totalMk (T := Over.mk t) x) W β)
    exact h₂.symm.trans ((congrArg Sigma.fst h).symm.trans h₁)
  obtain ⟨c, hc, hc'⟩ := ((Types.isPullback_iff _ _ _ _).mp
    (hpq.map ((CategoryTheory.evaluation _ _).obj (op (Over.mk (α ≫ Y.hom)))))).2.2
    (Over.homMk α rfl) (Over.homMk β hb) ((yonedaToTotalPresheaf_app_eq_iff φ x _ _).1 h)
  exact ⟨c.left, congrArg CommaMorphism.left hc, congrArg CommaMorphism.left hc'⟩

/-- If every point of a scheme with a section of `P` lies in the image of a scheme over which the
section comes from one of the `φ i`, then these morphisms cover the presheaf of pairs. -/
theorem isLocallySurjective_sigmaDesc_yonedaToTotalPresheaf {ι : Type u} {Y : ι → Over S}
    (φ : ∀ i, yoneda.obj (Y i) ⟶ P) (hφ : ∀ i, (IsOpenImmersion.over (X := S)).presheaf (φ i))
    (hcov : ∀ (T : Over S) (x : P.obj (op T)) (t : T.left), ∃ (i : ι) (Z : Over S) (a : Z ⟶ T)
      (z : Z ⟶ Y i), t ∈ Set.range a.left ∧ (φ i).app (op Z) z = P.map a.op x) :
    Presheaf.IsLocallySurjective zariskiTopology
      (Sigma.desc fun i ↦ yonedaToTotalPresheaf (φ i)) := by
  constructor
  rintro T ⟨f, x⟩
  have h (t : T) : ∃ (i : ι) (V : Over S) (p : V ⟶ Over.mk f) (q : V ⟶ Y i),
      IsOpenImmersion p.left ∧ t ∈ Set.range p.left ∧ (φ i).app (op V) q = P.map p.op x := by
    obtain ⟨i, Z, a, z, ht, hz⟩ := hcov (Over.mk f) x t
    obtain ⟨V, p, q, hpq⟩ := (hφ i).rep (yonedaEquiv.symm x : yoneda.obj (Over.mk f) ⟶ P)
    obtain ⟨q, rfl⟩ := yoneda.map_surjective q
    have hZ := ((Types.isPullback_iff _ _ _ _).mp
      (hpq.map ((CategoryTheory.evaluation _ _).obj (op Z)))).2.2 z a
        (hz.trans (yonedaEquiv_symm_app_apply x (op Z) a).symm)
    obtain ⟨c, -, rfl⟩ := hZ
    refine ⟨i, V, p, q, (hφ i).property _ _ _ hpq, ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := ht
      exact ⟨c.left y, rfl⟩
    · have e := congrArg yonedaEquiv hpq.w
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map] at e
      exact e.trans (yonedaEquiv_symm_app_apply x (op V) p)
  choose i V p q hp ht hq using h
  let 𝒰 : T.OpenCover := Cover.mkOfCovers T (fun t ↦ (V t).left) (fun t ↦ (p t).left)
    (fun t ↦ ⟨t, ht t⟩) hp
  have key (t : T) : Presheaf.imageSieve (Sigma.desc fun i ↦ yonedaToTotalPresheaf (φ i))
      (totalMk (T := Over.mk f) x) (p t).left := by
    refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (Y i).left) (i t)).app _ (q t).left, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_comp_desc]
    exact (yonedaToTotalPresheaf_app_left (φ (i t)) (q t)).trans
      ((congrArg totalMk (hq t)).trans (totalPresheaf_map_left (p t) x).symm)
  refine zariskiTopology.superset_covering ?_ 𝒰.mem_grothendieckTopology
  rintro W g ⟨_, h, _, ⟨t⟩, rfl⟩
  exact Sieve.downward_closed _ (key t) h

/-- If the presheaf of pairs of `P` is representable, then so is `P`. -/
theorem isRepresentable_of_totalPresheaf [(totalPresheaf P).IsRepresentable] :
    P.IsRepresentable := by
  obtain ⟨X, ⟨r⟩⟩ := Functor.IsRepresentable.has_representation (F := totalPresheaf P)
  obtain ⟨⟨f, u⟩, hu⟩ : ∃ y, r.homEquiv (𝟙 X) = y := ⟨_, rfl⟩
  have hr {T : Scheme.{u}} (a : T ⟶ X) : r.homEquiv a =
      (totalPresheaf P).map a.op (totalMk (T := Over.mk f) u) :=
    (congrArg r.homEquiv (Category.comp_id a)).symm.trans
      ((r.homEquiv_comp a (𝟙 X)).trans (congrArg _ hu))
  refine Functor.IsRepresentable.iff_exists_isRepresentedBy.mpr
    ⟨Over.mk f, u, ⟨fun {T} ↦ ⟨fun a b h ↦ ?_, fun s ↦ ?_⟩⟩⟩
  · refine Over.OverMorphism.ext (r.homEquiv.injective ?_)
    rw [hr, hr]
    exact (totalPresheaf_map_left a u).trans ((congrArg totalMk h).trans
      (totalPresheaf_map_left b u).symm)
  · have h := (hr (r.homEquiv.symm (totalMk s))).symm.trans (r.homEquiv.apply_symm_apply _)
    obtain ⟨h, hs⟩ := (totalPresheaf_map_eq_iff _ _ _).1 h
    exact ⟨Over.homMk _ h, hs⟩

/-- **A Zariski sheaf on schemes over `S` that is covered by representable open subfunctors is
representable.** The morphisms `φ i` are relatively representable by open immersions, and every
point of a scheme with a section of `P` lies in the image of a scheme over which the section comes
from one of them. -/
@[stacks 01JJ "for sheaves on schemes over a base"]
theorem isRepresentable_of_isOpenImmersion_presheaf
    (hP : Presieve.IsSheaf (zariskiTopology.over S) P) {ι : Type u} {Y : ι → Over S}
    (φ : ∀ i, yoneda.obj (Y i) ⟶ P) (hφ : ∀ i, (IsOpenImmersion.over (X := S)).presheaf (φ i))
    (hcov : ∀ (T : Over S) (x : P.obj (op T)) (t : T.left), ∃ (i : ι) (Z : Over S) (a : Z ⟶ T)
      (z : Z ⟶ Y i), t ∈ Set.range a.left ∧ (φ i).app (op Z) z = P.map a.op x) :
    P.IsRepresentable := by
  let F : Sheaf zariskiTopology (Type u) :=
    ⟨totalPresheaf P, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_totalPresheaf hP)⟩
  have := isLocallySurjective_sigmaDesc_yonedaToTotalPresheaf φ hφ hcov
  have : (totalPresheaf P).IsRepresentable :=
    LocalRepresentability.isRepresentable (F := F) (f := fun i ↦ yonedaToTotalPresheaf (φ i))
      fun i ↦ isOpenImmersion_presheaf_yonedaToTotalPresheaf (φ i) (hφ i)
  exact isRepresentable_of_totalPresheaf

end AlgebraicGeometry.Scheme
