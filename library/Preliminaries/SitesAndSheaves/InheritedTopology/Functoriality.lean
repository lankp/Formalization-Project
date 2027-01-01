/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/InheritedTopology/Functoriality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.Stacks.Sites.Stack.InheritedSite

/-!
# Morphisms of fibred categories and inherited topologies

Let `J` be a topology on a category `𝒞` with fibre products and `F : 𝒳 ⥤ 𝒴` a morphism of fibred
categories over `𝒞`.

## Main results

* `CategoryTheory.Functor.IsFibredOneMorphism.preservesLimit_cospan_of_isStronglyCartesian`: `F`
  preserves the fibre products with a strongly cartesian morphism.
* `CategoryTheory.Functor.IsFibredOneMorphism.isContinuous_and_isCocontinuous_inheritedTopology`:
  `F` is continuous and cocontinuous for the topologies inherited from `𝒞`.

## References

* [Stacks Project, Tag 02XP](https://stacks.math.columbia.edu/tag/02XP)
* [Stacks Project, Tag 06NV](https://stacks.math.columbia.edu/tag/06NV)
* [Stacks Project, Tag 06NW](https://stacks.math.columbia.edu/tag/06NW)
-/

@[expose] public section

open CategoryTheory Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒴 : Type u₃} [Category.{v₃} 𝒴]

/-- If `φ : a ⟶ b` is over `f : R ⟶ r(b)`, then `r(φ)` is the identification of `r(a)` with `R`
followed by `f`. -/
lemma map_eq_eqToHom_comp_of_isHomLift (r : 𝒳 ⥤ 𝒞) {R : 𝒞} {a b : 𝒳}
    (f : R ⟶ r.obj b) (φ : a ⟶ b) [r.IsHomLift f φ] :
    r.map φ = eqToHom (IsHomLift.domain_eq r f φ) ≫ f := by
  simpa using IsHomLift.fac' r f φ

/-- If `φ` is over `f` and its image is in a presieve, then `f` is in the sieve that the presieve
generates. -/
lemma mem_generate_arrows_of_isHomLift (r : 𝒳 ⥤ 𝒞) {R : 𝒞} {a b : 𝒳}
    (f : R ⟶ r.obj b) (φ : a ⟶ b) [r.IsHomLift f φ] {T : Presieve (r.obj b)}
    (hT : T (r.map φ)) : (Sieve.generate T).arrows f :=
  ⟨r.obj a, eqToHom (IsHomLift.domain_eq r f φ).symm, r.map φ, hT, by
    rw [map_eq_eqToHom_comp_of_isHomLift r f φ]; simp⟩

/-- If the image of `χ` factors through the image of a strongly cartesian morphism `ψ`, then `χ`
factors through `ψ`. -/
lemma exists_comp_eq_of_isStronglyCartesian (r : 𝒴 ⥤ 𝒞) {c d e : 𝒴} (ψ : c ⟶ d)
    [r.IsStronglyCartesian (r.map ψ) ψ] (χ : e ⟶ d) (α : r.obj e ⟶ r.obj c)
    (hα : r.map χ = α ≫ r.map ψ) : ∃ θ : e ⟶ c, θ ≫ ψ = χ := by
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    IsStronglyCartesian.universal_property r (r.map ψ) ψ α (r.map χ) hα χ
  exact ⟨θ, hθ⟩

/-- Two morphisms with the same image and the same composite with a strongly cartesian morphism are
equal. -/
private lemma eq_of_comp_eq_of_isStronglyCartesian (r : 𝒴 ⥤ 𝒞) {c d e : 𝒴} (ψ : c ⟶ d)
    [r.IsStronglyCartesian (r.map ψ) ψ] {m m' : e ⟶ c} (hm : r.map m = r.map m')
    (h : m ≫ ψ = m' ≫ ψ) : m = m' := by
  have : r.IsHomLift (r.map m') m := by
    rw [← hm]
    infer_instance
  exact IsStronglyCartesian.ext r (r.map ψ) ψ (r.map m') h

/-- A commutative square with two parallel strongly cartesian sides is cartesian if its image is
cartesian. -/
private lemma isPullback_of_isPullback_map (r : 𝒴 ⥤ 𝒞) {W X Y Z : 𝒴}
    (a : W ⟶ Y) (b : W ⟶ Z) (f : Y ⟶ X) (g : Z ⟶ X)
    [r.IsStronglyCartesian (r.map f) f] [r.IsStronglyCartesian (r.map b) b]
    (hab : a ≫ f = b ≫ g)
    (hbase : IsPullback (r.map a) (r.map b) (r.map f) (r.map g)) :
    IsPullback a b f g := by
  have key : ∀ s : PullbackCone f g, ∃ t : s.pt ⟶ W, t ≫ a = s.fst ∧ t ≫ b = s.snd ∧
      ∀ m : s.pt ⟶ W, m ≫ a = s.fst → m ≫ b = s.snd → m = t := by
    intro s
    have hcond : r.map s.fst ≫ r.map f = r.map s.snd ≫ r.map g := by
      rw [← r.map_comp, ← r.map_comp, s.condition]
    obtain ⟨α, hα₁, hα₂⟩ : ∃ α : r.obj s.pt ⟶ r.obj W,
        α ≫ r.map a = r.map s.fst ∧ α ≫ r.map b = r.map s.snd :=
      ⟨hbase.lift _ _ hcond, hbase.lift_fst _ _ hcond, hbase.lift_snd _ _ hcond⟩
    obtain ⟨t, ⟨htα, htb⟩, -⟩ :=
      IsStronglyCartesian.universal_property r (r.map b) b α (r.map s.snd) hα₂.symm s.snd
    have htmap : r.map t = α := (IsHomLift.eq_of_isHomLift r α t).symm
    have hta : t ≫ a = s.fst :=
      eq_of_comp_eq_of_isStronglyCartesian r f (by rw [r.map_comp, htmap, hα₁])
        (by rw [Category.assoc, hab, ← Category.assoc, htb, s.condition])
    refine ⟨t, hta, htb, fun m hm₁ hm₂ ↦ eq_of_comp_eq_of_isStronglyCartesian r b ?_
      (by rw [hm₂, htb])⟩
    rw [htmap]
    exact hbase.hom_ext (by rw [← r.map_comp, hm₁, hα₁]) (by rw [← r.map_comp, hm₂, hα₂])
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk hab (fun s ↦ (key s).choose)
    (fun s ↦ (key s).choose_spec.1) (fun s ↦ (key s).choose_spec.2.1)
    (fun s m h₁ h₂ ↦ (key s).choose_spec.2.2 m h₁ h₂))

/-- Let `F` be a functor over a category `𝒞` with fibre products from a fibred category `𝒳`, that
preserves strongly cartesian morphisms. Then `F` preserves the fibre product of a strongly
cartesian morphism with any morphism. -/
theorem IsFibredOneMorphism.preservesLimit_cospan_of_isStronglyCartesian
    [HasPullbacks 𝒞] {q : 𝒴 ⥤ 𝒞} {F : 𝒳 ⥤ 𝒴} [(F ⋙ q).IsFibered]
    (hcart : ∀ {R T : 𝒞} (f : R ⟶ T) {a b : 𝒳} (φ : a ⟶ b),
      (F ⋙ q).IsStronglyCartesian f φ → q.IsStronglyCartesian f (F.map φ))
    {x y z : 𝒳} (f : y ⟶ x) (g : z ⟶ x)
    (hf : (F ⋙ q).IsStronglyCartesian ((F ⋙ q).map f) f) :
    PreservesLimit (cospan f g) F := by
  have : HasPullback f g := IsFibered.hasPullback_of_isStronglyCartesian (F ⋙ q) f g
  have hsnd : (F ⋙ q).IsStronglyCartesian
      ((F ⋙ q).map (pullback.snd f g)) (pullback.snd f g) :=
    IsFibered.snd_isStronglyCartesian (F ⋙ q) f g
  have hbase := IsFibered.map_isPullback_of_isStronglyCartesian (F ⋙ q) f g
  have h1 : q.IsStronglyCartesian (q.map (F.map f)) (F.map f) := hcart _ f hf
  have h2 : q.IsStronglyCartesian
      (q.map (F.map (pullback.snd f g))) (F.map (pullback.snd f g)) := hcart _ _ hsnd
  have hmapped : IsPullback (F.map (pullback.fst f g)) (F.map (pullback.snd f g))
      (F.map f) (F.map g) :=
    isPullback_of_isPullback_map q _ _ _ _
      (by rw [← F.map_comp, ← F.map_comp, pullback.condition]) hbase
  exact preservesLimit_of_preserves_limit_cone (pullbackIsPullback f g)
    ((isLimitMapConePullbackConeEquiv F pullback.condition).symm hmapped.isLimit)

/-- A functor `F` over `𝒞` that preserves strongly cartesian morphisms is continuous for the
topologies inherited from `𝒞`. -/
private lemma isContinuous_inheritedTopology_of_hasPullbacks
    [HasPullbacks 𝒞] (J : GrothendieckTopology 𝒞) {q : 𝒴 ⥤ 𝒞} {F : 𝒳 ⥤ 𝒴} [(F ⋙ q).IsFibered]
    [q.IsFibered] (hcart : ∀ {R T : 𝒞} (f : R ⟶ T) {a b : 𝒳} (φ : a ⟶ b),
      (F ⋙ q).IsStronglyCartesian f φ → q.IsStronglyCartesian f (F.map φ)) :
    F.IsContinuous ((F ⋙ q).inheritedTopology J) (q.inheritedTopology J) := by
  have hle : (F ⋙ q).inheritedPrecoverage J.toPrecoverage ≤
      (q.inheritedPrecoverage J.toPrecoverage).comap F := by
    intro x R hR
    rw [Precoverage.mem_comap_iff]
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨hg⟩
      exact hcart _ _ (hR.1 _ hg)
    · obtain ⟨ι, Y, v, rfl⟩ := R.exists_eq_ofArrows
      simpa using hR.2
  have hpres : ((F ⋙ q).inheritedPrecoverage J.toPrecoverage).PullbacksPreservedBy F := by
    constructor
    intro x R hR
    constructor
    intro _ _ f g hf hg
    exact IsFibredOneMorphism.preservesLimit_cospan_of_isStronglyCartesian hcart f g (hR.1 f hf)
  exact F.isContinuous_toGrothendieck_of_pullbacksPreservedBy _ _ hle

/-- A family of strongly cartesian morphisms over the images of a family of the inherited topology
is a family of the inherited topology. -/
private lemma ofArrows_mem_inheritedPrecoverage (J : GrothendieckTopology 𝒞) {p : 𝒳 ⥤ 𝒞} {x : 𝒳}
    {ι : Type*} {R : ι → 𝒞} (g : ∀ i, R i ⟶ p.obj x) (hg : Presieve.ofArrows R g ∈
      J.toPrecoverage (p.obj x)) {W : ι → 𝒳} (u : ∀ i, W i ⟶ x)
    (hu : ∀ i, p.IsStronglyCartesian (g i) (u i)) :
    Presieve.ofArrows W u ∈ p.inheritedPrecoverage J.toPrecoverage x := by
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨i⟩
    have := hu i
    exact IsStronglyCartesian.isStronglyCartesian_map p (u i) (g i)
  · rw [Presieve.map_ofArrows, GrothendieckTopology.mem_toPrecoverage_iff]
    rw [GrothendieckTopology.mem_toPrecoverage_iff] at hg
    refine J.superset_covering ?_ hg
    rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro i
    have := hu i
    exact mem_generate_arrows_of_isHomLift p (g i) (u i) (Presieve.ofArrows.mk i)

/-- A functor `F` over `𝒞` that preserves strongly cartesian morphisms is cocontinuous for the
topologies inherited from `𝒞`. -/
private lemma isCocontinuous_inheritedTopology_of_isFibered [HasPullbacks 𝒞]
    (J : GrothendieckTopology 𝒞) {q : 𝒴 ⥤ 𝒞} {F : 𝒳 ⥤ 𝒴} [(F ⋙ q).IsFibered] [q.IsFibered] :
    F.IsCocontinuous ((F ⋙ q).inheritedTopology J) (q.inheritedTopology J) := by
  constructor
  intro x S hS
  have hS' : S ∈ (q.inheritedPrecoverage J.toPrecoverage).toGrothendieck (F.obj x) := hS
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS'
  obtain ⟨R, hR, hRS⟩ := hS'
  obtain ⟨ι, Y, v, rfl⟩ := R.exists_eq_ofArrows
  choose W u hu using fun i ↦ IsFibered.exists_isStronglyCartesian (F ⋙ q) (Y := x) (q.map (v i))
  have hv := hR.2
  rw [Presieve.map_ofArrows] at hv
  have hmem := ofArrows_mem_inheritedPrecoverage J (p := F ⋙ q) (fun i ↦ q.map (v i)) hv u hu
  rw [inheritedTopology_eq]
  refine GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck hmem)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  have := hu i
  have : q.IsStronglyCartesian (q.map (v i)) (v i) := hR.1 (v i) (Presieve.ofArrows.mk i)
  obtain ⟨θ, hθ⟩ := exists_comp_eq_of_isStronglyCartesian q (v i) (F.map (u i)) _
    (map_eq_eqToHom_comp_of_isHomLift (F ⋙ q) (q.map (v i)) (u i))
  exact (hθ ▸ S.downward_closed (hRS _ _ (Presieve.ofArrows.mk i)) θ : S.arrows (F.map (u i)))

/-- Let `F` be a morphism of fibred categories over a category `𝒞` with fibre products. Then `F`
is continuous and cocontinuous for the topologies inherited from a topology on `𝒞`. -/
@[stacks 06NW "continuity and cocontinuity, over a category with fibre products"]
theorem IsFibredOneMorphism.isContinuous_and_isCocontinuous_inheritedTopology
    [HasPullbacks 𝒞] (J : GrothendieckTopology 𝒞) {p : 𝒳 ⥤ 𝒞} {q : 𝒴 ⥤ 𝒞} {F : 𝒳 ⥤ 𝒴}
    [p.IsFibered] [q.IsFibered] (hF : p.IsFibredOneMorphism q F) :
    F.IsContinuous (p.inheritedTopology J) (q.inheritedTopology J) ∧
      F.IsCocontinuous (p.inheritedTopology J) (q.inheritedTopology J) := by
  obtain ⟨rfl, hcart⟩ := hF
  exact ⟨isContinuous_inheritedTopology_of_hasPullbacks J hcart,
    isCocontinuous_inheritedTopology_of_isFibered J⟩

end CategoryTheory.Functor
