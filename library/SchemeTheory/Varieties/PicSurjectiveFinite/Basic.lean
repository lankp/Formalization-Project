/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicSurjectiveFinite/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import SchemeTheory.ConstructionsOfSchemes.RestrictIso
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic

/-!
# Invertible modules along a finite morphism that is an isomorphism off a discrete set

Let `f : X ⟶ Y` be a finite morphism of schemes that is an isomorphism over an open `V` whose
complement is discrete. Then every invertible module `L` on `X` is the pullback of an invertible
module on `Y`.

There is a cover of `Y` by charts over which `L` is trivial, such that two distinct charts meet
inside `V`. The ratios of the generators of `L` descend to a unit cocycle on `Y`, which glues to an
invertible module. Its pullback is `L` for every unit cocycle on `Y` that pulls back to the ratios
of generators.

## Main definitions

* `DCAG.PicFinite.ChartData`: a cover of `Y` by charts that meet inside `V`, with generators of `L`.
* `DCAG.PicFinite.LiftedChartData`: a cover of `Y` with generators of `L` and a unit cocycle that
  pulls back to their ratios.
* `DCAG.PicFinite.LiftedChartData.descend`: the module on `Y` given by the cocycle.
* `DCAG.PicFinite.LiftedChartData.pullbackIso`: the isomorphism of its pullback with `L`.

## Main results

* `DCAG.PicFinite.nonempty_chartData`: chart data exist.
* `DCAG.PicFinite.bijective_app_of_generator_images`: a morphism from an invertible module that has
  generators in its image on an open cover is bijective on sections.
* `DCAG.PicFinite.exists_isInvertible_modulePullback_iso`: every invertible module on `X` is a
  pullback.

## References

* [Stacks Project, Tag 0C0T](https://stacks.math.columbia.edu/tag/0C0T)
* [Stacks Project, Tag 0BUT](https://stacks.math.columbia.edu/tag/0BUT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.SheafOfModules

universe u

namespace DCAG.PicFinite

variable {X Y : Scheme.{u}}

/-- A morphism that is an isomorphism over `V` is an isomorphism on the sections over every open
`W ≤ V`. -/
theorem isIso_app_of_le (f : X ⟶ Y) {V W : Y.Opens} [IsIso (f ∣_ V)] (h : W ≤ V) :
    IsIso (f.app W) := by
  have := RestrictIso.isIso_morphismRestrict_of_le f h ‹_›
  have hW : IsIso (f.app (W.ι ''ᵁ ⊤) ≫
      X.presheaf.map (eqToHom (image_morphismRestrict_preimage f W ⊤)).op) := by
    rw [← morphismRestrict_appTop f W]
    exact inferInstanceAs (IsIso ((f ∣_ W).app ⊤))
  have hW' : IsIso (f.app (W.ι ''ᵁ ⊤)) :=
    IsIso.of_isIso_comp_right _
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f W ⊤)).op)
  rwa [Scheme.Opens.ι_image_top] at hW'

/-! ### Units over opens in `V` -/

/-- For an open `W ≤ V` the homomorphism from the units over `f ⁻¹ᵁ W` to those over `W`, inverse to
`f.app W`. -/
noncomputable def descendUnit (f : X ⟶ Y) {V : Y.Opens}
    [IsIso (f ∣_ V)] {W : Y.Opens}
    (h : W ≤ V) : (Γ(X, f ⁻¹ᵁ W))ˣ →* (Γ(Y, W))ˣ :=
  have := isIso_app_of_le f h
  Units.map (inv (f.app W)).hom

/-- The pullback of `descendUnit f h x` is `x`. -/
theorem map_descendUnit (f : X ⟶ Y) {V : Y.Opens}
    [IsIso (f ∣_ V)] {W : Y.Opens}
    (h : W ≤ V) (x : (Γ(X, f ⁻¹ᵁ W))ˣ) :
    Units.map (f.app W).hom (descendUnit f h x) = x := by
  have := isIso_app_of_le f h
  refine Units.ext ?_
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) x.val) (IsIso.inv_hom_id (f.app W))

/-- The homomorphism `descendUnit` commutes with restriction to a smaller open. -/
theorem descendUnit_naturality (f : X ⟶ Y) {V : Y.Opens}
    [IsIso (f ∣_ V)] {A B : Y.Opens}
    (hA : A ≤ V) (h : B ≤ A) (x : (Γ(X, f ⁻¹ᵁ A))ˣ) :
    descendUnit f (h.trans hA)
        (Units.map (X.presheaf.map ((Opens.map f.base).map (homOfLE h)).op).hom x) =
      Units.map (Y.presheaf.map (homOfLE h).op).hom (descendUnit f hA x) := by
  have i1 := isIso_app_of_le f hA
  have i2 := isIso_app_of_le f (h.trans hA)
  have nat : Y.presheaf.map (homOfLE h).op ≫ f.app B =
      f.app A ≫ X.presheaf.map ((Opens.map f.base).map (homOfLE h)).op :=
    f.naturality (homOfLE h).op
  have key : X.presheaf.map ((Opens.map f.base).map (homOfLE h)).op ≫ inv (f.app B) =
      inv (f.app A) ≫ Y.presheaf.map (homOfLE h).op := by
    rw [IsIso.comp_inv_eq, Category.assoc, nat, IsIso.inv_hom_id_assoc]
  exact Units.ext (congrArg (fun q ↦ (CommRingCat.Hom.hom q) x.val) key)

/-! ### Charts that meet inside `V` -/

/-- If the complement of `V` is discrete, then every point `t` outside `V` has an open neighbourhood
that meets the complement in `t` only. -/
theorem exists_isolating_open (V : Y.Opens) [DiscreteTopology (Vᶜ : Set Y)] {t : Y}
    (ht : t ∉ V) : ∃ O : Y.Opens, t ∈ O ∧ ∀ z ∈ O, z ≠ t → z ∈ V := by
  obtain ⟨O, hO, hOt⟩ := discreteTopology_subtype_iff'.mp ‹DiscreteTopology (Vᶜ : Set Y)› t ht
  exact ⟨⟨O, hO⟩, (hOt.ge rfl).1, fun z hz hzt ↦ by_contra fun hzV ↦ hzt (hOt.le ⟨hz, hzV⟩)⟩

/-- Let `L` be trivial over the preimage of a neighbourhood of every point of `Y`, and let the
complement of `V` be discrete. Then every point `y` has such a neighbourhood that meets the
complement of `V` in `y` at most. -/
theorem exists_separated_chart_of_hasTrivializingTargetCover (f : X ⟶ Y) (V : Y.Opens)
    [DiscreteTopology (Vᶜ : Set Y)] (L : X.Modules)
    (hL : DCAG.Divisors.HasTrivializingTargetCover f L) (y : Y) :
    ∃ W : Y.Opens, y ∈ W ∧ (∀ z ∈ W, z ≠ y → z ∈ V) ∧
      Nonempty (L.restrict (f ⁻¹ᵁ W).ι ≅
        _root_.SheafOfModules.unit (f ⁻¹ᵁ W).toScheme.ringCatSheaf) := by
  obtain ⟨W₀, hyW₀, e₀⟩ := hL y
  obtain ⟨O, hyO, hOsep⟩ : ∃ O : Y.Opens, y ∈ O ∧ ∀ z ∈ O, z ≠ y → z ∈ V := by
    by_cases hyV : y ∈ V
    · exact ⟨V, hyV, fun z hz _ ↦ hz⟩
    · exact exists_isolating_open V hyV
  exact ⟨W₀ ⊓ O, ⟨hyW₀, hyO⟩, fun z hz hzy ↦ hOsep z hz.2 hzy,
    ⟨restrictIsoUnitOfLE L (P := f ⁻¹ᵁ (W₀ ⊓ O)) (A := f ⁻¹ᵁ W₀) (fun _ hx ↦ hx.1) e₀.some⟩⟩

/-- A cover of `Y` by a chart around each point such that two distinct charts meet inside `V`, with
a generator of `L` over the preimage of each chart. -/
structure ChartData (f : X ⟶ Y) (V : Y.Opens) (L : X.Modules) where
  /-- The chart around a point of `Y`. -/
  chart : Y → Y.Opens
  /-- Each chart contains its point. -/
  mem_chart : ∀ y, y ∈ chart y
  /-- Two distinct charts meet only inside `V`. -/
  inf_chart_le : ∀ y z, y ≠ z → chart y ⊓ chart z ≤ V
  /-- A generator of `L` over the preimage of each chart. -/
  generator : ∀ y, GeneratorSections X.toRingedSpace L (f ⁻¹ᵁ chart y)

/-- Chart data exist if `L` is trivial over the preimage of a neighbourhood of every point of `Y`.
-/
theorem nonempty_chartData_of_hasTrivializingTargetCover (f : X ⟶ Y) (V : Y.Opens)
    [DiscreteTopology (Vᶜ : Set Y)] (L : X.Modules)
    (hL : DCAG.Divisors.HasTrivializingTargetCover f L) :
    Nonempty (ChartData f V L) := by
  choose W hmem hsep htriv using exists_separated_chart_of_hasTrivializingTargetCover f V L hL
  refine ⟨⟨W, hmem, ?_, fun y ↦ DCAG.Divisors.normChartSourceGenerator f L ⟨W y, htriv y⟩⟩⟩
  intro y z hyz p hp
  rcases eq_or_ne p y with rfl | hpy
  · exact hsep z p hp.2 fun hc ↦ hyz (hc ▸ rfl)
  · exact hsep y p hp.1 hpy

/-- Chart data exist for a finite morphism, an open `V` with discrete complement and an invertible
module. -/
theorem nonempty_chartData (f : X ⟶ Y) [IsFinite f] (V : Y.Opens)
    [DiscreteTopology (Vᶜ : Set Y)] (L : X.Modules)
    [IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L] :
    Nonempty (ChartData f V L) :=
  nonempty_chartData_of_hasTrivializingTargetCover f V L
    (DCAG.Divisors.hasTrivializingTargetCover_of_isFinite f L)

/-- Two charts that contain a common open not contained in `V` are equal. -/
theorem ChartData.eq_of_not_le {f : X ⟶ Y} {V : Y.Opens} {L : X.Modules} (D : ChartData f V L)
    {i j : Y} {A : Y.Opens} (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) (h : ¬ A ≤ V) : i = j := by
  by_contra hij
  exact h ((le_inf hi hj).trans (D.inf_chart_le i j hij))

variable {f : X ⟶ Y} {V : Y.Opens} {L : X.Modules}

/-! ### The cocycle on `Y` -/

/-- The ratio of the generators of two charts over the preimage of an open in both. -/
noncomputable def ChartData.ratio (D : ChartData f V L) (i j : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) : (Γ(X, f ⁻¹ᵁ A))ˣ :=
  generatorRatioUnit (X := X.toRingedSpace) L (f ⁻¹ᵁ A)
    (generatorRestrict (X := X.toRingedSpace) L
      ((Opens.map f.base).map (homOfLE hj)).le (D.generator j))
    (generatorRestrict (X := X.toRingedSpace) L
      ((Opens.map f.base).map (homOfLE hi)).le (D.generator i))

/-- The ratio of a chart generator with itself is one. -/
theorem ChartData.ratio_self (D : ChartData f V L) (i : Y) (A : Y.Opens)
    (hi hj : A ≤ D.chart i) : D.ratio i i A hi hj = 1 :=
  generatorRatioUnit_self (X := X.toRingedSpace) L (f ⁻¹ᵁ A) _

/-- Exchanging the two charts inverts the ratio. -/
theorem ChartData.ratio_symm (D : ChartData f V L) (i j : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) :
    D.ratio j i A hj hi = (D.ratio i j A hi hj)⁻¹ :=
  generatorRatioUnit_symm (X := X.toRingedSpace) L (f ⁻¹ᵁ A) _ _

/-- The ratios of generators satisfy the cocycle condition. -/
theorem ChartData.ratio_comp (D : ChartData f V L) (i j k : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) (hk : A ≤ D.chart k) :
    D.ratio i j A hi hj * D.ratio j k A hj hk = D.ratio i k A hi hk :=
  generatorRatioUnit_comp (X := X.toRingedSpace) L (f ⁻¹ᵁ A) _ _ _

/-- The ratio over a smaller open is the restriction of the ratio. -/
theorem ChartData.ratio_restrict (D : ChartData f V L) (i j : Y) {A B : Y.Opens}
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) (h : B ≤ A) :
    D.ratio i j B (h.trans hi) (h.trans hj) =
      Units.map (X.presheaf.map ((Opens.map f.base).map (homOfLE h)).op).hom
        (D.ratio i j A hi hj) :=
  (congrArg₂ (generatorRatioUnit (X := X.toRingedSpace) L (f ⁻¹ᵁ B))
      (generatorRestrict_trans (X := X.toRingedSpace) L
        ((Opens.map f.base).map (homOfLE hj)).le
        ((Opens.map f.base).map (homOfLE h)).le (D.generator j)).symm
      (generatorRestrict_trans (X := X.toRingedSpace) L
        ((Opens.map f.base).map (homOfLE hi)).le
        ((Opens.map f.base).map (homOfLE h)).le (D.generator i)).symm).trans
    (generatorRatioUnit_restrict (X := X.toRingedSpace) L
      ((Opens.map f.base).map (homOfLE h)).le _ _)

section Cocycle

variable [IsIso (f ∣_ V)]

open Classical in
/-- The unit on `Y` over an open in two charts: the ratio of the generators, descended to `Y`, if
the open lies in `V`, and `1` otherwise. -/
noncomputable def ChartData.transition (D : ChartData f V L) (i j : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) : (Γ(Y, A))ˣ :=
  if h : A ≤ V then descendUnit f h (D.ratio i j A hi hj) else 1

/-- Over an open in `V` the transition unit is the descended ratio. -/
theorem ChartData.transition_of_le (D : ChartData f V L) (i j : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) (h : A ≤ V) :
    D.transition i j A hi hj = descendUnit f h (D.ratio i j A hi hj) :=
  dite_eq_left h

/-- Over an open not in `V` the transition unit is one. -/
theorem ChartData.transition_of_not_le (D : ChartData f V L) (i j : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) (h : ¬ A ≤ V) :
    D.transition i j A hi hj = 1 :=
  dite_eq_right h

/-- The transition unit from a chart to itself is one. -/
theorem ChartData.transition_self (D : ChartData f V L) (i : Y) (A : Y.Opens)
    (hi hj : A ≤ D.chart i) : D.transition i i A hi hj = 1 := by
  by_cases h : A ≤ V
  · rw [D.transition_of_le i i A hi hj h, D.ratio_self i A hi hj, map_one]
  · exact D.transition_of_not_le i i A hi hj h

/-- Exchanging the two charts inverts the transition unit. -/
theorem ChartData.transition_symm (D : ChartData f V L) (i j : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) :
    D.transition j i A hj hi = (D.transition i j A hi hj)⁻¹ := by
  by_cases h : A ≤ V
  · rw [D.transition_of_le j i A hj hi h, D.transition_of_le i j A hi hj h,
      D.ratio_symm i j A hi hj, map_inv]
  · obtain rfl := D.eq_of_not_le hi hj h
    rw [D.transition_self i A hj hi, inv_one]

/-- The transition units satisfy the cocycle condition. -/
theorem ChartData.transition_cocycle (D : ChartData f V L) (i j k : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) (hk : A ≤ D.chart k) :
    D.transition j k A hj hk * D.transition i j A hi hj =
      D.transition i k A hi hk := by
  by_cases h : A ≤ V
  · rw [D.transition_of_le j k A hj hk h, D.transition_of_le i j A hi hj h,
      D.transition_of_le i k A hi hk h, ← map_mul, mul_comm,
      D.ratio_comp i j k A hi hj hk]
  · obtain rfl := D.eq_of_not_le hi hj h
    obtain rfl := D.eq_of_not_le hj hk h
    rw [D.transition_self i A hj hk, one_mul]

/-- The transition unit over a smaller open is the restriction of the transition unit. -/
theorem ChartData.transition_restrict (D : ChartData f V L) (i j : Y) {A B : Y.Opens}
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) (h : B ≤ A) :
    Units.map (Y.presheaf.map (homOfLE h).op).hom (D.transition i j A hi hj) =
      D.transition i j B (h.trans hi) (h.trans hj) := by
  by_cases hA : A ≤ V
  · rw [D.transition_of_le i j A hi hj hA,
      D.transition_of_le i j B (h.trans hi) (h.trans hj) (h.trans hA),
      D.ratio_restrict i j hi hj h, descendUnit_naturality f hA h]
  · obtain rfl := D.eq_of_not_le hi hj hA
    rw [D.transition_self i A hi hj,
      D.transition_self i B (h.trans hi) (h.trans hj), map_one]

/-- The transition units form a unit cocycle on `Y`. -/
noncomputable def ChartData.transitionCocycle (D : ChartData f V L) :
    UnitTransitionCocycle Y.toRingedSpace D.chart where
  transition i j A hi hj := D.transition i j A hi hj
  restrict hi hj h := D.transition_restrict _ _ hi hj h
  symm i j A hi hj := D.transition_symm i j A hi hj
  cocycle i j k A hi hj hk := D.transition_cocycle i j k A hi hj hk

end Cocycle

/-! ### Morphisms of presheaves of modules, and bijectivity on a cover -/

/-- A morphism of presheaves of modules given by additive, semilinear maps that commute with
restriction. -/
noncomputable def presheafHomOfFamily {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (M N : PresheafOfModules.{u} R) (g : ∀ A : Cᵒᵖ, M.obj A → N.obj A)
    (hadd : ∀ (A : Cᵒᵖ) (s t : M.obj A), g A (s + t) = g A s + g A t)
    (hsmul : ∀ (A : Cᵒᵖ) (r : R.obj A) (s : M.obj A), g A (r • s) = r • g A s)
    (hnat : ∀ {A B : Cᵒᵖ} (i : A ⟶ B) (s : M.obj A), g B (M.map i s) = N.map i (g A s)) :
    M ⟶ N where
  app A := ModuleCat.ofHom { toFun := g A, map_add' := hadd A, map_smul' := hsmul A }
  naturality i := ModuleCat.hom_ext (LinearMap.ext fun s ↦ hnat i s)

/-- The sheaf of sets underlying a sheaf of modules on a scheme. -/
noncomputable def typeSheafOfModules {Z : Scheme.{u}} (M : Z.Modules) :
    TopCat.Sheaf (Type u) Z.toPresheafedSpace :=
  ⟨M.val.presheaf ⋙ forget AddCommGrpCat,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) M.val.presheaf).mp
      (SheafOfModules.isSheaf M)⟩

/-- Scalar multiplication along a ring homomorphism is additive in the scalar. -/
private theorem smul_of_add {R S : Type*} [CommRing R] [Ring S] {M : Type*}
    [AddCommGroup M] [Module S M] (φ : R →+* S) (a b c : R) (hc : c = a + b) (g : M) :
    φ c • g = φ a • g + φ b • g := by
  rw [hc, map_add, add_smul]

/-- Scalar multiplication along a ring homomorphism is multiplicative in the scalar. -/
private theorem smul_of_mul {R S : Type*} [CommRing R] [Ring S] {M : Type*}
    [AddCommGroup M] [Module S M] (φ : R →+* S) (a b c : R) (hc : c = a * b) (g : M) :
    φ c • g = φ a • (φ b • g) := by
  rw [hc, map_mul, mul_smul]

/-- If `g' = φ u • g` and `x = u * c`, then `φ c • g' = φ x • g`. -/
private theorem smul_eq_smul_of_mul_eq {R S : Type*} [CommRing R] [Ring S] {M : Type*}
    [AddCommGroup M] [Module S M] (φ : R →+* S) (c u x : R) (g g' : M)
    (hg : g' = φ u • g) (hx : x = u * c) : φ c • g' = φ x • g := by
  rw [hg, hx, smul_smul, ← map_mul, mul_comm c u]

/-- A surjective linear map between modules that are free on one element is bijective. -/
private theorem bijective_of_generators {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (b : M) (hb : Function.Bijective fun c : R ↦ c • b)
    (t : N) (ht : Function.Bijective fun c : R ↦ c • t)
    (g : M → N) (hg : ∀ (c : R) (x : M), g (c • x) = c • g x)
    (hsurj : Function.Surjective g) : Function.Bijective g := by
  obtain ⟨lam, hlam⟩ := ht.surjective (g b)
  obtain ⟨c₀, hc₀⟩ := hsurj t
  obtain ⟨d, hd⟩ := hb.surjective c₀
  have hlam' : lam • t = g b := hlam
  have hd' : d • b = c₀ := hd
  have hu : d * lam = 1 := by
    refine ht.injective (show (d * lam) • t = (1 : R) • t from ?_)
    rw [mul_smul, hlam', ← hg, hd', hc₀, one_smul]
  refine ⟨fun x y hxy ↦ ?_, hsurj⟩
  obtain ⟨cx, hcx⟩ := hb.surjective x
  obtain ⟨cy, hcy⟩ := hb.surjective y
  have hcx' : cx • b = x := hcx
  have hcy' : cy • b = y := hcy
  rw [← hcx', ← hcy'] at hxy ⊢
  rw [hg, hg, ← hlam', smul_smul, smul_smul] at hxy
  have h := ht.injective hxy
  have e1 : cx * (lam * d) = cy * (lam * d) := by rw [← mul_assoc, ← mul_assoc, h]
  rw [mul_comm lam d, hu, mul_one, mul_one] at e1
  rw [e1]

/-- Let `φ : N ⟶ M` be a morphism from an invertible module. Suppose that `M` is generated by one
section over each member of an open cover, and that these sections are in the image of `φ`. Then `φ`
is bijective on the sections over every open. -/
theorem bijective_app_of_generator_images {Z : Scheme.{u}}
    {N M : _root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)}
    [IsInvertible Z.presheaf (structureSheafRing Z.toRingedSpace).property N]
    (φ : N ⟶ M) {ι : Type u} (K : ι → Z.Opens) (hK : (⨆ i, K i) = ⊤)
    (gen : ∀ i, GeneratorSections Z.toRingedSpace M (K i))
    (hτ : ∀ i, ∃ τ : N.val.obj (op (K i)), φ.val.app (op (K i)) τ = (gen i).val)
    (A : Z.Opens) : Function.Bijective (φ.val.app (op A)).hom := by
  have hlocal : ∀ x : Z.toRingedSpace.carrier, IsLocalRing (ringStalk Z.toRingedSpace x) :=
    Z.isLocalRing
  choose P hxP b hb using
    DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible (X := Z.toRingedSpace) N
  refine bijective_app_of_bijective_on_cover φ (fun p : ι × Z.carrier ↦ K p.1 ⊓ P p.2) ?_ ?_ A
  · refine IsOpenCover.mk (top_le_iff.1 fun x _ ↦ ?_)
    have hx : x ∈ (⨆ i, K i) := by rw [hK]; exact Opens.mem_top x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact Opens.mem_iSup.2 ⟨(i, x), ⟨hi, hxP x⟩⟩
  · rintro ⟨i, x⟩ B hB
    obtain ⟨τ, hτi⟩ := hτ i
    have hBK : B ≤ K i := hB.trans inf_le_left
    have hBP : B ≤ P x := hB.trans inf_le_right
    have hbB : Function.Bijective (fun c : Z.presheaf.obj (op B) ↦
        c • N.val.restrictₛₗ (homOfLE hBP).op (b x)) := hb x B hBP
    have htB : Function.Bijective (fun c : Z.presheaf.obj (op B) ↦
        c • M.val.restrictₛₗ (homOfLE hBK).op (gen i).val) := (gen i).property B hBK
    refine bijective_of_generators _ hbB _ htB (φ.val.app (op B)).hom
      (fun c y ↦ (φ.val.app (op B)).hom.map_smul c y) ?_
    intro y
    obtain ⟨c, hc⟩ := htB.surjective y
    have hc' : c • M.val.restrictₛₗ (homOfLE hBK).op (gen i).val = y := hc
    refine ⟨c • N.val.restrictₛₗ (homOfLE hBK).op τ, ?_⟩
    rw [(φ.val.app (op B)).hom.map_smul,
      show (φ.val.app (op B)).hom (N.val.restrictₛₗ (homOfLE hBK).op τ) =
          M.val.restrictₛₗ (homOfLE hBK).op ((φ.val.app (op (K i))).hom τ) from
        PresheafOfModules.naturality_apply φ.val (homOfLE hBK).op τ,
      hτi, hc']

/-! ### Pulling sections back along `f` -/

/-- The pullback of sections of the structure sheaf along `f`, with values in the ring that acts on
modules. -/
noncomputable def pull (f : X ⟶ Y) (W : Y.Opens) :
    Γ(Y, W) →+* (structureSheaf X.sheaf).obj.obj (op (f ⁻¹ᵁ W)) := (f.app W).hom

/-- The pullback of sections along `f` commutes with restriction to a smaller open. -/
theorem pull_restrict (f : X ⟶ Y) {W W' : Y.Opens} (h : W' ≤ W) (c : Γ(Y, W)) :
    X.ringCatSheaf.obj.map ((Opens.map f.base).map (homOfLE h)).op (pull f W c) =
      pull f W' (Y.presheaf.map (homOfLE h).op c) :=
  (congrArg (fun q ↦ (CommRingCat.Hom.hom q) c) (f.naturality (homOfLE h).op)).symm

/-! ### Chart data with a unit cocycle on `Y` -/

/-- A cover of `Y` by a chart around each point, with a generator of `L` over the preimage of each
chart and a unit cocycle on `Y` that pulls back to the ratios of the generators. -/
structure LiftedChartData (f : X ⟶ Y) (L : X.Modules) where
  /-- The chart around a point of `Y`. -/
  chart : Y → Y.Opens
  /-- Each chart contains its point. -/
  mem_chart : ∀ y, y ∈ chart y
  /-- A generator of `L` over the preimage of each chart. -/
  generator : ∀ y, GeneratorSections X.toRingedSpace L (f ⁻¹ᵁ chart y)
  /-- The unit cocycle on `Y`. -/
  cocycle : UnitTransitionCocycle Y.toRingedSpace chart
  /-- The cocycle pulls back to the ratios of the generators. -/
  pull_transition : ∀ (i j : Y) (A : Y.Opens) (hi : A ≤ chart i) (hj : A ≤ chart j),
    pull f A (cocycle.transition i j A hi hj).val =
      generatorRatio (X := X.toRingedSpace) L (f ⁻¹ᵁ A)
        (generatorRestrict (X := X.toRingedSpace) L
          ((Opens.map f.base).map (homOfLE hj)).le (generator j))
        (generatorRestrict (X := X.toRingedSpace) L
          ((Opens.map f.base).map (homOfLE hi)).le (generator i))

namespace LiftedChartData

variable (D : LiftedChartData f L)

/-- The generator of `L` over the preimage of an open in the `i`-th chart. -/
noncomputable def chartGen (i : Y) {W : Y.Opens} (hW : W ≤ D.chart i) :
    GeneratorSections X.toRingedSpace L (f ⁻¹ᵁ W) :=
  generatorRestrict (X := X.toRingedSpace) L
    ((Opens.map f.base).map (homOfLE hW)).le (D.generator i)

/-- The restriction of `chartGen` to a smaller open is `chartGen`. -/
theorem chartGen_restrict (i : Y) {W W' : Y.Opens} (hW : W ≤ D.chart i) (h : W' ≤ W) :
    L.val.map ((Opens.map f.base).map (homOfLE h)).op (D.chartGen i hW).val =
      (D.chartGen i (h.trans hW)).val :=
  congrArg Subtype.val (generatorRestrict_trans (X := X.toRingedSpace) L
    ((Opens.map f.base).map (homOfLE hW)).le ((Opens.map f.base).map (homOfLE h)).le
    (D.generator i))

/-- The cocycle pulls back to the ratios of the sections `chartGen`. -/
theorem pull_transition_chartGen (i j : Y) (A : Y.Opens) (hi : A ≤ D.chart i)
    (hj : A ≤ D.chart j) :
    pull f A (D.cocycle.transition i j A hi hj).val =
      generatorRatio (X := X.toRingedSpace) L (f ⁻¹ᵁ A) (D.chartGen j hj) (D.chartGen i hi) :=
  D.pull_transition i j A hi hj

/-- The charts cover `Y`. -/
theorem cover : (⊤ : Y.Opens) ≤ ⨆ y, D.chart y :=
  fun y _ ↦ Opens.mem_iSup.2 ⟨y, D.mem_chart y⟩

/-- The supremum of the charts is `Y`. -/
theorem chart_iSup : ⨆ y, D.chart y = ⊤ := top_le_iff.1 D.cover

/-- The preimages of the charts cover `X`. -/
theorem preimage_chart_iSup : (⨆ i : Y, f ⁻¹ᵁ D.chart i) = ⊤ :=
  top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ⟨f.base x, D.mem_chart (f.base x)⟩

/-- The module on `Y` given by the cocycle. -/
noncomputable def descend : Y.Modules := D.cocycle.glue

/-- The module `descend` is invertible. -/
theorem isInvertible_descend :
    IsInvertible Y.presheaf (structureSheaf Y.sheaf).property D.descend :=
  D.cocycle.isInvertible_glue D.cover

/-- The transition unit of a chart with itself is one. -/
theorem transition_self (i : Y) (A : Y.Opens) (hi hj : A ≤ D.chart i) :
    D.cocycle.transition i i A hi hj = 1 :=
  right_eq_mul.mp (D.cocycle.cocycle i i i A hi hi hi).symm

/-- Sections of `f_* L` that agree on the charts are equal. -/
theorem ext_of_restrict_charts (W : Y.Opens)
    (x y : ((Scheme.Modules.pushforward f).obj L).val.obj (op W))
    (hxy : ∀ i, ((Scheme.Modules.pushforward f).obj L).val.map
          (homOfLE (inf_le_left : W ⊓ D.chart i ≤ W)).op x =
        ((Scheme.Modules.pushforward f).obj L).val.map
          (homOfLE (inf_le_left : W ⊓ D.chart i ≤ W)).op y) :
    x = y := by
  refine TopCat.Sheaf.eq_of_locally_eq'
    (typeSheafOfModules ((Scheme.Modules.pushforward f).obj L))
    (fun i ↦ W ⊓ D.chart i) W (fun i ↦ homOfLE inf_le_left) ?_ x y hxy
  have hc : W ⊓ (⨆ i, D.chart i) = ⨆ i, W ⊓ D.chart i := inf_iSup_eq W D.chart
  rw [D.chart_iSup, inf_top_eq] at hc
  exact hc ▸ le_refl _

/-- The generators of two charts differ by the pullback of the transition unit. -/
theorem chartGen_eq_smul (i j : Y) (A : Y.Opens) (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) :
    (D.chartGen i hi).val =
      pull f A (D.cocycle.transition i j A hi hj).val • (D.chartGen j hj).val := by
  rw [D.pull_transition_chartGen i j A hi hj]
  exact generatorRatio_spec (X := X.toRingedSpace) L (f ⁻¹ᵁ A)
    (D.chartGen j hj) (D.chartGen i hi)

/-! ### The morphism to `f_* L` -/

/-- The section of `L` over the preimage of an open in the `i`-th chart given by a section of
`descend`: the pullback of the `i`-th coordinate times the generator. -/
noncomputable def localSection (i : Y) {W : Y.Opens} (hW : W ≤ D.chart i)
    (s : D.descend.val.obj (op W)) : L.val.obj (op (f ⁻¹ᵁ W)) :=
  pull f W (D.cocycle.chartLinearEquiv i hW s) • (D.chartGen i hW).val

/-- The sections of `L` given by two charts agree. -/
theorem localSection_eq (i j : Y) {A : Y.Opens} (hi : A ≤ D.chart i) (hj : A ≤ D.chart j)
    (s : D.descend.val.obj (op A)) : D.localSection i hi s = D.localSection j hj s :=
  smul_eq_smul_of_mul_eq (pull f A) (D.cocycle.chartLinearEquiv i hi s)
    (D.cocycle.transition i j A hi hj).val (D.cocycle.chartLinearEquiv j hj s)
    (D.chartGen j hj).val (D.chartGen i hi).val (D.chartGen_eq_smul i j A hi hj)
    (TopCat.Sheaf.GlueData.trans_sectionsEquiv D.cocycle.toGlueData i j hi hj s).symm

/-- The map `localSection` is additive. -/
theorem localSection_add (i : Y) {W : Y.Opens} (hW : W ≤ D.chart i)
    (s t : D.descend.val.obj (op W)) :
    D.localSection i hW (s + t) = D.localSection i hW s + D.localSection i hW t :=
  smul_of_add (pull f W) _ _ _
    ((D.cocycle.chartLinearEquiv i hW).map_add s t) (D.chartGen i hW).val

/-- The map `localSection` is semilinear for the pullback of functions. -/
theorem localSection_smul (i : Y) {W : Y.Opens} (hW : W ≤ D.chart i)
    (r : Y.ringCatSheaf.obj.obj (op W)) (s : D.descend.val.obj (op W)) :
    D.localSection i hW (r • s) = pull f W r • D.localSection i hW s :=
  smul_of_mul (pull f W) r _ _
    (((D.cocycle.chartLinearEquiv i hW).map_smul r s).trans (smul_eq_mul ..))
    (D.chartGen i hW).val

/-- The map `localSection` commutes with restriction to a smaller open. -/
theorem localSection_restrict (i : Y) {W W' : Y.Opens} (hW : W ≤ D.chart i) (h : W' ≤ W)
    (s : D.descend.val.obj (op W)) :
    L.val.map ((Opens.map f.base).map (homOfLE h)).op (D.localSection i hW s) =
      D.localSection i (h.trans hW) (D.descend.val.map (homOfLE h).op s) := by
  have key : L.val.map ((Opens.map f.base).map (homOfLE h)).op
        (pull f W (D.cocycle.chartLinearEquiv i hW s) • (D.chartGen i hW).val) =
      X.ringCatSheaf.obj.map ((Opens.map f.base).map (homOfLE h)).op
          (pull f W (D.cocycle.chartLinearEquiv i hW s)) •
        L.val.map ((Opens.map f.base).map (homOfLE h)).op (D.chartGen i hW).val :=
    PresheafOfModules.map_smul L.val _ _ _
  rw [pull_restrict f h, D.chartGen_restrict i hW h,
    ← D.cocycle.chartLinearEquiv_restrict i hW h s] at key
  exact key

/-- The maps `localSection` of the `i`-th chart as a morphism of sheaves of sets over that chart. -/
noncomputable def localHom (i : Y) :
    TopCat.Sheaf.LocalSheafHom (typeSheafOfModules D.descend)
      (typeSheafOfModules ((Scheme.Modules.pushforward f).obj L)) (D.chart i) where
  app _W hW s := D.localSection i hW s
  naturality _ _ hW _ j s := D.localSection_restrict i hW j.le s

/-- The morphism of sheaves of sets `descend ⟶ f_* L` glued from the maps `localSection`. -/
noncomputable def typeComparison :
    typeSheafOfModules D.descend ⟶
      typeSheafOfModules ((Scheme.Modules.pushforward f).obj L) :=
  (TopCat.Sheaf.existsUnique_hom_of_localHom D.chart D.chart_iSup _ _ D.localHom
    (fun i j _A hAi hAj ↦ funext fun s ↦ D.localSection_eq i j hAi hAj s)).choose

/-- The morphism `typeComparison` on sections. -/
noncomputable def comparisonFun (A : (Y.Opens)ᵒᵖ) (s : D.descend.val.obj A) :
    ((Scheme.Modules.pushforward f).obj L).val.obj A :=
  D.typeComparison.1.app A s

/-- Over an open in the `i`-th chart the map `comparisonFun` is `localSection`. -/
theorem comparisonFun_of_le (i : Y) (W : Y.Opens) (hW : W ≤ D.chart i)
    (s : D.descend.val.obj (op W)) : D.comparisonFun (op W) s = D.localSection i hW s :=
  congrFun ((TopCat.Sheaf.existsUnique_hom_of_localHom D.chart D.chart_iSup _ _ D.localHom
    (fun i j _A hAi hAj ↦ funext fun s ↦ D.localSection_eq i j hAi hAj s)).choose_spec.1
      i W hW) s

/-- The map `comparisonFun` commutes with restriction. -/
theorem comparisonFun_restrict {A B : (Y.Opens)ᵒᵖ} (j : A ⟶ B) (s : D.descend.val.obj A) :
    D.comparisonFun B (D.descend.val.map j s) =
      ((Scheme.Modules.pushforward f).obj L).val.map j (D.comparisonFun A s) :=
  NatTrans.naturality_apply D.typeComparison.1 j s

/-- Over the part of an open `A` in the `i`-th chart the map `localSection` is the restriction of
`comparisonFun`. -/
private theorem localSection_map (A : (Y.Opens)ᵒᵖ) (i : Y) (x : D.descend.val.obj A) :
    D.localSection i (inf_le_right : A.unop ⊓ D.chart i ≤ D.chart i)
        (D.descend.val.map (homOfLE (inf_le_left : A.unop ⊓ D.chart i ≤ A.unop)).op x) =
      ((Scheme.Modules.pushforward f).obj L).val.map
        (homOfLE (inf_le_left : A.unop ⊓ D.chart i ≤ A.unop)).op (D.comparisonFun A x) :=
  (D.comparisonFun_of_le i _ inf_le_right _).symm.trans (D.comparisonFun_restrict _ x)

/-- The map `comparisonFun` is additive. -/
theorem comparisonFun_add (A : (Y.Opens)ᵒᵖ) (s t : D.descend.val.obj A) :
    D.comparisonFun A (s + t) = D.comparisonFun A s + D.comparisonFun A t := by
  refine D.ext_of_restrict_charts A.unop _ _ fun i ↦ (D.localSection_map A i _).symm.trans ?_
  refine (congrArg (D.localSection i inf_le_right) (map_add (D.descend.val.map _).hom s t)).trans ?_
  exact (D.localSection_add i inf_le_right _ _).trans ((congrArg₂ (· + ·) (D.localSection_map A i s)
    (D.localSection_map A i t)).trans
      (map_add (((Scheme.Modules.pushforward f).obj L).val.map _).hom _ _).symm)

/-- The map `comparisonFun` is linear over the structure sheaf of `Y`. -/
theorem comparisonFun_smul (A : (Y.Opens)ᵒᵖ) (r : Y.ringCatSheaf.obj.obj A)
    (s : D.descend.val.obj A) : D.comparisonFun A (r • s) = r • D.comparisonFun A s := by
  refine D.ext_of_restrict_charts A.unop _ _ fun i ↦ (D.localSection_map A i _).symm.trans ?_
  refine (congrArg (D.localSection i inf_le_right)
    (PresheafOfModules.map_smul D.descend.val _ r s)).trans ?_
  exact (D.localSection_smul i inf_le_right _ _).trans ((congrArg (_ • ·)
    (D.localSection_map A i s)).trans
      (PresheafOfModules.map_smul ((Scheme.Modules.pushforward f).obj L).val _ _ _).symm)

/-- The morphism `descend ⟶ f_* L` given by the maps `localSection`. -/
noncomputable def pushforwardComparison :
    D.descend ⟶ (Scheme.Modules.pushforward f).obj L :=
  ⟨presheafHomOfFamily D.descend.val ((Scheme.Modules.pushforward f).obj L).val
    D.comparisonFun D.comparisonFun_add D.comparisonFun_smul
    fun {_ _} j s ↦ D.comparisonFun_restrict j s⟩

/-- The morphism `pushforwardComparison` takes the section of `descend` with `i`-th coordinate one
to the generator of the `i`-th chart. -/
theorem pushforwardComparison_chartSection (i : Y) :
    D.pushforwardComparison.val.app (op (D.chart i)) (D.cocycle.chartSection i) =
      (D.chartGen i le_rfl).val := by
  have h1 : (D.cocycle.chartSection i).val i = (1 : Γ(Y, D.chart i ⊓ D.chart i)) :=
    congrArg Units.val (D.transition_self i (D.chart i ⊓ D.chart i) inf_le_left inf_le_right)
  have h2 : D.cocycle.chartLinearEquiv i (le_refl (D.chart i)) (D.cocycle.chartSection i) = 1 := by
    rw [show D.cocycle.chartLinearEquiv i (le_refl (D.chart i)) (D.cocycle.chartSection i) =
        Y.presheaf.map (homOfLE (le_inf le_rfl (le_refl (D.chart i)))).op
          ((D.cocycle.chartSection i).val i) from rfl, h1, map_one]
  refine (D.comparisonFun_of_le i (D.chart i) le_rfl (D.cocycle.chartSection i)).trans ?_
  change pull f (D.chart i) (D.cocycle.chartLinearEquiv i le_rfl
    (D.cocycle.chartSection i)) • (D.chartGen i le_rfl).val = _
  rw [h2, map_one, one_smul]

/-- The morphism `f^* descend ⟶ L` adjoint to `pushforwardComparison`. -/
noncomputable def pullbackComparison : (Scheme.Modules.pullback f).obj D.descend ⟶ L :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv D.descend L).symm
    D.pushforwardComparison

/-- The composite of the unit `descend ⟶ f_* f^* descend` with `pullbackComparison` is
`pushforwardComparison`. -/
theorem pullbackComparison_unit (U : Y.Opens) (a : D.descend.val.obj (op U)) :
    D.pullbackComparison.val.app (op (f ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          D.descend).val.app (op U) a) =
      D.pushforwardComparison.val.app (op U) a := by
  have h := Adjunction.homEquiv_unit (adj := Scheme.Modules.pullbackPushforwardAdjunction f)
    (f := D.pullbackComparison)
  have h2 : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv D.descend L
      D.pullbackComparison = D.pushforwardComparison := Equiv.apply_symm_apply _ _
  exact congrArg (fun q ↦ q.val.app (op U) a) (h.symm.trans h2)

/-- The morphism `pullbackComparison` is an isomorphism. -/
theorem isIso_pullbackComparison : IsIso D.pullbackComparison := by
  have hdesc : IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property D.descend :=
    D.isInvertible_descend
  have : IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property
      ((Scheme.Modules.pullback f).obj D.descend) :=
    DCAG.Modules.isInvertible_pullback f D.descend
  have hτ : ∀ i : Y, ∃ τ : ((Scheme.Modules.pullback f).obj D.descend).val.obj
        (op (f ⁻¹ᵁ D.chart i)),
      D.pullbackComparison.val.app (op (f ⁻¹ᵁ D.chart i)) τ = (D.chartGen i le_rfl).val :=
    fun i ↦ ⟨_, (D.pullbackComparison_unit (D.chart i)
      (D.cocycle.chartSection i)).trans (D.pushforwardComparison_chartSection i)⟩
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun A ↦ ?_
  exact (ConcreteCategory.isIso_iff_bijective (D.pullbackComparison.app A)).mpr
    (bijective_app_of_generator_images D.pullbackComparison _ D.preimage_chart_iSup
      (fun i ↦ D.chartGen i le_rfl) hτ A)

/-- The pullback of `descend` is `L`. -/
noncomputable def pullbackIso : (Scheme.Modules.pullback f).obj D.descend ≅ L :=
  haveI := D.isIso_pullbackComparison
  asIso D.pullbackComparison

end LiftedChartData

/-! ### The descended module -/

section Comparison

variable [IsIso (f ∣_ V)]

/-- The pullback of the transition unit is the ratio of the generators. -/
theorem ChartData.pull_transition_val (D : ChartData f V L) (i j : Y) (A : Y.Opens)
    (hi : A ≤ D.chart i) (hj : A ≤ D.chart j) :
    pull f A (D.transition i j A hi hj).val =
      generatorRatio (X := X.toRingedSpace) L (f ⁻¹ᵁ A)
        (generatorRestrict (X := X.toRingedSpace) L
          ((Opens.map f.base).map (homOfLE hj)).le (D.generator j))
        (generatorRestrict (X := X.toRingedSpace) L
          ((Opens.map f.base).map (homOfLE hi)).le (D.generator i)) := by
  have h : Units.map (f.app A).hom (D.transition i j A hi hj) = D.ratio i j A hi hj := by
    by_cases hV : A ≤ V
    · rw [D.transition_of_le i j A hi hj hV, map_descendUnit f hV]
    · obtain rfl := D.eq_of_not_le hi hj hV
      rw [D.transition_self i A hi hj, D.ratio_self i A hi hj, map_one]
  exact (congrArg Units.val h).trans
    (generatorRatioUnit_val (X := X.toRingedSpace) L (f ⁻¹ᵁ A) _ _)

/-- The cover and the generators of chart data, with the cocycle of the transition units. -/
noncomputable def ChartData.toLiftedChartData (D : ChartData f V L) :
    LiftedChartData f L where
  chart := D.chart
  mem_chart := D.mem_chart
  generator := D.generator
  cocycle := D.transitionCocycle
  pull_transition i j A hi hj := D.pull_transition_val i j A hi hj

end Comparison

/-- Let `f : X ⟶ Y` be a finite morphism that is an isomorphism over an open with discrete
complement. Then every invertible module on `X` is isomorphic to the pullback of an invertible
module on `Y`. -/
@[stacks 0C0T]
theorem exists_isInvertible_modulePullback_iso
    {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.IsFinite f]
    (V : Y.Opens) [IsIso (f ∣_ V)] [DiscreteTopology (Vᶜ : Set Y)]
    (L : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf
      ((Presheaf.isSheaf_iff_isSheaf_comp _ X.presheaf
        (forget₂ CommRingCat RingCat)).mp X.IsSheaf) L) :
    ∃ M : Y.Modules,
      DCAG.SheafOfModules.IsInvertible Y.presheaf
          ((Presheaf.isSheaf_iff_isSheaf_comp _ Y.presheaf
            (forget₂ CommRingCat RingCat)).mp Y.IsSheaf) M ∧
        Nonempty ((AlgebraicGeometry.Scheme.Modules.pullback f).obj M ≅ L) := by
  have hL' : IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L := hL
  obtain ⟨D⟩ := nonempty_chartData f V L
  exact ⟨D.toLiftedChartData.descend,
    D.toLiftedChartData.isInvertible_descend,
    ⟨D.toLiftedChartData.pullbackIso⟩⟩

end DCAG.PicFinite

end
