/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FiniteSchemeFiltration/FiberPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject

/-!
# Fibre powers of a representable morphism and the locus of distinct coordinates

Let `f : h_U ⟶ X` be a representable morphism of presheaves. Its `(n + 1)`-fold fibre power
`U ×_X ⋯ ×_X U` is represented by an object with `n + 1` projections to `U`. On the big fppf site of
a scheme `S`, for `f` with open and closed diagonal, the locus where the `n + 1` coordinates are
pairwise distinct is an open and closed subscheme `W_n` of the fibre power, on which the symmetric
group acts freely over `X`.

## Main definitions

* `AlgebraicGeometry.Space.fiberPower`, `AlgebraicGeometry.Space.fiberPowerProjection`: the fibre
  powers and their projections
* `AlgebraicGeometry.Space.distinctFiberPower`, `AlgebraicGeometry.Space.distinctFiberPowerCoord`,
  `AlgebraicGeometry.Space.distinctFiberPowerHom`: the locus `W_n`, its projections to `U` and its
  morphism to `X`
* `AlgebraicGeometry.Space.distinctFiberPowerAut`: the action of the symmetric group on `W_n`

## Main results

* `AlgebraicGeometry.Space.exists_lift_distinctFiberPower`: the universal property of `W_n`
* `AlgebraicGeometry.Space.exists_distinctFiberPowerAut_eq_or_exists_lift`: two points of `W_n` over
  one point of `X` are conjugate under the symmetric group, or there is a point of `W_{n + 1}` over
  that point

## References

* [Stacks Project, Tag 07S9](https://stacks.math.columbia.edu/tag/07S9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

section FiberPower

/-! ### Fibre powers in a category -/

variable {C : Type*} [Category.{u} C] {X : Cᵒᵖ ⥤ Type u} {U : C} (f : yoneda.obj U ⟶ X)
  (hf : yoneda.relativelyRepresentable f)

/-- The `(n + 1)`-fold fibre power of a representable morphism `f : h_U ⟶ X`, with its morphism to
`X`. -/
def fiberPower : ℕ → Σ V : C, yoneda.obj V ⟶ X
  | 0 => ⟨U, f⟩
  | n + 1 =>
      let P := fiberPower n
      ⟨hf.pullback P.2, hf.fst P.2 ≫ f⟩

/-- The `i`-th projection of the `(n + 1)`-fold fibre power of `f : h_U ⟶ X` to `U`. -/
def fiberPowerProjection : (n : ℕ) → Fin (n + 1) → ((fiberPower f hf n).1 ⟶ U)
  | 0, _ => 𝟙 U
  | n + 1, i => Fin.cases (hf.fst' (fiberPower f hf n).2)
      (fun j ↦ hf.snd (fiberPower f hf n).2 ≫ fiberPowerProjection n j) i

/-- Each projection of the fibre power to `U`, followed by `f`, is the morphism to `X`. -/
theorem fiberPowerProjection_comp (n : ℕ) (i : Fin (n + 1)) :
    yoneda.map (fiberPowerProjection f hf n i) ≫ f = (fiberPower f hf n).2 := by
  induction n with
  | zero => simp [fiberPowerProjection, fiberPower]
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact congrArg (· ≫ f) (hf.map_fst' _)
    · refine (congrArg (· ≫ f) (yoneda.map_comp _ _)).trans ((Category.assoc _ _ _).trans ?_)
      rw [ih]
      exact (hf.w _).symm

/-- Two morphisms to a fibre power with the same projections are equal. -/
theorem fiberPower_hom_ext (n : ℕ) {V : C} {a b : V ⟶ (fiberPower f hf n).1}
    (h : ∀ i, a ≫ fiberPowerProjection f hf n i = b ≫ fiberPowerProjection f hf n i) : a = b := by
  induction n with
  | zero => exact (Category.comp_id a).symm.trans ((h 0).trans (Category.comp_id b))
  | succ n ih =>
    exact hf.hom_ext' (h 0) (ih fun i ↦
      (Category.assoc _ _ _).trans ((h i.succ).trans (Category.assoc _ _ _).symm))

/-- Morphisms `a₀, …, aₙ : V ⟶ U` with the same composite with `f` define a morphism to the fibre
power. -/
theorem exists_fiberPower_lift (n : ℕ) {V : C} (g : yoneda.obj V ⟶ X) (a : Fin (n + 1) → (V ⟶ U))
    (ha : ∀ i, yoneda.map (a i) ≫ f = g) :
    ∃ l : V ⟶ (fiberPower f hf n).1, ∀ i, l ≫ fiberPowerProjection f hf n i = a i := by
  induction n with
  | zero =>
    exact ⟨a 0, fun i ↦ (Category.comp_id _).trans (congrArg a (Fin.fin_one_eq_zero i).symm)⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih (fun i ↦ a i.succ) fun i ↦ ha i.succ
    have hw : yoneda.map (a 0) ≫ f = yoneda.map l ≫ (fiberPower f hf n).2 := by
      rw [← fiberPowerProjection_comp f hf n 0, ← Category.assoc, ← Functor.map_comp, hl, ha, ha]
    refine ⟨hf.lift' (a 0) l hw, Fin.cases (hf.lift'_fst _ _ hw) fun j ↦ ?_⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf.lift'_snd _ _ hw)).trans (hl j))

/-- Let `P` be a property of morphisms that is stable under composition. If `f : h_U ⟶ X` has `P`,
then so does the morphism from each fibre power to `X`. -/
theorem property_fiberPower (P : MorphismProperty C) [P.IsStableUnderComposition]
    (hP : P.presheaf f) (n : ℕ) :
    P.presheaf (fiberPower f hf n).2 := by
  have := P.relative_isStableUnderBaseChange (F := yoneda)
  induction n with
  | zero => exact hP
  | succ n ih =>
    have h : P.presheaf (yoneda.map (hf.snd (fiberPower f hf n).2) ≫ (fiberPower f hf n).2) :=
      P.presheaf.comp_mem _ _ (P.presheaf.of_isPullback (hf.isPullback _) hP) ih
    change P.presheaf (hf.fst (fiberPower f hf n).2 ≫ f)
    rwa [hf.w]

/-- Let `P` be a property of morphisms that is stable under composition and holds for identities. If
`f : h_U ⟶ X` has `P`, then so do the projections of the fibre powers. -/
theorem property_fiberPowerProjection (P : MorphismProperty C) [P.IsMultiplicative]
    (hP : P.presheaf f) (n : ℕ)
    (i : Fin (n + 1)) : P (fiberPowerProjection f hf n i) := by
  induction n with
  | zero => exact P.id_mem U
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (property_fiberPower f hf P hP n).property f _ _ (hf.isPullback' _).flip
    · exact P.comp_mem _ _ (hP.property _ _ _ (hf.isPullback _)) (ih j)

/-- The morphism from a fibre power to `h_U ×_X h_U` given by the `i`-th and the `j`-th projection.
-/
def fiberPowerPair [HasPullback f f] (n : ℕ) (i j : Fin (n + 1)) : yoneda.obj
    (fiberPower f hf n).1 ⟶ pullback f f :=
  pullback.lift (yoneda.map (fiberPowerProjection f hf n i))
    (yoneda.map (fiberPowerProjection f hf n j))
    ((fiberPowerProjection_comp f hf n i).trans (fiberPowerProjection_comp f hf n j).symm)

/-- The first component of the pair of two projections of a fibre power. -/
@[reassoc (attr := simp)]
theorem fiberPowerPair_fst [HasPullback f f] (n : ℕ) (i j : Fin (n + 1)) :
    fiberPowerPair f hf n i j ≫ pullback.fst f f = yoneda.map (fiberPowerProjection f hf n i) :=
  pullback.lift_fst _ _ _

/-- The second component of the pair of two projections of a fibre power. -/
@[reassoc (attr := simp)]
theorem fiberPowerPair_snd [HasPullback f f] (n : ℕ) (i j : Fin (n + 1)) :
    fiberPowerPair f hf n i j ≫ pullback.snd f f = yoneda.map (fiberPowerProjection f hf n j) :=
  pullback.lift_snd _ _ _

/-- A morphism to a fibre power factors through the inverse image of the diagonal of `f` under the
`i`-th and the `j`-th projection if and only if its `i`-th and its `j`-th coordinate agree. -/
theorem exists_comp_snd_fiberPowerPair_iff [HasPullback f f]
    (hd : yoneda.relativelyRepresentable (pullback.diagonal f)) (n : ℕ) (i j : Fin (n + 1)) {T : C}
    (g : T ⟶ (fiberPower f hf n).1) :
    (∃ l : T ⟶ hd.pullback (fiberPowerPair f hf n i j), l ≫ hd.snd (fiberPowerPair f hf n i j) =
      g) ↔
      g ≫ fiberPowerProjection f hf n i = g ≫ fiberPowerProjection f hf n j := by
  constructor
  · rintro ⟨l, rfl⟩
    have h := hd.w (fiberPowerPair f hf n i j)
    have h₁ := congrArg (· ≫ pullback.fst f f) h
    have h₂ := congrArg (· ≫ pullback.snd f f) h
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, fiberPowerPair_fst,
      fiberPowerPair_snd, ← Functor.map_comp] at h₁ h₂
    rw [Category.assoc, Category.assoc, yoneda.map_injective (h₁.symm.trans h₂)]
  · intro hij
    refine ⟨hd.lift (yoneda.map (g ≫ fiberPowerProjection f hf n i)) g (pullback.hom_ext ?_ ?_),
      hd.lift_snd _ _ _⟩
    · simp
    · simpa using congrArg yoneda.map hij

end FiberPower

/-! ### The locus of distinct coordinates -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {U T : BigFppfOver B S hS} (f : yoneda.obj U ⟶ X) (hf : yoneda.relativelyRepresentable f)
  (ho : IsOpenImmersion B S hS (pullback.diagonal f))
  (hc : IsClosedImmersion B S hS (pullback.diagonal f)) (n : ℕ)

include hc in
/-- The locus in a fibre power where the `i`-th and the `j`-th coordinate agree is open and closed.
-/
theorem isClopen_coordinateDiagonal (i j : Fin (n + 1)) :
    IsClopen
      (Set.range ((BigFppfOver.toScheme B S hS).map (ho.rep.snd (fiberPowerPair f hf n i j)))) := by
  have : _root_.AlgebraicGeometry.IsOpenImmersion
    ((BigFppfOver.toScheme B S hS).map (ho.rep.snd (fiberPowerPair f hf n i j))) :=
      ho.property_snd _
  have : _root_.AlgebraicGeometry.IsClosedImmersion
    ((BigFppfOver.toScheme B S hS).map (ho.rep.snd (fiberPowerPair f hf n i j))) :=
    hc.property _ _ _ (ho.rep.isPullback _)
  exact ⟨(Scheme.Hom.isClosedEmbedding _).isClosed_range,
    (Scheme.Hom.isOpenEmbedding _).isOpen_range⟩

/-- The open subscheme of a fibre power where the coordinates are pairwise distinct. -/
def distinctFiberPowerLocus : ((BigFppfOver.toScheme B S hS).obj (fiberPower f hf n).1).Opens :=
  ⟨(⋃ ij : {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≠ ij.2},
      Set.range
        ((BigFppfOver.toScheme B S hS).map (ho.rep.snd (fiberPowerPair f hf n ij.1.1 ij.1.2))))ᶜ,
    (isClopen_iUnion_of_finite fun ij : {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≠ ij.2} ↦
      isClopen_coordinateDiagonal B S hS f hf ho hc n ij.1.1 ij.1.2).compl.isOpen⟩

/-- The scheme `W_n` of `n + 1` pairwise distinct points of `U` over one point of `X`. -/
def distinctFiberPower : BigFppfOver B S hS :=
  openSiteObject B S hS (fiberPower f hf n).1 (distinctFiberPowerLocus B S hS f hf ho hc n)

/-- The inclusion of `W_n` into the fibre power. -/
def distinctFiberPowerι : distinctFiberPower B S hS f hf ho hc n ⟶ (fiberPower f hf n).1 :=
  openSiteObjectHom B S hS _ _

/-- The inclusion of `W_n` into the fibre power is an open immersion. -/
theorem isOpenImmersion_map_distinctFiberPowerι :
    _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (distinctFiberPowerι B S hS f hf ho hc n)) :=
  inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion
    (distinctFiberPowerLocus B S hS f hf ho hc n).ι)

/-- The image of `W_n` in the fibre power is the locus of distinct coordinates. -/
theorem range_map_distinctFiberPowerι :
    Set.range ((BigFppfOver.toScheme B S hS).map (distinctFiberPowerι B S hS f hf ho hc n)) =
      distinctFiberPowerLocus B S hS f hf ho hc n :=
  Scheme.Opens.range_ι _

/-- The `i`-th projection `W_n ⟶ U`. -/
def distinctFiberPowerCoord (i : Fin (n + 1)) : distinctFiberPower B S hS f hf ho hc n ⟶ U :=
  distinctFiberPowerι B S hS f hf ho hc n ≫ fiberPowerProjection f hf n i

/-- The morphism from `W_n` to `X`. -/
def distinctFiberPowerHom : yoneda.obj (distinctFiberPower B S hS f hf ho hc n) ⟶ X :=
  yoneda.map (distinctFiberPowerι B S hS f hf ho hc n) ≫ (fiberPower f hf n).2

/-- Each projection `W_n ⟶ U`, followed by `f`, is the morphism to `X`. -/
theorem map_distinctFiberPowerCoord_comp (i : Fin (n + 1)) :
    yoneda.map (distinctFiberPowerCoord B S hS f hf ho hc n i) ≫ f = distinctFiberPowerHom B S hS f
      hf ho hc n := by
  rw [distinctFiberPowerCoord, Functor.map_comp, Category.assoc, fiberPowerProjection_comp,
    distinctFiberPowerHom]

/-- Two morphisms to `W_n` with the same coordinates are equal. -/
theorem distinctFiberPower_hom_ext {a b : T ⟶ distinctFiberPower B S hS f hf ho hc n}
    (h : ∀ i, a ≫ distinctFiberPowerCoord B S hS f hf ho hc n i = b ≫ distinctFiberPowerCoord B S hS
      f hf ho hc n i) :
    a = b := by
  have := isOpenImmersion_map_distinctFiberPowerι B S hS f hf ho hc n
  have : Mono (distinctFiberPowerι B S hS f hf ho hc n) :=
    Functor.mono_of_mono_map (BigFppfOver.toScheme B S hS) inferInstance
  refine (cancel_mono (distinctFiberPowerι B S hS f hf ho hc n)).1
    (fiberPower_hom_ext f hf n fun i ↦ ?_)
  simpa only [distinctFiberPowerCoord, Category.assoc] using h i

variable {n}

/-- A morphism from a nonempty scheme to a fibre power whose image lies in the locus of distinct
coordinates has pairwise distinct coordinates. -/
private theorem injective_comp_fiberPowerProjection
    (hT : Nonempty ((BigFppfOver.toScheme B S hS).obj T))
    {g : T ⟶ (fiberPower f hf n).1}
    (hg : ∀ x, (BigFppfOver.toScheme B S hS).map g x ∈ distinctFiberPowerLocus B S hS f hf ho hc n)
    :
    Function.Injective fun i ↦ g ≫ fiberPowerProjection f hf n i := by
  intro i j hij
  by_contra hne
  obtain ⟨x⟩ := hT
  obtain ⟨l, hl⟩ := (exists_comp_snd_fiberPowerPair_iff f hf ho.rep n i j g).2 hij
  refine hg x (Set.mem_iUnion.2 ⟨⟨(i, j), hne⟩, (BigFppfOver.toScheme B S hS).map l x, ?_⟩)
  rw [← hl, Functor.map_comp, Scheme.Hom.comp_apply]

/-- A morphism from a scheme with at most one point to a fibre power that has pairwise distinct
coordinates has its image in the locus of distinct coordinates. -/
private theorem mem_distinctFiberPowerLocus_of_injective
    (hT : Subsingleton ((BigFppfOver.toScheme B S hS).obj T))
    {g : T ⟶ (fiberPower f hf n).1} (hg : Function.Injective fun i ↦ g ≫ fiberPowerProjection f hf n
      i)
    (x : (BigFppfOver.toScheme B S hS).obj T) :
    (BigFppfOver.toScheme B S hS).map g x ∈ distinctFiberPowerLocus B S hS f hf ho hc n := by
  intro hx
  obtain ⟨⟨⟨i, j⟩, hij⟩, y, hy⟩ := Set.mem_iUnion.1 hx
  obtain ⟨l, hl⟩ := BigFppfOver.exists_factor_of_range_le (ho.rep.snd (fiberPowerPair f hf n i j))
    (ho.property_snd _) g (by rintro _ ⟨z, rfl⟩; exact ⟨y, by rw [hy, hT.elim x z]⟩)
  exact hij (hg ((exists_comp_snd_fiberPowerPair_iff f hf ho.rep n i j g).1 ⟨l, hl⟩))

/-- The coordinates of a morphism from a nonempty scheme to `W_n` are pairwise distinct. -/
theorem injective_comp_distinctFiberPowerCoord (hT : Nonempty ((BigFppfOver.toScheme B S hS).obj T))
    (g : T ⟶ distinctFiberPower B S hS f hf ho hc n) :
    Function.Injective fun i ↦ g ≫ distinctFiberPowerCoord B S hS f hf ho hc n i := by
  have h := injective_comp_fiberPowerProjection B S hS f hf ho hc hT 
    (g := g ≫ distinctFiberPowerι B S hS f hf ho hc n) fun x ↦ by
      rw [Functor.map_comp, Scheme.Hom.comp_apply]
      exact (range_map_distinctFiberPowerι B S hS f hf ho hc n).le ⟨_, rfl⟩
  simpa only [distinctFiberPowerCoord, Category.assoc] using h

/-- Morphisms `a₀, …, aₙ : T ⟶ U` with the same composite with `f` define a morphism to `W_n` if
every point of `T` lies in the image of a scheme with at most one point on which `a₀, …, aₙ` are
pairwise distinct. -/
theorem exists_lift_distinctFiberPower (g : yoneda.obj T ⟶ X) (a : Fin (n + 1) → (T ⟶ U))
    (ha : ∀ i, yoneda.map (a i) ≫ f = g)
    (hinj : ∀ x : (BigFppfOver.toScheme B S hS).obj T, ∃ (T' : BigFppfOver B S hS) (t : T' ⟶ T),
      Subsingleton ((BigFppfOver.toScheme B S hS).obj T') ∧
      x ∈ Set.range ((BigFppfOver.toScheme B S hS).map t) ∧ Function.Injective fun i ↦ t ≫ a i) :
    ∃ l : T ⟶ distinctFiberPower B S hS f hf ho hc n,
      ∀ i, l ≫ distinctFiberPowerCoord B S hS f hf ho hc n i = a i := by
  obtain ⟨m, hm⟩ := exists_fiberPower_lift f hf n g a ha
  obtain ⟨l, hl⟩ := BigFppfOver.exists_factor_of_range_le
    (distinctFiberPowerι B S hS f hf ho hc n)
    (isOpenImmersion_map_distinctFiberPowerι B S hS f hf ho hc n) m (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨T', t, hT', ⟨y, rfl⟩, ht⟩ := hinj x
      have h := mem_distinctFiberPowerLocus_of_injective B S hS f hf ho hc hT' (g := t ≫ m)
        (by simpa only [Category.assoc, hm] using ht) y
      rw [Functor.map_comp, Scheme.Hom.comp_apply] at h
      exact (range_map_distinctFiberPowerι B S hS f hf ho hc n).ge h)
  exact ⟨l, fun i ↦ by rw [distinctFiberPowerCoord, ← Category.assoc, hl, hm]⟩

variable (n)

/-- Let `P` be a property of morphisms of schemes that is stable under composition and holds for
open immersions. If `f : h_U ⟶ X` has `P`, then so do the projections `W_n ⟶ U`. -/
theorem property_map_distinctFiberPowerCoord (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    (hopen : @_root_.AlgebraicGeometry.IsOpenImmersion.{u} ≤ P)
    (hP : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f) (i : Fin (n + 1)) :
    P ((BigFppfOver.toScheme B S hS).map (distinctFiberPowerCoord B S hS f hf ho hc n i)) := by
  rw [distinctFiberPowerCoord, Functor.map_comp]
  exact P.comp_mem _ _ (hopen _ (isOpenImmersion_map_distinctFiberPowerι B S hS f hf ho hc n))
    (property_fiberPowerProjection f hf _ hP n i)

/-- If `f : h_U ⟶ X` is étale, then so is `W_n ⟶ X`. -/
theorem presheaf_etale_distinctFiberPowerHom
    (hf' : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf f) :
    (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf
      (distinctFiberPowerHom B S hS f hf ho hc n) := by
  have := isOpenImmersion_map_distinctFiberPowerι B S hS f hf ho hc n
  exact etale_comp_of_scheme B S hS _ _ (inferInstanceAs (Etale
    ((BigFppfOver.toScheme B S hS).map (distinctFiberPowerι B S hS f hf ho hc n))))
    (property_fiberPower f hf _ hf' n)

/-- If `U` and `f : h_U ⟶ X` are quasi-compact, then so is `W_n`. -/
theorem compactSpace_distinctFiberPower (hqc : IsQuasiCompact B S hS f)
    (hU : CompactSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj (distinctFiberPower B S hS f hf ho hc n)) := by
  have h (n : ℕ) : CompactSpace ((BigFppfOver.toScheme B S hS).obj (fiberPower f hf n).1) := by
    induction n with
    | zero => exact hU
    | succ n ih =>
      exact compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS
        ((hqc _ (isAlgebraicSpace_yoneda B S hS _) (isQuasiCompactSpace_yoneda_obj B S hS ih)
          _).of_iso B S hS
          (hf.isPullback (fiberPower f hf n).2).flip.isoPullback.symm)
  have := h n
  exact isCompact_iff_compactSpace.1 (isClopen_iUnion_of_finite
    fun ij : {ij : Fin (n + 1) × Fin (n + 1) // ij.1 ≠ ij.2} ↦
      isClopen_coordinateDiagonal B S hS f hf ho hc n ij.1.1 ij.1.2).compl.isClosed.isCompact

variable {n} in
/-- An injective map from the coordinates of `W_n` to those of `W_m` is given by a morphism
`W_m ⟶ W_n`. -/
theorem exists_comp_distinctFiberPowerCoord_eq {m : ℕ} (σ : Fin (n + 1) ↪ Fin (m + 1)) :
    ∃ s : distinctFiberPower B S hS f hf ho hc m ⟶ distinctFiberPower B S hS f hf ho hc n,
      ∀ i, s ≫ distinctFiberPowerCoord B S hS f hf ho hc n i = distinctFiberPowerCoord B S hS f hf
        ho hc m (σ i) := by
  refine exists_lift_distinctFiberPower B S hS f hf ho hc _
    (fun i ↦ distinctFiberPowerCoord B S hS f hf ho hc m (σ i))
    (fun i ↦ map_distinctFiberPowerCoord_comp B S hS f hf ho hc m (σ i)) fun x ↦ ?_
  have hx : x ∈ Set.range
    ((BigFppfOver.toScheme B S hS).map (schemePointRepresentative B S hS _ x).siteHom) :=
    ⟨IsLocalRing.closedPoint _, schemePointRepresentative_point B S hS _ x⟩
  exact ⟨_, _, subsingleton_toScheme_siteObject B S hS _ _, hx,
    (injective_comp_distinctFiberPowerCoord B S hS f hf ho hc
      (Set.range_nonempty_iff_nonempty.1 ⟨x, hx⟩) _).comp
      σ.injective⟩

/-! ### The action of the symmetric group -/

/-- The action of the symmetric group on `W_n` by permutation of the coordinates. -/
def distinctFiberPowerAut : Equiv.Perm (Fin (n + 1)) →* Aut
    (distinctFiberPower B S hS f hf ho hc n) :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (MonoidHom.toHomUnits
    { toFun := fun σ ↦ .of (exists_comp_distinctFiberPowerCoord_eq B S hS f hf ho hc
      (σ⁻¹ : Equiv.Perm _).toEmbedding).choose
      map_one' := End.ext (distinctFiberPower_hom_ext B S hS f hf ho hc n fun i ↦
        ((exists_comp_distinctFiberPowerCoord_eq B S hS f hf ho hc
          (1⁻¹ : Equiv.Perm (Fin (n + 1))).toEmbedding).choose_spec i).trans
          (Category.id_comp _).symm)
      map_mul' := fun σ τ ↦ End.ext (distinctFiberPower_hom_ext B S hS f hf ho hc n fun i ↦ by
        rw [End.mul_asHom, Category.assoc,
          (exists_comp_distinctFiberPowerCoord_eq B S hS f hf ho hc
            (σ⁻¹ : Equiv.Perm _).toEmbedding).choose_spec,
          (exists_comp_distinctFiberPowerCoord_eq B S hS f hf ho hc
            (τ⁻¹ : Equiv.Perm _).toEmbedding).choose_spec,
          (exists_comp_distinctFiberPowerCoord_eq B S hS f hf ho hc
            ((σ * τ)⁻¹ : Equiv.Perm _).toEmbedding).choose_spec, mul_inv_rev]
        rfl) })

/-- The `i`-th coordinate after the action of `σ` is the coordinate with the index `σ⁻¹ i`. -/
theorem distinctFiberPowerAut_comp_coord (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    (distinctFiberPowerAut B S hS f hf ho hc n σ).asIso.hom ≫ distinctFiberPowerCoord B S hS f hf ho
    hc n i =
      distinctFiberPowerCoord B S hS f hf ho hc n (σ⁻¹ i) :=
  (exists_comp_distinctFiberPowerCoord_eq B S hS f hf ho hc
    (σ⁻¹ : Equiv.Perm _).toEmbedding).choose_spec i

/-- The symmetric group acts on `W_n` over `X`. -/
theorem map_distinctFiberPowerAut_comp_hom (σ : Equiv.Perm (Fin (n + 1))) :
    yoneda.map (distinctFiberPowerAut B S hS f hf ho hc n σ).asIso.hom ≫ distinctFiberPowerHom B S
    hS f hf ho hc n =
      distinctFiberPowerHom B S hS f hf ho hc n := by
  rw [← map_distinctFiberPowerCoord_comp B S hS f hf ho hc n 0, ← Category.assoc,
    ← Functor.map_comp,
    distinctFiberPowerAut_comp_coord, map_distinctFiberPowerCoord_comp,
      map_distinctFiberPowerCoord_comp]

/-- The symmetric group acts freely on the morphisms from a nonempty scheme to `W_n`. -/
theorem injective_comp_distinctFiberPowerAut (hT : Nonempty ((BigFppfOver.toScheme B S hS).obj T))
    (g : T ⟶ distinctFiberPower B S hS f hf ho hc n) :
    Function.Injective fun σ ↦ g ≫ (distinctFiberPowerAut B S hS f hf ho hc n σ).asIso.hom := by
  intro σ τ h
  refine inv_injective (Equiv.ext fun i ↦ injective_comp_distinctFiberPowerCoord B S hS f hf ho hc
    hT g ?_)
  have hi := congrArg (· ≫ distinctFiberPowerCoord B S hS f hf ho hc n i) h
  simpa only [Category.assoc, distinctFiberPowerAut_comp_coord] using hi

/-- Let `T` be a scheme with exactly one point and let `a, b : T ⟶ W_n` have the same image in `X`.
Then `a` and `b` are conjugate under the symmetric group, or the morphism from `T` to `X` lifts to
`W_{n + 1}`. -/
theorem exists_distinctFiberPowerAut_eq_or_exists_lift
    (hT : Subsingleton ((BigFppfOver.toScheme B S hS).obj T))
    (hT' : Nonempty ((BigFppfOver.toScheme B S hS).obj T))
    (a b : T ⟶ distinctFiberPower B S hS f hf ho hc n)
    (hab : yoneda.map a ≫ distinctFiberPowerHom B S hS f hf ho hc n =
      yoneda.map b ≫ distinctFiberPowerHom B S hS f hf ho hc n) :
    (∃ σ, a ≫ (distinctFiberPowerAut B S hS f hf ho hc n σ).asIso.hom = b) ∨
    ∃ l : T ⟶ distinctFiberPower B S hS f hf ho hc (n + 1),
      yoneda.map l ≫ distinctFiberPowerHom B S hS f hf ho hc (n + 1) =
        yoneda.map a ≫ distinctFiberPowerHom B S hS f hf ho hc n := by
  have ha := injective_comp_distinctFiberPowerCoord B S hS f hf ho hc hT' a
  have hcomp (c : T ⟶ distinctFiberPower B S hS f hf ho hc n) (i : Fin (n + 1)) :
      yoneda.map (c ≫ distinctFiberPowerCoord B S hS f hf ho hc n i) ≫ f =
        yoneda.map c ≫ distinctFiberPowerHom B S hS f hf ho hc n := by
    rw [Functor.map_comp, Category.assoc, map_distinctFiberPowerCoord_comp]
  by_cases h : ∀ i, ∃ j, a ≫ distinctFiberPowerCoord B S hS f hf ho hc n j =
      b ≫ distinctFiberPowerCoord B S hS f hf ho hc n i
  · choose c hc' using h
    have hc'' : Function.Injective c := fun i j hij ↦
      injective_comp_distinctFiberPowerCoord B S hS f hf ho hc hT' b (by
        simp only [← hc', hij])
    refine .inl ⟨(Equiv.ofBijective c (Finite.injective_iff_bijective.1 hc''))⁻¹,
      distinctFiberPower_hom_ext B S hS f hf ho hc n fun i ↦ ?_⟩
    rw [Category.assoc, distinctFiberPowerAut_comp_coord, inv_inv]
    exact hc' i
  · obtain ⟨i, hi⟩ := not_forall.1 h
    obtain ⟨l, hl⟩ := exists_lift_distinctFiberPower B S hS f hf ho hc (n := n + 1)
      (yoneda.map a ≫ distinctFiberPowerHom B S hS f hf ho hc n)
      (Fin.cons (b ≫ distinctFiberPowerCoord B S hS f hf ho hc n i)
        fun j ↦ a ≫ distinctFiberPowerCoord B S hS f hf ho hc n j)
      (Fin.cases ((hcomp b i).trans hab.symm) (hcomp a)) fun x ↦ ⟨T, 𝟙 T, hT, ⟨x, by simp⟩, by
        simpa only [Category.id_comp] using
          Fin.cons_injective_of_injective (by rintro ⟨j, hj⟩; exact hi ⟨j, hj⟩) ha⟩
    refine .inr ⟨l, ?_⟩
    rw [← map_distinctFiberPowerCoord_comp B S hS f hf ho hc (n + 1) 0, ← Category.assoc,
      ← Functor.map_comp, hl]
    exact (hcomp b i).trans hab.symm

end AlgebraicGeometry.Space

end
