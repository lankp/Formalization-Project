/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# The bar resolution of an adjunction

Let `F ⊣ U` be an adjunction, with `F : 𝔄 ⥤ 𝔅` and `𝔅` preadditive, and let `X` be an object of
`𝔅`.  The comonad `F U` on `𝔅` gives the (unnormalized) bar resolution of `X`
([Wei94, §8.6.12]): the chain complex with terms `(F U)^{n+1} X`, whose differential is the
alternating sum of the face maps of the simplicial object `(F U)^{•+1} X`, augmented to `X` by
the counit.  The unit of the adjunction is a contracting homotopy of the augmented complex after
applying `U`.

The complex is defined by recursion: with `B₀ = X` and `Bₙ₊₁ = F (U Bₙ)`, the differentials
`dₙ : Bₙ₊₁ ⟶ Bₙ` are `d₀ = ε_X` and `dₙ₊₁ = ε_{Bₙ₊₁} - F (U dₙ)`.  Unfolding the recursion,
`dₙ = ∑ i, (-1) ^ i • (F U)^i ε_{(F U)^{n-i} X}`, the alternating sum of the faces.

## Main definitions

* `CategoryTheory.Adjunction.barObj`: the objects `Bₙ = (F U)^n X`.
* `CategoryTheory.Adjunction.barD`: the maps `dₙ : Bₙ₊₁ ⟶ Bₙ`.
* `CategoryTheory.Adjunction.barComplex`: the bar resolution, with `Bₙ₊₁` in degree `n`.
* `CategoryTheory.Adjunction.barAugmentation`: its augmentation to `X` in degree `0`.
* `CategoryTheory.Adjunction.barHomotopyEquiv`: after applying `U`, the augmentation is a
  homotopy equivalence.

## Main results

* `CategoryTheory.Adjunction.barD_comp_barD`: `dₙ₊₁ ≫ dₙ = 0`.
* `CategoryTheory.Adjunction.barUnit_comp_map_barD_succ`: the unit is a contracting homotopy.
* `CategoryTheory.Adjunction.mapBarUnit_comp_map_barD_zero`,
  `CategoryTheory.Adjunction.mapBarUnit_comp_map_barD_succ`: the contracting homotopy under a
  functor compatible with the adjunction.
* `CategoryTheory.Adjunction.projective_barObj_succ`: the terms are projective when `U X` is
  projective and `F` and `F ⋙ U` preserve projective objects.
* `CategoryTheory.Adjunction.quasiIso_barAugmentation`: for abelian categories and `U` exact
  and conservative, the augmentation is a quasi-isomorphism.

* `CategoryTheory.Adjunction.quasiIso_map_barAugmentation`: the bar resolution stays a
  resolution under a functor compatible with the adjunction.

## References

* [Wei94] C. A. Weibel, *An introduction to homological algebra*, §8.6.12.

## Tags

bar resolution, cotriple resolution, comonad
-/

@[expose] public section

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory.Adjunction

variable {𝔄 𝔅 : Type*} [Category 𝔄] [Category 𝔅]

section Objects

variable (F : 𝔄 ⥤ 𝔅) (U : 𝔅 ⥤ 𝔄)

/-- The objects `Bₙ = (F U)^n X` of the augmented bar resolution of `X`: `B₀ = X` and
`Bₙ₊₁ = F (U Bₙ)`. -/
def barObj (X : 𝔅) : ℕ → 𝔅
  | 0 => X
  | n + 1 => F.obj (U.obj (barObj X n))

/-- The object of index `0` of the augmented bar resolution of `X` is `X`. -/
@[simp]
lemma barObj_zero (X : 𝔅) : barObj F U X 0 = X :=
  rfl

/-- The object of index `n + 1` of the augmented bar resolution of `X` is `F (U Bₙ)`, where `Bₙ` is
the object of index `n`. -/
lemma barObj_succ (X : 𝔅) (n : ℕ) : barObj F U X (n + 1) = F.obj (U.obj (barObj F U X n)) :=
  rfl

/-- If `U X` is projective and `F ⋙ U` preserves projective objects, then `U Bₙ` is projective
for every term `Bₙ` of the augmented bar resolution of `X`. -/
lemma projective_obj_barObj [(F ⋙ U).PreservesProjectiveObjects] (X : 𝔅) [Projective (U.obj X)]
    (n : ℕ) : Projective (U.obj (barObj F U X n)) := by
  induction n with
  | zero => exact ‹_›
  | succ n ih => exact (F ⋙ U).projective_obj_of_projective ih

/-- If `U X` is projective and `F` and `F ⋙ U` preserve projective objects, then the terms
`Bₙ₊₁` of the bar resolution of `X` are projective. -/
lemma projective_barObj_succ [F.PreservesProjectiveObjects] [(F ⋙ U).PreservesProjectiveObjects]
    (X : 𝔅) [Projective (U.obj X)] (n : ℕ) : Projective (barObj F U X (n + 1)) :=
  F.projective_obj_of_projective (projective_obj_barObj F U X n)

end Objects

variable {F : 𝔄 ⥤ 𝔅} {U : 𝔅 ⥤ 𝔄} (adj : F ⊣ U) (X : 𝔅)

/-- The counit `ε : F (U Bₙ) ⟶ Bₙ`, as a morphism `Bₙ₊₁ ⟶ Bₙ`. -/
def barCounit (n : ℕ) : barObj F U X (n + 1) ⟶ barObj F U X n :=
  adj.counit.app (barObj F U X n)

/-- The image `F (U f) : Bₘ₊₁ ⟶ Bₙ₊₁` of a morphism `f : Bₘ ⟶ Bₙ`. -/
def barMap {X : 𝔅} {m n : ℕ} (f : barObj F U X m ⟶ barObj F U X n) :
    barObj F U X (m + 1) ⟶ barObj F U X (n + 1) :=
  F.map (U.map f)

/-- The unit `η : U Bₙ ⟶ U (F (U Bₙ))`, as a morphism `U Bₙ ⟶ U Bₙ₊₁`. -/
def barUnit (n : ℕ) : U.obj (barObj F U X n) ⟶ U.obj (barObj F U X (n + 1)) :=
  adj.unit.app (U.obj (barObj F U X n))

variable {X}

/-- The counit is natural for the morphisms `f : Bₘ ⟶ Bₙ` between the objects of the augmented bar
resolution: `F (U f)` followed by the counit of `Bₙ` is the counit of `Bₘ` followed by `f`. -/
@[reassoc]
lemma barMap_comp_barCounit {m n : ℕ} (f : barObj F U X m ⟶ barObj F U X n) :
    barMap f ≫ adj.barCounit X n = adj.barCounit X m ≫ f :=
  adj.counit.naturality f

/-- The map `f ↦ F (U f)` on the morphisms between the objects `Bₙ` of the augmented bar resolution
is compatible with composition. -/
lemma barMap_comp {l m n : ℕ} (f : barObj F U X l ⟶ barObj F U X m)
    (g : barObj F U X m ⟶ barObj F U X n) : barMap (f ≫ g) = barMap f ≫ barMap g :=
  (congrArg F.map (U.map_comp f g)).trans (F.map_comp _ _)

/-- The unit is natural for the morphisms `f : Bₘ ⟶ Bₙ` between the objects of the augmented bar
resolution: the unit at `U Bₘ` followed by `U (F (U f))` is `U f` followed by the unit at `U Bₙ`. -/
@[reassoc]
lemma barUnit_comp_map_barMap {m n : ℕ} (f : barObj F U X m ⟶ barObj F U X n) :
    adj.barUnit X m ≫ U.map (barMap f) = U.map f ≫ adj.barUnit X n :=
  (adj.unit.naturality (U.map f)).symm

variable (X)

/-- The triangle identity at the object `Bₙ` of the augmented bar resolution: the unit at `U Bₙ`
followed by the image under `U` of the counit at `Bₙ` is the identity of `U Bₙ`. -/
@[reassoc (attr := simp)]
lemma barUnit_comp_map_barCounit (n : ℕ) :
    adj.barUnit X n ≫ U.map (adj.barCounit X n) = 𝟙 _ :=
  adj.right_triangle_components _

section Preadditive

variable [Preadditive 𝔅]

/-- If `X ↦ F (U X)` preserves zero morphisms, the map `f ↦ F (U f)` on the morphisms between the
objects `Bₙ` of the augmented bar resolution sends `0` to `0`. -/
lemma barMap_zero [(U ⋙ F).PreservesZeroMorphisms] (m n : ℕ) :
    barMap (0 : barObj F U X m ⟶ barObj F U X n) = 0 :=
  (U ⋙ F).map_zero _ _

/-- The differentials `dₙ : Bₙ₊₁ ⟶ Bₙ` of the augmented bar resolution: `d₀` is the counit and
`dₙ₊₁ = ε_{Bₙ₊₁} - F (U dₙ)`. -/
def barD : ∀ n : ℕ, barObj F U X (n + 1) ⟶ barObj F U X n
  | 0 => adj.barCounit X 0
  | n + 1 => adj.barCounit X (n + 1) - barMap (barD n)

/-- The differential `B₁ ⟶ B₀` of the augmented bar resolution is the counit `F (U X) ⟶ X`. -/
lemma barD_zero : adj.barD X 0 = adj.barCounit X 0 :=
  rfl

/-- The recursion for the differentials `dₙ : Bₙ₊₁ ⟶ Bₙ` of the augmented bar resolution: `dₙ₊₁` is
the counit at `Bₙ₊₁` minus `F (U dₙ)`. -/
lemma barD_succ (n : ℕ) :
    adj.barD X (n + 1) = adj.barCounit X (n + 1) - barMap (adj.barD X n) :=
  rfl

variable [(U ⋙ F).PreservesZeroMorphisms]

/-- Two successive differentials of the augmented bar resolution compose to zero, if `X ↦ F (U X)`
preserves zero morphisms. -/
lemma barD_comp_barD (n : ℕ) : adj.barD X (n + 1) ≫ adj.barD X n = 0 := by
  induction n with
  | zero => rw [barD_succ, barD_zero, Preadditive.sub_comp, barMap_comp_barCounit, sub_self]
  | succ n ih =>
    have h : barMap (adj.barD X (n + 1)) ≫ adj.barD X (n + 1) =
        adj.barCounit X (n + 2) ≫ adj.barD X (n + 1) := by
      nth_rewrite 2 [barD_succ adj X n]
      rw [Preadditive.comp_sub, barMap_comp_barCounit, ← barMap_comp, ih, barMap_zero, sub_zero]
    rw [barD_succ adj X (n + 1), Preadditive.sub_comp, h, sub_self]

/-- The bar resolution of `X` for the adjunction `F ⊣ U`: the chain complex with `(F U)^{n+1} X`
in degree `n` and the alternating sum of the face maps as differential. -/
def barComplex : ChainComplex 𝔅 ℕ :=
  ChainComplex.of (fun n ↦ barObj F U X (n + 1)) (fun n ↦ adj.barD X (n + 1))
    fun n ↦ adj.barD_comp_barD X (n + 1)

/-- The term of degree `n` of the bar resolution of `X` is the object `Bₙ₊₁ = (F U)^(n + 1) X` of
the augmented bar resolution. -/
lemma barComplex_X (n : ℕ) : (adj.barComplex X).X n = barObj F U X (n + 1) :=
  rfl

/-- The differential of the bar resolution of `X` from degree `n + 1` to degree `n` is the
differential `Bₙ₊₂ ⟶ Bₙ₊₁` of the augmented bar resolution. -/
@[simp]
lemma barComplex_d (n : ℕ) : (adj.barComplex X).d (n + 1) n = adj.barD X (n + 1) :=
  ChainComplex.of_d (fun n ↦ barObj F U X (n + 1)) (fun n ↦ adj.barD X (n + 1)) n

variable [HasZeroObject 𝔅]

/-- The augmentation of the bar resolution: the counit `F (U X) ⟶ X` in degree `0`. -/
def barAugmentation : adj.barComplex X ⟶ (ChainComplex.single₀ 𝔅).obj X :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨adj.barD X 0, (congrArg (· ≫ adj.barD X 0) (adj.barComplex_d X 0)).trans
      (adj.barD_comp_barD X 0)⟩

/-- The augmentation of the bar resolution of `X` is, in degree `0`, the differential `B₁ ⟶ B₀ = X`
of the augmented bar resolution. -/
@[simp]
lemma barAugmentation_f_zero : (adj.barAugmentation X).f 0 = adj.barD X 0 :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end Preadditive

section Homotopy

variable [Preadditive 𝔅]

/-- The unit is a contracting homotopy in degree `0`: `η ≫ U d₀ = 𝟙`. -/
lemma barUnit_comp_map_barD_zero : adj.barUnit X 0 ≫ U.map (adj.barD X 0) = 𝟙 _ :=
  adj.barUnit_comp_map_barCounit X 0

/-- The unit is a contracting homotopy of the augmented bar resolution after applying `U`:
`ηₙ₊₁ ≫ U dₙ₊₁ + U dₙ ≫ ηₙ = 𝟙`. -/
lemma barUnit_comp_map_barD_succ [Preadditive 𝔄] [U.Additive] (n : ℕ) :
    adj.barUnit X (n + 1) ≫ U.map (adj.barD X (n + 1)) =
      𝟙 _ - U.map (adj.barD X n) ≫ adj.barUnit X n := by
  rw [barD_succ, U.map_sub, Preadditive.comp_sub, barUnit_comp_map_barCounit,
    barUnit_comp_map_barMap]

variable [Preadditive 𝔄] [U.Additive] [(U ⋙ F).PreservesZeroMorphisms]

/-- The unit `U Bₙ₊₁ ⟶ U Bₙ₊₂`, as a morphism from the term of degree `n` to the term of degree
`n + 1` of the image under `U` of the bar resolution. -/
def barHomotopyHom (n : ℕ) :
    ((U.mapHomologicalComplex _).obj (adj.barComplex X)).X n ⟶
      ((U.mapHomologicalComplex _).obj (adj.barComplex X)).X (n + 1) :=
  adj.barUnit X (n + 1)

private lemma barHomotopyHom_comp_d (n : ℕ) :
    adj.barHomotopyHom X n ≫
        ((U.mapHomologicalComplex _).obj (adj.barComplex X)).d (n + 1) n =
      𝟙 _ - U.map (adj.barD X n) ≫ adj.barUnit X n :=
  (congrArg (adj.barUnit X (n + 1) ≫ ·)
    (congrArg U.map (adj.barComplex_d X n))).trans (adj.barUnit_comp_map_barD_succ X n)

private lemma d_comp_barHomotopyHom (n : ℕ) :
    ((U.mapHomologicalComplex _).obj (adj.barComplex X)).d (n + 1) n ≫ adj.barHomotopyHom X n +
      adj.barHomotopyHom X (n + 1) ≫
        ((U.mapHomologicalComplex _).obj (adj.barComplex X)).d (n + 2) (n + 1) = 𝟙 _ := by
  rw [adj.barHomotopyHom_comp_d X (n + 1), Functor.mapHomologicalComplex_obj_d, barComplex_d]
  exact add_sub_cancel _ _

variable [HasZeroObject 𝔄]

/-- The section of the image under `U` of the augmentation, given by the unit
`U X ⟶ U (F (U X))`. -/
def barSection :
    (ChainComplex.single₀ 𝔄).obj (U.obj X) ⟶
      (U.mapHomologicalComplex _).obj (adj.barComplex X) :=
  (ChainComplex.fromSingle₀Equiv _ _).symm (adj.barUnit X 0)

/-- The section of the image under `U` of the augmentation of the bar resolution is, in degree `0`,
the unit `U X ⟶ U (F (U X))`. -/
lemma barSection_f_zero : (adj.barSection X).f 0 = adj.barUnit X 0 :=
  ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _

variable [HasZeroObject 𝔅]

/-- The image under `U` of the augmentation of the bar resolution, as a morphism to `U X` in
degree `0`. -/
def mapBarAugmentation :
    (U.mapHomologicalComplex _).obj (adj.barComplex X) ⟶
      (ChainComplex.single₀ 𝔄).obj (U.obj X) :=
  (U.mapHomologicalComplex _).map (adj.barAugmentation X) ≫
    (HomologicalComplex.singleMapHomologicalComplex U (ComplexShape.down ℕ) 0).hom.app X

/-- The image under `U` of the augmentation of the bar resolution of `X`, as a morphism to `U X` in
degree `0`, is in that degree the image under `U` of the differential `B₁ ⟶ B₀ = X`. -/
lemma mapBarAugmentation_f_zero : (adj.mapBarAugmentation X).f 0 = U.map (adj.barD X 0) := by
  simp only [mapBarAugmentation, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    barAugmentation_f_zero, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv]
  exact (congrArg (U.map (adj.barD X 0) ≫ ·) ((comp_id _).trans (U.map_id _))).trans (comp_id _)

/-- The morphism from `U X` in degree `0` to the image under `U` of the bar resolution of `X`, given
by the unit, is a section of the image under `U` of the augmentation. -/
lemma barSection_comp_mapBarAugmentation :
    adj.barSection X ≫ adj.mapBarAugmentation X = 𝟙 _ :=
  HomologicalComplex.from_single_hom_ext <| (HomologicalComplex.comp_f _ _ 0).trans <|
    (congrArg₂ (· ≫ ·) (adj.barSection_f_zero X) (adj.mapBarAugmentation_f_zero X)).trans
      (adj.barUnit_comp_map_barD_zero X)

private lemma barHomotopyHom_comp_d_zero :
    adj.barHomotopyHom X 0 ≫ ((U.mapHomologicalComplex _).obj (adj.barComplex X)).d 1 0 +
      (adj.mapBarAugmentation X ≫ adj.barSection X).f 0 = 𝟙 _ :=
  (congrArg₂ (· + ·) (adj.barHomotopyHom_comp_d X 0)
    ((HomologicalComplex.comp_f _ _ 0).trans
      (congrArg₂ (· ≫ ·) (adj.mapBarAugmentation_f_zero X) (adj.barSection_f_zero X)))).trans
    (sub_add_cancel _ _)

private lemma mapBarAugmentation_f_succ (n : ℕ) : (adj.mapBarAugmentation X).f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 _ (n + 1)
    (Nat.succ_ne_zero n)).eq_of_tgt _ _

/-- After applying `U`, the identity of the bar resolution is homotopic to the projection to
`U X` followed by its section: the homotopy is the unit of the adjunction. -/
def barHomotopy :
    Homotopy (𝟙 ((U.mapHomologicalComplex _).obj (adj.barComplex X)))
      (adj.mapBarAugmentation X ≫ adj.barSection X) where
  hom i j := if h : i + 1 = j then
    adj.barHomotopyHom X i ≫ (HomologicalComplex.XIsoOfEq _ h).hom else 0
  zero i j hij := dite_eq_right hij
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
      simpa using (adj.barHomotopyHom_comp_d_zero X).symm
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simpa [mapBarAugmentation_f_succ] using (adj.d_comp_barHomotopyHom X n).symm

/-- After applying `U`, the augmentation of the bar resolution is a homotopy equivalence: the
augmented bar resolution is split exact. -/
def barHomotopyEquiv :
    HomotopyEquiv ((U.mapHomologicalComplex _).obj (adj.barComplex X))
      ((ChainComplex.single₀ 𝔄).obj (U.obj X)) where
  hom := adj.mapBarAugmentation X
  inv := adj.barSection X
  homotopyHomInvId := (adj.barHomotopy X).symm
  homotopyInvHomId := Homotopy.ofEq (adj.barSection_comp_mapBarAugmentation X)

end Homotopy

section Abelian

variable {𝔄 𝔅 : Type*} [Category 𝔄] [Category 𝔅] [Abelian 𝔄] [Abelian 𝔅] {F : 𝔄 ⥤ 𝔅}
  {U : 𝔅 ⥤ 𝔄} (adj : F ⊣ U) [U.Additive] [(U ⋙ F).PreservesZeroMorphisms]

/-- For abelian categories and `U` exact and conservative, the augmentation of the bar resolution
of `X` is a quasi-isomorphism: the bar resolution is a resolution of `X`. -/
theorem quasiIso_barAugmentation [U.PreservesHomology] [U.ReflectsIsomorphisms] (X : 𝔅) :
    QuasiIso (adj.barAugmentation X) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology (adj.barAugmentation X) U]
  have : QuasiIso (adj.mapBarAugmentation X) :=
    inferInstanceAs (QuasiIso (adj.barHomotopyEquiv X).hom)
  exact (quasiIso_iff_comp_right _ _).1 this

/-- The bar resolution of `X` stays a resolution under a functor `H` that is compatible with
the adjunction: if `H ⋙ V ≅ U ⋙ G` with `V` exact and conservative and `G` additive, then `H`
sends the augmentation of the bar resolution to a quasi-isomorphism, since the contracting
homotopy lives after `U`. -/
theorem quasiIso_map_barAugmentation {𝔄' 𝔅' : Type*} [Category 𝔄'] [Category 𝔅'] [Abelian 𝔄']
    [Abelian 𝔅'] (H : 𝔅 ⥤ 𝔅') (V : 𝔅' ⥤ 𝔄') (G : 𝔄 ⥤ 𝔄') [H.Additive] [V.Additive]
    [G.Additive] [V.PreservesHomology] [V.ReflectsIsomorphisms] (e : H ⋙ V ≅ U ⋙ G) (X : 𝔅) :
    QuasiIso ((H.mapHomologicalComplex _).map (adj.barAugmentation X)) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ V]
  have h1 : QuasiIso ((G.mapHomologicalComplex _).map (adj.mapBarAugmentation X)) :=
    inferInstanceAs (QuasiIso (G.mapHomotopyEquiv (adj.barHomotopyEquiv X)).hom)
  have h2 : QuasiIso ((G.mapHomologicalComplex _).map
      ((U.mapHomologicalComplex _).map (adj.barAugmentation X))) := by
    rw [mapBarAugmentation, Functor.map_comp] at h1
    exact (quasiIso_iff_comp_right _ _).1 h1
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    ((NatIso.mapHomologicalComplex e _).app _) ((NatIso.mapHomologicalComplex e _).app _)
    ?_)).2 h2
  exact ((NatIso.mapHomologicalComplex e (ComplexShape.down ℕ)).hom.naturality
    (adj.barAugmentation X)).symm

end Abelian

section MapHomotopy

variable {𝔄 𝔅 𝔄' 𝔅' : Type*} [Category 𝔄] [Category 𝔅] [Category 𝔄'] [Category 𝔅']
  {F : 𝔄 ⥤ 𝔅} {U : 𝔅 ⥤ 𝔄} (adj : F ⊣ U) {H : 𝔅 ⥤ 𝔅'} {V : 𝔅' ⥤ 𝔄'} {G : 𝔄 ⥤ 𝔄'}
  (e : H ⋙ V ≅ U ⋙ G) (X : 𝔅)

/-- The contracting homotopy of the bar resolution of `X`, given by the unit after applying `U`,
under a functor `H` with `H ⋙ V ≅ U ⋙ G`: the morphisms `V (H Bₙ) ⟶ V (H Bₙ₊₁)`. -/
def mapBarUnit (n : ℕ) :
    V.obj (H.obj (barObj F U X n)) ⟶ V.obj (H.obj (barObj F U X (n + 1))) :=
  e.hom.app _ ≫ G.map (adj.barUnit X n) ≫ e.inv.app _

/-- `mapBarUnit` is the image of the unit under `G`, carried over by `e`. -/
lemma mapBarUnit_eq (n : ℕ) :
    adj.mapBarUnit e X n = e.hom.app _ ≫ G.map (adj.barUnit X n) ≫ e.inv.app _ :=
  rfl

variable [Preadditive 𝔅]

/-- Let `H` be a functor with `H ⋙ V ≅ U ⋙ G`. The morphism `V (H B₀) ⟶ V (H B₁)` given by the unit
is a section of the image under `V ∘ H` of the differential `B₁ ⟶ B₀` of the augmented bar
resolution. -/
lemma mapBarUnit_comp_map_barD_zero :
    adj.mapBarUnit e X 0 ≫ V.map (H.map (adj.barD X 0)) = 𝟙 _ := by
  have h := e.inv.naturality (adj.barD X 0)
  have h' := (G.map_comp _ _).symm.trans
    ((congrArg G.map (adj.barUnit_comp_map_barD_zero X)).trans (G.map_id _))
  exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) ((assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h.symm).trans ((assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h').trans (id_comp _)))))).trans (e.hom_inv_id_app _))

variable [Preadditive 𝔄] [Preadditive 𝔄'] [U.Additive] [G.Additive]

/-- Let `H` be a functor with `H ⋙ V ≅ U ⋙ G`, where `U` and `G` are additive. The morphisms
`sₙ : V (H Bₙ) ⟶ V (H Bₙ₊₁)` given by the unit satisfy the relation of a contracting homotopy for
the images under `V ∘ H` of the differentials `dₙ : Bₙ₊₁ ⟶ Bₙ` of the augmented bar resolution:
`sₙ₊₁` followed by the image of `dₙ₊₁` is the identity minus the image of `dₙ` followed by `sₙ`. -/
lemma mapBarUnit_comp_map_barD_succ (n : ℕ) :
    adj.mapBarUnit e X (n + 1) ≫ V.map (H.map (adj.barD X (n + 1))) =
      𝟙 _ - V.map (H.map (adj.barD X n)) ≫ adj.mapBarUnit e X n := by
  have h := e.inv.naturality (adj.barD X (n + 1))
  have h₂ := e.hom.naturality (adj.barD X n)
  have h' := (G.map_comp _ _).symm.trans (congrArg G.map (adj.barUnit_comp_map_barD_succ X n))
  rw [G.map_sub, G.map_id, G.map_comp] at h'
  have h₃ : adj.mapBarUnit e X (n + 1) ≫ V.map (H.map (adj.barD X (n + 1))) =
      e.hom.app _ ≫ (G.map (adj.barUnit X (n + 1)) ≫ G.map (U.map (adj.barD X (n + 1)))) ≫
        e.inv.app _ :=
    (assoc _ _ _).trans (congrArg (_ ≫ ·) ((assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h.symm).trans (assoc _ _ _).symm)))
  have h₄ : V.map (H.map (adj.barD X n)) ≫ adj.mapBarUnit e X n =
      e.hom.app _ ≫ (G.map (U.map (adj.barD X n)) ≫ G.map (adj.barUnit X n)) ≫ e.inv.app _ :=
    (assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (by simp only [assoc, Functor.comp_map]))
  rw [h₃, h₄, h', Preadditive.sub_comp, Preadditive.comp_sub]
  exact congrArg (· - _) ((congrArg (_ ≫ ·) (id_comp _)).trans (e.hom_inv_id_app _))

end MapHomotopy

end CategoryTheory.Adjunction
