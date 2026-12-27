/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.Calculus
public import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.CommSq

/-!
# Base-change morphisms as mates (GL26 §7.2)

E. Guisado Villalgordo and P. Lank, *Relative Fourier--Mukai theory for algebraic spaces* (GL26),
§7.2, in abstract form.

## Main definitions
The definitions are in `CategoricalPreliminaries/Defs.lean`, the vocabulary of the statements:
`PullPushData S`, a category of spaces `S`, a category `obj X` for every space, a contravariant
pseudofunctor `pull` (`L(-)^*`) and a covariant pseudofunctor `push` (`R(-)_*`) given by values,
composition and unit isomorphisms with the pseudofunctor axioms, adjunctions `Lf^* ⊣ Rf_*`, and
the conjugacy of the structure isomorphisms of `pull` and `push` (Lipman (3.6.2); in GL26 this is
Lemma 2.13, `lem:spacey_Lipman_Hashimoto`).  A commutative square of GL26 (diagram
`diag:abstract_base_change`: `p : X ⟶ Z`, `q : Z' ⟶ Z`, `p' : X' ⟶ Z'`, `q' : X' ⟶ X`,
`p ∘ q' = q ∘ p'`) is Mathlib's `CommSq p' q' q p`, i.e. `p' ≫ q = q' ≫ p`.  For such a square
`lam` and `rho` (`λ_□`, `ρ_□`), `theta` (`θ_□`, Lemma-Definition 7.13 (2)), `xi` (`ξ_□`,
Definition 7.14) and `beta` (`β_□`, Lemma-Definition 7.15 (1)) are there too; this file defines
`thetaLeftMate`, `betaLeftMate` and `pushComp'`.

## Main results
* **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`): `conjugateEquiv_lam`, the
isomorphisms
  `λ_□` (`lam`) and `ρ_□` (`rho`) are conjugate.
* **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`): `theta` (right mate of `λ_□`),
  `thetaLeftMate` (left mate of `ρ_□`), and `thetaLeftMate_eq_theta`: they agree.
* **Definition 7.14** (`def:lower_star_upper_cross_bc`): `xi`, the right conjugate of `θ_□` for
  given right adjoints `Rp_* ⊣ p^×`, `Rp'_* ⊣ (p')^×`; `isIso_xi`, `isIso_theta_of_isIso_xi`.
* **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`): `beta` (right mate of `θ_□⁻¹`),
  `betaLeftMate` (left mate of `ξ_□⁻¹`), and `betaLeftMate_eq_beta`: they agree.
* **Lemma 7.17** (`lem:base_change_mates_pasting`): `theta_vert_comp` (item (1), the `^*`-`_*`
  maps, by description (1) of 7.13 and the associativity of `push`) and `xi_vert_comp` (item (2),
  the `_*`-`^×` maps): compatibility with horizontal pasting.
* Lemma 7.11(1), inverse formula: `FourierMukai.CategoricalPreliminaries.conjugateEquiv_inv_eq_inv`
  (`FourierMukai/CategoricalPreliminaries/Mates/Calculus.lean`).

Non-vacuity: `constPullPushData S C` (every space ↦ a fixed category `C`, `pull = push = 𝟭`,
identity adjunctions) satisfies all axioms, for an arbitrary `S`, and has invertible `θ_□` for every
square (`constPullPushData_isIso_theta`); `Adjunction.id` supplies the right adjoints `f^×`.

Everything is proved from Mathlib and `FourierMukai/CategoricalPreliminaries/Mates/Basic.lean`,
`FourierMukai/CategoricalPreliminaries/Mates/Calculus.lean`.

## Implementation notes
* Abstract setting: the derived categories, the functors and Lemma 2.13 are replaced by the data
  and the axiom `conj_comp` of `PullPushData`; the results are the categorical content of §7.2.
  Mathlib's `Pseudofunctor (LocallyDiscrete S) Cat` is not used (see `PullPushData`).
* The right adjoints `f^×` exist only for some `f` in [GL26] (proper ones); here they are arguments
  of `xi`, `beta` and `xi_vert_comp` rather than part of `PullPushData`.
* Mathlib composes functors diagrammatically and writes the associators of `Cat` explicitly: GL26's
  `L(p')^*Lq^*` is `pull q ⋙ pull p'`, etc.  "Under the canonical pseudofunctorial identifications"
  in 7.17 is made explicit by whiskering with `pullComp`/`pushComp`.
* Lemma 7.8 (`lem:mates_double_cat_iso`, `FourierMukai/CategoricalPreliminaries/Mates/Double.lean`)
  is stated for a strict 2-category with objects in one universe; for the functors of a
  `PullPushData`, between categories in arbitrary universes, its content (the right mate of a
  pasting is the pasting of the right mates) is Mathlib's `mateEquiv_hcomp`, `mateEquiv_vcomp`,
  `conjugateEquiv_mateEquiv_vcomp` and `mateEquiv_conjugateEquiv_vcomp`, which the proofs of
  Lemma 7.17 use.

## References

* [GL26, §7.2: Lemma 7.12, Lemma-Definition 7.13, Definition 7.14, Lemma-Definition 7.15, Lemma
  7.17, Remark 7.23 (1)]
-/

@[expose] public section

namespace FourierMukai

namespace CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-- Naturality of the right mate in the two vertical functors: whiskering the left 2-cell by
`a : G' ⟶ G` on top and `b : H ⟶ H'` at the bottom whiskers its right mate by `a` and `b`.
(A special case of Mathlib's `mateEquiv_vcomp` with identity adjunctions; proved directly from the
componentwise formula `mate_app` of `FourierMukai/CategoricalPreliminaries/Mates/Basic.lean`.) -/
lemma mateEquiv_whisker {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
    {G G' : A ⥤ C} {H H' : B ⥤ D}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (a : G' ⟶ G) (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (b : H ⟶ H') :
    (mateEquiv adj₁ adj₂ (whiskerRight a L₂ ≫ α ≫ whiskerLeft L₁ b) : R₁ ⋙ G' ⟶ H' ⋙ R₂) =
      whiskerLeft R₁ a ≫ (mateEquiv adj₁ adj₂ α : R₁ ⋙ G ⟶ H ⋙ R₂) ≫ whiskerRight b R₂ := by
  rw [← mate_eq_mateEquiv, ← mate_eq_mateEquiv]
  ext d
  simp only [mate_app, NatTrans.comp_app, whiskerRight_app, whiskerLeft_app,
    Functor.map_comp, Category.assoc, Functor.comp_obj]
  rw [← adj₂.unit_naturality_assoc]
  congr 3
  simp only [← Functor.map_comp]
  congr 1
  exact (b.naturality _).symm

/-- The conjugate of the inverse associator is the inverse associator; the companion of
Mathlib's `conjugateEquiv_associator_hom`, from which it is deduced. -/
private lemma conjugateEquiv_associator_inv {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
    {L₀₁ : A ⥤ B} {R₁₀ : B ⥤ A} {L₁₂ : B ⥤ C} {R₂₁ : C ⥤ B}
    {L₂₃ : C ⥤ D} {R₃₂ : D ⥤ C} (adj₀₁ : L₀₁ ⊣ R₁₀) (adj₁₂ : L₁₂ ⊣ R₂₁)
    (adj₂₃ : L₂₃ ⊣ R₃₂) :
    conjugateEquiv ((adj₀₁.comp adj₁₂).comp adj₂₃) (adj₀₁.comp (adj₁₂.comp adj₂₃))
      (Functor.associator _ _ _).inv = (Functor.associator _ _ _).inv := by
  have h := conjugateEquiv_comm (adj₀₁.comp (adj₁₂.comp adj₂₃)) ((adj₀₁.comp adj₁₂).comp adj₂₃)
    (α := (Functor.associator L₀₁ L₁₂ L₂₃).hom) (β := (Functor.associator L₀₁ L₁₂ L₂₃).inv)
    (by simp)
  rw [conjugateEquiv_associator_hom] at h
  rw [← cancel_epi (Functor.associator _ _ _).hom, h]
  simp

section Pasting

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {K : B ⥤ C} {K' : C ⥤ B} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
  {M : A ⥤ C} {M' : C ⥤ A} {N : B ⥤ D} {N' : D ⥤ B}
  (a₁ : L₁ ⊣ R₁) (k : K ⊣ K') (a₂ : L₂ ⊣ R₂) (m : M ⊣ M') (n : N ⊣ N')

/-- The right mate of the identity of `L₁ ⋙ K`, with respect to `L₁ ⊣ R₁` and
`L₁ ⋙ K ⊣ K' ⋙ R₁`, is `R₁ η` for the unit `η` of `K ⊣ K'`. -/
private lemma mateEquiv_comp_unit_app (x : B) :
    (mateEquiv a₁ (a₁.comp k) (TwoSquare.mk (𝟭 A) L₁ (L₁ ⋙ K) K (𝟙 _))).app x =
      R₁.map (k.unit.app x) := by
  have h : a₁.unit.app (R₁.obj x) ≫ R₁.map (k.unit.app (L₁.obj (R₁.obj x)) ≫
      K'.map (K.map (a₁.counit.app x))) = R₁.map (k.unit.app x) := by
    rw [k.unit_naturality, Functor.map_comp]
    exact a₁.right_triangle_components_assoc _ _
  rw [Functor.map_comp] at h
  simpa using h

/-- The right mate of `α : M ⟶ L₁ ⋙ K` with respect to `L₁ ⊣ R₁` and `M ⊣ M'` is `R₁ η`, for the
unit `η` of `K ⊣ K'`, followed by the conjugate of `α`. -/
private lemma mateEquiv_app_eq_unit_comp (α : M ⟶ L₁ ⋙ K) (x : B) :
    (mateEquiv a₁ m (TwoSquare.mk (𝟭 A) L₁ M K α)).app x =
      R₁.map (k.unit.app x) ≫ (conjugateEquiv (a₁.comp k) m α).app (K.obj x) := by
  have h := congr_app (mateEquiv_conjugateEquiv_vcomp a₁ (a₁.comp k) m
    (TwoSquare.mk (𝟭 A) L₁ (L₁ ⋙ K) K (𝟙 _)) α) x
  have e : (TwoSquare.mk (𝟭 A) L₁ (L₁ ⋙ K) K (𝟙 _)).whiskerRight α =
      TwoSquare.mk (𝟭 A) L₁ M K α := by
    ext; simp [TwoSquare.whiskerRight]
  rw [e] at h
  exact h.trans (congrArg (· ≫ _) (mateEquiv_comp_unit_app a₁ k x))

/-- The right mate of `β : K ⋙ L₂ ⟶ N` with respect to `N ⊣ N'` and `L₂ ⊣ R₂` is the conjugate of
`β` followed by `ε R₂`, for the counit `ε` of `K ⊣ K'`. -/
private lemma mateEquiv_app_eq_comp_counit (β : K ⋙ L₂ ⟶ N) (y : D) :
    (mateEquiv n a₂ (TwoSquare.mk K N L₂ (𝟭 D) β)).app y =
      K.map ((conjugateEquiv n (k.comp a₂) β).app y) ≫ k.counit.app (R₂.obj y) := by
  simp

/-- For `ξl : N' ⟶ R₂ ⋙ K'` and `ξr : K' ⋙ R₁ ⟶ M'`, the pasting of `R₁ η`, `ξr`, `ξl` and `ε R₂`,
for the unit `η` and the counit `ε` of `K ⊣ K'`, is the pasting of `ξl` and `ξr`: the central
2-cell made of `η` and `ε` is the identity by the triangle identity. -/
private lemma map_unit_comp_app_comp_map_counit (ξl : N' ⟶ R₂ ⋙ K') (ξr : K' ⋙ R₁ ⟶ M') (y : D) :
    R₁.map (k.unit.app (N'.obj y)) ≫ ξr.app (K.obj (N'.obj y)) ≫
        M'.map (K.map (ξl.app y) ≫ k.counit.app (R₂.obj y)) =
      R₁.map (ξl.app y) ≫ ξr.app (R₂.obj y) := by
  -- the central 2-cell, made of the unit and the counit of `K ⊣ K'`
  have hc : R₁.map (k.unit.app (K'.obj (R₂.obj y)) ≫ K'.map (k.counit.app (R₂.obj y))) = 𝟙 _ := by
    rw [k.right_triangle_components]
    exact R₁.map_id _
  have hξ : ξr.app (K.obj (N'.obj y)) ≫ M'.map (K.map (ξl.app y) ≫ k.counit.app (R₂.obj y)) =
      R₁.map (K'.map (K.map (ξl.app y))) ≫ R₁.map (K'.map (k.counit.app (R₂.obj y))) ≫
        ξr.app (R₂.obj y) := by
    rw [← ξr.naturality]
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc, Functor.id_obj]
  have hη : R₁.map (k.unit.app (N'.obj y)) ≫ R₁.map (K'.map (K.map (ξl.app y))) =
      R₁.map (ξl.app y) ≫ R₁.map (k.unit.app (K'.obj (R₂.obj y))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg R₁.map (k.unit.naturality (ξl.app y)).symm
  refine (congrArg (R₁.map (k.unit.app (N'.obj y)) ≫ ·) hξ).trans ?_
  rw [reassoc_of% hη, ← Functor.map_comp_assoc R₁ (k.unit.app _), hc, Category.id_comp]

/-- The conjugate of the pasting of `α : M ⟶ L₁ ⋙ K` and `β : K ⋙ L₂ ⟶ N` along `K` is the
pasting of their conjugates along the right adjoint `K'` of `K`.  The right mate of the pasting is
the pasting of the right mates (`mateEquiv_hcomp`, Lemma 7.8), in which the unit and the counit
of `K ⊣ K'` occur; they cancel by the triangle identity (`map_unit_comp_app_comp_map_counit`). -/
theorem conjugateEquiv_whiskerRight_comp_whiskerLeft (α : M ⟶ L₁ ⋙ K) (β : K ⋙ L₂ ⟶ N) :
    conjugateEquiv (a₁.comp n) (m.comp a₂)
        (whiskerRight α L₂ ≫ (associator _ _ _).hom ≫ whiskerLeft L₁ β) =
      whiskerRight (conjugateEquiv n (k.comp a₂) β) R₁ ≫ (associator _ _ _).hom ≫
        whiskerLeft R₂ (conjugateEquiv (a₁.comp k) m α) := by
  ext y
  have h := congr_app (mateEquiv_hcomp a₁ m n a₂ (TwoSquare.mk (𝟭 A) L₁ M K α)
    (TwoSquare.mk K N L₂ (𝟭 D) β)) y
  have hr : ((TwoSquare.hComp (mateEquiv n a₂ (TwoSquare.mk K N L₂ (𝟭 D) β))
      (mateEquiv a₁ m (TwoSquare.mk (𝟭 A) L₁ M K α))) : _ ⟶ _).app y =
      (mateEquiv a₁ m (TwoSquare.mk (𝟭 A) L₁ M K α)).app (N'.obj y) ≫
        M'.map ((mateEquiv n a₂ (TwoSquare.mk K N L₂ (𝟭 D) β)).app y) := by
    simp [TwoSquare.hComp]
  rw [hr, mateEquiv_app_eq_unit_comp a₁ k m, mateEquiv_app_eq_comp_counit k a₂ n] at h
  have hl : (conjugateEquiv (a₁.comp n) (m.comp a₂)
      (whiskerRight α L₂ ≫ (associator _ _ _).hom ≫ whiskerLeft L₁ β)).app y =
      (mateEquiv (a₁.comp n) (m.comp a₂) (TwoSquare.vComp (TwoSquare.mk (𝟭 A) L₁ M K α)
        (TwoSquare.mk K N L₂ (𝟭 D) β))).app y := by
    simp [TwoSquare.vComp]
  rw [hl, h, Category.assoc]
  refine (map_unit_comp_app_comp_map_counit k _ _ y).trans ?_
  simp

end Pasting

namespace PullPushData

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

/-- An `eqToHom` between pullbacks along equal morphisms is conjugate to the `eqToHom` between
the pushforwards. -/
lemma conj_eqToHom {X Y : S} {k₁ k₂ : X ⟶ Y} (e : k₁ = k₂) :
    conjugateEquiv (P.adj k₂) (P.adj k₁) (eqToHom (by rw [e])) = eqToHom (by rw [e]) :=
  Adjunction.conjugateEquiv_eqToHom P.adj e

/-- The conjugacy of the composition isomorphisms in inverse form (Lemma 7.11(1) applied to
`conj_comp`): `(pullComp f g)⁻¹` is conjugate to `pushComp f g`. -/
lemma conj_comp_inv {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (P.adj (f ≫ g)) ((P.adj g).comp (P.adj f)) (P.pullComp f g).inv =
      (P.pushComp f g).hom :=
  Adjunction.conjugateEquiv_inv_eq_hom _ _ (P.conj_comp f g)

section Conjugacy

variable {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- **Remark 7.23 (1)** (`rem:abstract_nonsense_for_base_change1`), the sentence on (iii): for an
adjoint pair `(^*, _*)`, isomorphisms `α : (f ≫ g)^* ≅ f^* g^*` and `β : (f ≫ g)_* ≅ g_* f_*` are
conjugate if and only if the units are compatible ([Lipman, (3.6.2)], condition (3) of Lemma 7.4)
if and only if the counits are ([Lipman, (3.6.2)ᵒᵖ], condition (2) of Lemma 7.4).  This is
Lemma 7.4 (`FourierMukai.CategoricalPreliminaries.mate_eq_tfae`) for the composite adjunction
`f^* g^* ⊣ g_* f_*` and `(f ≫ g)^* ⊣ (f ≫ g)_*`, with the identity functors on both sides of the
square.

Source statement: "Note that [Lipman, (3.6.7) (d) (iii)] just means that the isomorphisms
$f^\ast g^\ast \to (gf)^\ast$ and $(gf)_\ast\to g_\ast f_\ast$ are conjugate to each other, for
[Lipman, (3.6.2) and (3.6.2)^op] corresponds to Lemma 7.4 (3) and Lemma 7.4 (2), respectively." -/
@[paper GL26 "rem:abstract_nonsense_for_base_change1" "conjugacy"]
theorem tfae_conj (α : P.pull (f ≫ g) ≅ P.pull g ⋙ P.pull f)
    (β : P.push (f ≫ g) ≅ P.push f ⋙ P.push g) :
    List.TFAE [conjugateEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g)) α.hom = β.inv,
      FourierMukai.CategoricalPreliminaries.UnitSquare ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
        ((leftUnitor _).hom ≫ α.hom ≫ (rightUnitor _).inv)
        ((rightUnitor _).hom ≫ β.inv ≫ (leftUnitor _).inv),
      FourierMukai.CategoricalPreliminaries.CounitSquare ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
        ((leftUnitor _).hom ≫ α.hom ≫ (rightUnitor _).inv)
        ((rightUnitor _).hom ≫ β.inv ≫ (leftUnitor _).inv)] := by
  have key : conjugateEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g)) α.hom = β.inv ↔
      FourierMukai.CategoricalPreliminaries.mate ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
        ((leftUnitor _).hom ≫ α.hom ≫ (rightUnitor _).inv) =
        (rightUnitor _).hom ≫ β.inv ≫ (leftUnitor _).inv := by
    rw [FourierMukai.CategoricalPreliminaries.mate_eq_mateEquiv]
    constructor
    · intro h
      rw [← h]
      ext
      simp [conjugateEquiv]
    · intro h
      ext
      simp [conjugateEquiv, h]
  have h := FourierMukai.CategoricalPreliminaries.mate_eq_tfae ((P.adj g).comp (P.adj f))
    (P.adj (f ≫ g))
    ((leftUnitor _).hom ≫ α.hom ≫ (rightUnitor _).inv)
    ((rightUnitor _).hom ≫ β.inv ≫ (leftUnitor _).inv)
  tfae_have 1 ↔ 2 := key.trans (h.out 1 3)
  tfae_have 1 ↔ 3 := key.trans (h.out 1 2)
  tfae_finish

/-- Remark 7.23 (1), the compatibility of the units of an adjoint pair ([Lipman, (3.6.2)]):
the conjugacy `conj_comp` in the form of Lemma 7.4 (3). -/
theorem unitSquare_pullComp :
    FourierMukai.CategoricalPreliminaries.UnitSquare ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
      ((leftUnitor _).hom ≫ (P.pullComp f g).hom ≫ (rightUnitor _).inv)
      ((rightUnitor _).hom ≫ (P.pushComp f g).inv ≫ (leftUnitor _).inv) :=
  ((P.tfae_conj f g (P.pullComp f g) (P.pushComp f g)).out 1 2).1 (P.conj_comp f g)

/-- Remark 7.23 (1), the compatibility of the counits of an adjoint pair
([Lipman, (3.6.2)ᵒᵖ]): the conjugacy `conj_comp` in the form of Lemma 7.4 (2). -/
theorem counitSquare_pullComp :
    FourierMukai.CategoricalPreliminaries.CounitSquare ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
      ((leftUnitor _).hom ≫ (P.pullComp f g).hom ≫ (rightUnitor _).inv)
      ((rightUnitor _).hom ≫ (P.pushComp f g).inv ≫ (leftUnitor _).inv) :=
  ((P.tfae_conj f g (P.pullComp f g) (P.pushComp f g)).out 1 3).1 (P.conj_comp f g)

end Conjugacy

section Square

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The components of `λ_□` (`lam`). -/
theorem lam_hom (sq : CommSq p' q' q p) :
    (P.lam sq).hom = (P.pullComp p' q).inv ≫ eqToHom (by rw [sq.w]) ≫ (P.pullComp q' p).hom := by
  simp [lam]

/-- The components of `ρ_□` (`rho`). -/
theorem rho_hom (sq : CommSq p' q' q p) :
    (P.rho sq).hom = (P.pushComp q' p).inv ≫ eqToHom (by rw [sq.w]) ≫ (P.pushComp p' q).hom := by
  simp [rho]

/-- **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`).  `λ_□` and `ρ_□` are conjugate
with respect to the composite adjunctions `L(q')^*Lp^* ⊣ Rp_*Rq'_*` and `L(p')^*Lq^* ⊣ Rq_*Rp'_*`.

Proof: `λ_□` is the composite `L(p')^*Lq^* ≅ L(p' ≫ q)^* = L(q' ≫ p)^* ≅
L(q')^*Lp^*`; the outer factors are conjugate to the corresponding factors of `ρ_□` by `conj_comp`
(Lipman (3.6.2)) and its inverse form (Lemma 7.11(1)), the middle `eqToHom` is self-conjugate, and
conjugates of composites compose (Lemma 7.9, Mathlib `conjugateEquiv_comp`). -/
@[paper GL26 "lem:pseudofunctoriality_isos_are_conjugate" "abstract setting"]
theorem conjugateEquiv_lam (sq : CommSq p' q' q p) :
    conjugateEquiv ((P.adj p).comp (P.adj q')) ((P.adj q).comp (P.adj p')) (P.lam sq).hom =
      (P.rho sq).hom := by
  simp only [lam, rho, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
  rw [← P.conj_comp q' p, ← P.conj_comp_inv p' q, ← P.conj_eqToHom sq.w]
  simp only [conjugateEquiv_comp, Category.assoc]

/-- `θ_□` is the right mate of `λ_□`. -/
theorem theta_eq_mateEquiv (sq : CommSq p' q' q p) :
    P.theta sq = mateEquiv (P.adj p) (P.adj p') (P.lam sq).hom := rfl

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), description (1): the left mate of
`ρ_□` with respect to `L(q')^* ⊣ Rq'_*` and `Lq^* ⊣ Rq_*`. -/
def thetaLeftMate (sq : CommSq p' q' q p) : P.push p ⋙ P.pull q ⟶ P.pull q' ⋙ P.push p' :=
  (mateEquiv (P.adj q') (P.adj q)).symm (P.rho sq).hom

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`): the two descriptions of `θ_□` agree.
Proof: Lemma 7.12 and Lemma 7.6 (Mathlib `iterated_mateEquiv_conjugateEquiv`). -/
@[paper GL26 "def:upper_star_lower_star_bc" "abstract setting"]
theorem thetaLeftMate_eq_theta (sq : CommSq p' q' q p) : P.thetaLeftMate sq = P.theta sq := by
  have h := iterated_mateEquiv_conjugateEquiv (P.adj p) (P.adj p') (P.adj q) (P.adj q')
    (P.lam sq).hom
  rw [P.conjugateEquiv_lam sq] at h
  rw [thetaLeftMate, theta_eq_mateEquiv, ← h]
  exact (mateEquiv (P.adj q') (P.adj q)).symm_apply_apply _

/-- `θ_□` is the left mate of `ρ_□` (Lemma-Definition 7.13, description (1)). -/
theorem theta_eq_mateEquiv_symm (sq : CommSq p' q' q p) :
    P.theta sq = (mateEquiv (P.adj q') (P.adj q)).symm (P.rho sq).hom :=
  (P.thetaLeftMate_eq_theta sq).symm

/-- The right mate of `θ_□` is `ρ_□` (Lemma-Definition 7.13, description (1)). -/
theorem mateEquiv_theta (sq : CommSq p' q' q p) :
    mateEquiv (P.adj q') (P.adj q) (P.theta sq) = (P.rho sq).hom := by
  rw [theta_eq_mateEquiv_symm, Equiv.apply_symm_apply]

end Square

section Cross

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
  {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}

/-- `ξ_□` is the conjugate of `θ_□`. -/
theorem xi_eq_conjugateEquiv (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') :
    P.xi sq cp cp' = conjugateEquiv ((P.adj q').comp cp') (cp.comp (P.adj q)) (P.theta sq) := rfl

/-- `β_□` is the right mate of `θ_□⁻¹`. -/
theorem beta_eq_mateEquiv (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp')
    [IsIso (P.theta sq)] : P.beta sq cp cp' = mateEquiv cp cp' (inv (P.theta sq)) := rfl

/-- `ξ_□` is invertible when `θ_□` is (Lemma 7.11(1)). -/
instance isIso_xi (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp')
    [IsIso (P.theta sq)] : IsIso (P.xi sq cp cp') := by
  rw [xi_eq_conjugateEquiv]; infer_instance

/-- `θ_□` is invertible when `ξ_□` is (Lemma 7.11(1)); with `isIso_xi`, the "equivalently" of
Lemma-Definition 7.15. -/
lemma isIso_theta_of_isIso_xi (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') [IsIso (P.xi sq cp cp')] : IsIso (P.theta sq) := by
  have : IsIso (conjugateEquiv ((P.adj q').comp cp') (cp.comp (P.adj q)) (P.theta sq)) := by
    rwa [← xi_eq_conjugateEquiv]
  exact conjugateEquiv_of_iso ((P.adj q').comp cp') (cp.comp (P.adj q)) _

/-- `ξ_□` is the mate of `ρ_□` with respect to the right adjoints `Cp`, `Cp'` of the
pushforwards (Lemma-Definition 7.13 (1) and Mathlib's `iterated_mateEquiv_conjugateEquiv`). -/
theorem xi_eq_mateEquiv_rho (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') : P.xi sq cp cp' = mateEquiv cp' cp (P.rho sq).hom := by
  rw [xi_eq_conjugateEquiv, ← iterated_mateEquiv_conjugateEquiv (P.adj q') (P.adj q) cp cp',
    P.mateEquiv_theta]

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`), description (2): the left mate of
`ξ_□⁻¹` with respect to `Lq^* ⊣ Rq_*` and `L(q')^* ⊣ Rq'_*`. -/
noncomputable def betaLeftMate (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp)
    (cp' : P.push p' ⊣ Cp') [IsIso (P.theta sq)] : Cp ⋙ P.pull q' ⟶ P.pull q ⋙ Cp' :=
  (mateEquiv (P.adj q) (P.adj q')).symm (inv (P.xi sq cp cp'))

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`): the two descriptions of `β_□`
agree.
Proof: Lemma 7.11(1) (`conjugateEquiv_inv_eq_inv`) and Lemma 7.6 (Mathlib
`iterated_mateEquiv_conjugateEquiv`) for the square with sides `Rq_*`, `(p')^×`, `p^×`, `Rq'_*`. -/
@[paper GL26 "def:upper_star_upper_cross_bc" "abstract setting"]
theorem betaLeftMate_eq_beta (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp')
    [IsIso (P.theta sq)] : P.betaLeftMate sq cp cp' = P.beta sq cp cp' := by
  have h := iterated_mateEquiv_conjugateEquiv cp cp' (P.adj q') (P.adj q) (inv (P.theta sq))
  rw [conjugateEquiv_inv_eq_inv] at h
  simp only [betaLeftMate, beta_eq_mateEquiv, xi_eq_conjugateEquiv]
  rw [← h]
  exact (mateEquiv (P.adj q) (P.adj q')).symm_apply_apply _

/-- The right mate of `β_□` is `ξ_□⁻¹` (Lemma-Definition 7.15, description (2)). -/
theorem mateEquiv_beta (sq : CommSq p' q' q p) (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp')
    [IsIso (P.theta sq)] :
    mateEquiv (P.adj q) (P.adj q') (P.beta sq cp cp') = inv (P.xi sq cp cp') := by
  rw [← P.betaLeftMate_eq_beta, betaLeftMate, Equiv.apply_symm_apply]

end Cross

section Pasting

/-- The composition isomorphism of `push` along a chosen composite `ab = a ≫ b` (an auxiliary
device to avoid transport along equalities of composites, as Mathlib's `Pseudofunctor.mapComp'`). -/
def pushComp' {X Y Z : S} (a : X ⟶ Y) (b : Y ⟶ Z) (ab : X ⟶ Z) (w : a ≫ b = ab) :
    P.push ab ≅ P.push a ⋙ P.push b :=
  eqToIso (by rw [w]) ≪≫ P.pushComp a b

/-- For the composite `a ≫ b` itself, the isomorphism `pushComp'` is the composition isomorphism
`pushComp`. -/
@[simp]
lemma pushComp'_rfl {X Y Z : S} (a : X ⟶ Y) (b : Y ⟶ Z) :
    P.pushComp' a b (a ≫ b) rfl = P.pushComp a b := by
  ext; simp [pushComp']

/-- Associativity of `push` along chosen composites (componentwise; Lipman (3.6.5.1)). -/
lemma pushComp'_assoc_app {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (ab : W ⟶ Y)
    (bc : X ⟶ Z) (abc : W ⟶ Z) (hab : a ≫ b = ab) (hbc : b ≫ c = bc) (h₁ : ab ≫ c = abc)
    (h₂ : a ≫ bc = abc) (x : P.obj W) :
    (P.pushComp' ab c abc h₁).hom.app x ≫ (P.push c).map ((P.pushComp' a b ab hab).hom.app x) =
      (P.pushComp' a bc abc h₂).hom.app x ≫
        (P.pushComp' b c bc hbc).hom.app ((P.push a).obj x) := by
  subst hab hbc h₁
  have := congr_app (P.push_assoc a b c) x
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, Functor.associator_hom_app,
    eqToHom_app, Category.comp_id] at this
  simp only [this, pushComp', Iso.trans_hom, eqToIso.hom, NatTrans.comp_app,
    eqToHom_app, Category.assoc, eqToHom_refl, Category.id_comp]

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- `ρ_□` through an arbitrary choice of diagonal `d`. -/
lemma rho_hom_app (sq : CommSq p' q' q p) (d : X' ⟶ Z) (h₁ : q' ≫ p = d) (h₂ : p' ≫ q = d)
    (x : P.obj X') :
    (P.rho sq).hom.app x =
      (P.pushComp' q' p d h₁).inv.app x ≫ (P.pushComp' p' q d h₂).hom.app x := by
  subst h₁
  simp [rho, pushComp']

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- The pseudofunctoriality isomorphism `ρ` of the outer rectangle is the pasting of those of the
two squares, under the identifications `pushComp`: the associativity of the pseudofunctoriality
isomorphisms of `R(-)_*` (Lipman (3.6.5.1)), used three times. -/
lemma rho_vert_comp_app (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) (x : P.obj X'') :
    (P.rho (sl.vert_comp sr)).hom.app x =
      (P.push f).map ((P.pushComp g' g).hom.app x) ≫ (P.rho sr).hom.app ((P.push g').obj x) ≫
        (P.push h).map ((P.rho sl).hom.app x) ≫ (P.pushComp h' h).inv.app ((P.push f'').obj x) := by
  have wδ₁ : f'' ≫ h' ≫ h = (g' ≫ g) ≫ f := by
    rw [← Category.assoc, sl.w, Category.assoc, sr.w, Category.assoc]
  have wδ₂ : g' ≫ f' ≫ h = (g' ≫ g) ≫ f := by
    rw [Category.assoc, sr.w]
  have wδ₃ : (g' ≫ f') ≫ h = (g' ≫ g) ≫ f := by rw [Category.assoc, wδ₂]
  rw [P.rho_hom_app (sl.vert_comp sr) ((g' ≫ g) ≫ f) rfl wδ₁,
    P.rho_hom_app sr (g ≫ f) rfl sr.w, P.rho_hom_app sl (g' ≫ f') rfl sl.w]
  have F1 := P.pushComp'_assoc_app g' g f (g' ≫ g) (g ≫ f) ((g' ≫ g) ≫ f) rfl rfl rfl
    (Category.assoc _ _ _).symm x
  have F2 := P.pushComp'_assoc_app g' f' h (g' ≫ f') (g ≫ f) ((g' ≫ g) ≫ f) rfl sr.w wδ₃
    (Category.assoc _ _ _).symm x
  have F3 := P.pushComp'_assoc_app f'' h' h (g' ≫ f') (h' ≫ h) ((g' ≫ g) ≫ f) sl.w rfl wδ₃
    wδ₁ x
  simp only [pushComp'_rfl] at F1 F2 F3 ⊢
  have F1' : (P.push f).map ((P.pushComp g' g).hom.app x) ≫
      (P.pushComp g f).inv.app ((P.push g').obj x) =
      (P.pushComp (g' ≫ g) f).inv.app x ≫
        (P.pushComp' g' (g ≫ f) _ (Category.assoc _ _ _).symm).hom.app x := by
    rw [← cancel_epi ((P.pushComp (g' ≫ g) f).hom.app x), reassoc_of% F1, Iso.hom_inv_id_app,
      Category.comp_id, Iso.hom_inv_id_app_assoc]
  have F2' := F2.symm
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% F1', reassoc_of% F2', ← Functor.map_comp_assoc (P.push h),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% F3,
    Iso.hom_inv_id_app, Category.comp_id]

/-- **Lemma 7.17(1)** (`lem:upper_star_lower_star_pastes_horizontally`), the `^*`-`_*` maps.  For
the diagram with top row `g' : X'' ⟶ X'`, `g : X' ⟶ X`, bottom row `h' : Y'' ⟶ Y'`, `h : Y' ⟶ Y`
and vertical maps `f'', f', f` (left square `sl : f'' ≫ h' = g' ≫ f'`, right square
`sr : f' ≫ h = g ≫ f`; the outer rectangle is Mathlib's `CommSq.vert_comp`, Mathlib's `CommSq`
being drawn transposed), the base change morphism of the rectangle is, under
`L(h' ≫ h)^* ≅ L(h')^*Lh^*` and `L(g' ≫ g)^* ≅ L(g')^*Lg^*`, the composite
`(θ_l Lg^*) ∘ (L(h')^* θ_r)`.

Proof: by description (1) of Lemma-Definition 7.13 (`def:left_upper_star_lower_star_bc`), `θ_r` and
`θ_l` are the left mates of the pseudofunctoriality isomorphisms `ρ` of `R(-)_*` of the two squares.
The right mate of the pasting of the left mates is the pasting of the right mates (Lemma 7.8,
`lem:mates_double_cat_iso`; for functors, Mathlib's `mateEquiv_hcomp`, with
`conjugateEquiv_mateEquiv_vcomp` and `mateEquiv_conjugateEquiv_vcomp` for the identifications
`L(g' ≫ g)^* ≅ L(g')^*Lg^*`, conjugate to those of `R(-)_*` by `conj_comp`), and the pasting of
the `ρ`s is the `ρ` of the rectangle because the pseudofunctoriality isomorphisms of `R(-)_*`
are associative (`rho_vert_comp_app`). -/
@[paper GL26 "lem:upper_star_lower_star_pastes_horizontally" "abstract setting"]
theorem theta_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) :
    P.theta (sl.vert_comp sr) =
      whiskerLeft (P.push f) (P.pullComp h' h).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.theta sr) (P.pull h') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.pull g) (P.theta sl) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pullComp g' g).inv (P.push f'') := by
  -- description (1): `θ` is the left mate of `ρ`
  have hr := P.mateEquiv_theta sr
  have hl := P.mateEquiv_theta sl
  -- the pasted left mates, as a 2-square whiskered by the pseudofunctoriality isomorphisms
  have hΘ : whiskerLeft (P.push f) (P.pullComp h' h).hom ≫ (Functor.associator _ _ _).inv ≫
      whiskerRight (P.theta sr) (P.pull h') ≫ (Functor.associator _ _ _).hom ≫
        whiskerLeft (P.pull g) (P.theta sl) ≫ (Functor.associator _ _ _).inv ≫
          whiskerRight (P.pullComp g' g).inv (P.push f'') =
      ((TwoSquare.vComp (P.theta sr) (P.theta sl)).whiskerRight
        (P.pullComp h' h).hom).whiskerLeft (P.pullComp g' g).inv := by
    ext x
    simp [TwoSquare.whiskerRight, TwoSquare.whiskerLeft, TwoSquare.vComp]
  rw [hΘ, P.theta_eq_mateEquiv_symm (sl.vert_comp sr), Equiv.symm_apply_eq]
  -- Lemma 7.8: the right mate of the pasting is the pasting of the right mates
  rw [conjugateEquiv_mateEquiv_vcomp _ ((P.adj g).comp (P.adj g')) _,
    mateEquiv_conjugateEquiv_vcomp _ ((P.adj h).comp (P.adj h')) _,
    mateEquiv_hcomp, hr, hl, P.conj_comp, P.conj_comp_inv]
  -- associativity of the pseudofunctoriality isomorphisms of `R(-)_*`
  ext x
  rw [P.rho_vert_comp_app sl sr x]
  simp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp]

/-- **Lemma 7.17(2)** (`lem:lower_star_upper_cross_pastes_horizontally`), the `_*`-`^×` maps.
With right adjoints `Rf_* ⊣ f^×`, `Rf'_* ⊣ (f')^×`, `Rf''_* ⊣ (f'')^×`, the base change morphism
of the outer rectangle is, under `R(g' ≫ g)_* ≅ Rg_*Rg'_*` and `R(h' ≫ h)_* ≅ Rh_*Rh'_*`, the
composite `(ξ_r Rh'_*) ∘ (Rg_* ξ_l)`.

Proof: `ξ` is the conjugate of `θ` (Definition 7.14).  By (1), `θ` of the rectangle is the pasting
of `θ_r` and `θ_l`.  Taking mates, `ξ` of the rectangle is a pasting of `ξ_r` and `ξ_l` with the
unit and the counit of `Rf'_* ⊣ (f')^×`, whose central 2-cell is the identity by the triangle
identity (`conjugateEquiv_whiskerRight_comp_whiskerLeft`).  The pseudofunctoriality isomorphisms
are conjugate by `conj_comp`. -/
@[paper GL26 "lem:lower_star_upper_cross_pastes_horizontally" "abstract setting"]
theorem xi_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    {Cf : P.obj Y ⥤ P.obj X} {Cf' : P.obj Y' ⥤ P.obj X'} {Cf'' : P.obj Y'' ⥤ P.obj X''}
    (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf') (cf'' : P.push f'' ⊣ Cf'') :
    P.xi (sl.vert_comp sr) cf cf'' =
      whiskerLeft Cf'' (P.pushComp g' g).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.xi sl cf' cf'') (P.push g) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.push h') (P.xi sr cf cf') ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pushComp h' h).inv Cf := by
  -- the pasted 2-cell of (1) between the pseudofunctoriality isomorphisms
  have hθ : P.theta (sl.vert_comp sr) =
      whiskerLeft (P.push f) (P.pullComp h' h).hom ≫ (Functor.associator _ _ _).inv ≫
        (whiskerRight (P.theta sr) (P.pull h') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.pull g) (P.theta sl)) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pullComp g' g).inv (P.push f'') := by
    simpa only [Category.assoc] using P.theta_vert_comp sl sr
  rw [xi_eq_conjugateEquiv, hθ, ← conjugateEquiv_comp _ (cf.comp ((P.adj h).comp (P.adj h'))) _,
    ← conjugateEquiv_comp _ ((cf.comp (P.adj h)).comp (P.adj h')) _,
    ← conjugateEquiv_comp _ ((P.adj g).comp ((P.adj g').comp cf'')) _,
    ← conjugateEquiv_comp _ (((P.adj g).comp (P.adj g')).comp cf'') _,
    conjugateEquiv_whiskerRight_comp_whiskerLeft (P.adj g) cf' (P.adj h')]
  simp only [conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight,
    conjugateEquiv_associator_inv, P.conj_comp, P.conj_comp_inv, Category.assoc, xi]

end Pasting

end PullPushData

/-! ### Non-vacuity

The constant data on an arbitrary category of spaces `S`: every space is sent to a fixed category
`C`, `pull` and `push` are identities, all adjunctions are `Adjunction.id`, and all structure
isomorphisms are unitors.  All axioms of `PullPushData` hold, every commutative square has an
invertible `θ_□`, and `Rf_* = 𝟭 ⊣ 𝟭` supplies the right adjoints of 7.14/7.15, so every hypothesis
of Lemmas 7.12, 7.13, 7.15 and 7.17 is satisfiable. -/

section Example

variable (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C]

/-- The constant `PullPushData` with value `C`. -/
@[simps]
def constPullPushData : PullPushData.{v, u, v₁, u₁} S where
  obj _ := C
  cat _ := inferInstance
  pull _ := 𝟭 C
  push _ := 𝟭 C
  adj _ := Adjunction.id
  pullId _ := Iso.refl _
  pullComp _ _ := (Functor.leftUnitor (𝟭 C)).symm
  pushId _ := Iso.refl _
  pushComp _ _ := (Functor.leftUnitor (𝟭 C)).symm
  pull_assoc _ _ _ := by ext; simp
  pull_id_comp _ := by ext; simp
  pull_comp_id _ := by ext; simp
  push_assoc _ _ _ := by ext; simp
  push_id_comp _ := by ext; simp
  push_comp_id _ := by ext; simp
  conj_comp _ _ := by ext; simp
  conj_id _ := by ext; simp

/-- In the constant example, `θ_□` is invertible for every commutative square, so the
hypothesis of Lemma-Definition 7.15 is satisfiable. -/
instance constPullPushData_isIso_theta {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q' : X' ⟶ X} (sq : CommSq p' q' q p) : IsIso ((constPullPushData S C).theta sq) := by
  have hu : IsIso (Adjunction.id (C := C)).unit := by
    rw [Adjunction.id_unit]; infer_instance
  have hc : IsIso (Adjunction.id (C := C)).counit := by
    rw [Adjunction.id_counit]; infer_instance
  have : IsIso ((constPullPushData S C).adj p').unit := hu
  have : IsIso ((constPullPushData S C).adj p).counit := hc
  rw [PullPushData.theta_eq_mateEquiv, ← mate_eq_mateEquiv]
  exact isIso_mate ((constPullPushData S C).adj p) ((constPullPushData S C).adj p')
    ((constPullPushData S C).lam sq).hom

/-- A commutative square in the constant example whose `θ_□` is invertible: all hypotheses of
Lemma-Definition 7.15 (and, with `Adjunction.id` as `Rf_* ⊣ f^×`, of Definition 7.14 and
Lemma 7.17(2)) hold simultaneously. -/
example (X : S) :
    IsIso ((constPullPushData S C).theta (CommSq.mk rfl : CommSq (𝟙 X) (𝟙 X) (𝟙 X) (𝟙 X))) :=
  inferInstance

end Example

end CategoricalPreliminaries

end FourierMukai
