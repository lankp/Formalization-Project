/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Preliminaries.DerivedCategories.Shift.CommShift
public import TriangulatedCategories.Defs
public import TriangulatedCategories.Functor
public import TriangulatedCategories.Generation.CompactObjects
public import TriangulatedCategories.Mates.Calculus
public import TriangulatedCategories.Triangulated
import TriangulatedCategories.Basic

/-!
# Transadjunctions and triadjunctions

A *category with translation* is a category `C` with an autoequivalence `T`; a 1-morphism
`(C, T) → (C', T')` is a functor `F` with an isomorphism `ξ : FT ≅ T'F`; a natural transformation is
*transnatural* if it is compatible with these isomorphisms.  Triangulated categories and
triangulated functors are of this kind.  This file proves, for categories in arbitrary universes
([GL26, Appendix B]):

* an adjoint of a 1-morphism in `Cat` is one in the 2-category `Trans` of categories with
  translation, for exactly one isomorphism `ζ : GT' ≅ TG`;
* between triangulated functors, *trinatural* transformations (those that give a morphism of
  triangles on every distinguished triangle) are the transnatural ones;
* an adjoint of a triangulated functor is triangulated, in exactly one way for which the unit and
  the counit are trinatural.

The 2-categories `Trans` and `Triang` are in
`library/TriangulatedCategories/TwoCategory/Translation.lean` and
`library/TriangulatedCategories/TwoCategory/Triangulated.lean`, which import this file.

## Main definitions

* `DCAG.CategoricalPreliminaries.Trans.IsTransnatural`: transnatural transformations
  ([GL26, Definition B.1]), for categories `C`, `C'` with
  endofunctors `T`, `T'` and 1-morphisms `(F, ξ)`, `ξ : T ⋙ F ≅ F ⋙ T'` (that is, `ξ : FT ≅ T'F`).
  `DCAG.CategoricalPreliminaries.Trans.compIso`,
  `DCAG.CategoricalPreliminaries.Trans.idIso`: composition and identity of 1-morphisms.
* `DCAG.CategoricalPreliminaries.Trans.AreMates`,
  `DCAG.CategoricalPreliminaries.Trans.CounitTransnatural`,
  `DCAG.CategoricalPreliminaries.Trans.UnitTransnatural`,
  `DCAG.CategoricalPreliminaries.Trans.HomSquare`,
  `DCAG.CategoricalPreliminaries.Trans.IsTransAdjunction`: for an adjunction `F ⊣ G` and
  isomorphisms `ξ : FT ≅ T'F`, `ζ : GT' ≅ TG`, the conditions that `ξ` and `ζ⁻¹` are mates, that the
  counit is transnatural, that the unit is, that a square of Hom-sets commutes, and that unit and
  counit are transnatural (defined in `TriangulatedCategories.Defs`).
* `DCAG.CategoricalPreliminaries.Trans.rightAdjointIso`: the translation isomorphism `ζ` of the
  right adjoint, the inverse of the mate of `ξ`.
* `DCAG.CategoricalPreliminaries.IsTrinaturalTriangulated`: trinatural transformations
  ([GL26, Definition B.6]); `DCAG.CategoricalPreliminaries.IsTrinatural` for
  functors that need not be triangulated.

## Main results

* `DCAG.CategoricalPreliminaries.Trans.areMates_tfae_isTransAdjunction`: the five conditions are
  equivalent ([GL26, Lemma B.4]).  With an adjunction in the 2-category `Trans` as fifth condition:
  `DCAG.CategoricalPreliminaries.Trans.areMates_tfae` (`Translation.lean`).
* `DCAG.CategoricalPreliminaries.Trans.isLeftAdjoint_iff_exists_isTransAdjunction`,
  `DCAG.CategoricalPreliminaries.Trans.existsUnique_isTransAdjunction`,
  `DCAG.CategoricalPreliminaries.Trans.isEquivalence_iff_exists_isTransnatural`: a 1-morphism
  `(F, ξ)` has a right adjoint in `Trans` if and only if `F` has one in `Cat`, for a unique `ζ`; and
  it is an equivalence in `Trans` if and only if `F` is one in `Cat` ([GL26, Lemma B.5]).
* `DCAG.CategoricalPreliminaries.isTrinaturalTriangulated_iff`: between triangulated functors,
  trinatural and transnatural are the same ([GL26, Lemma B.7]), from
  `DCAG.CategoricalPreliminaries.isTrinatural_iff` (the
  functors and the target need not be triangulated);
  `DCAG.CategoricalPreliminaries.isTrinatural_tfae`: its comparison with Mathlib's
  `NatTrans.CommShift` and with `DCAG.CategoricalPreliminaries.Trinatural`.
* `DCAG.CategoricalPreliminaries.isTriangulated_rightAdjoint_and_isTrinatural`,
  `DCAG.CategoricalPreliminaries.existsUnique_unitTransnatural`,
  `DCAG.CategoricalPreliminaries.isEquivalence_iff_exists_isTrinatural`: the right adjoint `G` of a
  triangulated functor is triangulated with trinatural unit and counit, for a unique `ζ`, and a
  triangulated functor is an equivalence in `Triang` if and only if it is one in `Cat`
  ([GL26, Lemma B.10]); complements in all degrees:
  `DCAG.CategoricalPreliminaries.commShiftIso_inv_eq_mate_of_isTrinatural_unit`,
  `DCAG.CategoricalPreliminaries.commShift_eq_rightAdjointCommShift_of_isTrinatural_unit`.

## Implementation notes

* The proofs are by mates.  The first four conditions on `(ξ, ζ)` are the characterizations of mates
  (`DCAG.CategoricalPreliminaries.mate_eq_tfae`) for the pair `(ξ, ζ⁻¹)`.  So `ζ` is unique, and it
  exists as soon as the right mate of `ξ` is invertible: this holds if `T`, `T'` are equivalences
  (`DCAG.CategoricalPreliminaries.isIso_mate_iff_of_isEquivalence`), and if `F` is one
  (`DCAG.CategoricalPreliminaries.isIso_mate`).
* The equivalence of the five conditions and the statement on equivalences are for arbitrary
  endofunctors `T`, `T'`; the statements on adjoints ask `T`, `T'` to be equivalences.
* An equivalence in `Trans` is rendered by transnatural isomorphisms `𝟭 ≅ F ⋙ G`, `G ⋙ F ≅ 𝟭`;
  the inverse of a transnatural isomorphism is transnatural (`Trans.IsTransnatural.inv`).
* Triangulated categories are Mathlib's pretriangulated categories; the translation is
  `shiftFunctor C (1 : ℤ)`.  A triangulated functor carries a `Functor.CommShift F ℤ`, a compatible
  family of isomorphisms in all degrees; the isomorphism `ξ` is `F.commShiftIso 1`, and every `ξ`
  belongs to exactly one family (`Functor.CommShift.equivOfOne`).  That `(G, ζ)` is a triangulated
  functor therefore needs a whole `CommShift ℤ` structure on `G`: it is Mathlib's
  `Adjunction.rightAdjointCommShift`, and its uniqueness in all degrees is the complement named
  above.
* The statements for left adjoints are
  `DCAG.CategoricalPreliminaries.Trans.existsUnique_isTransAdjunction_left`,
  `DCAG.CategoricalPreliminaries.Trans.isRightAdjoint_iff_exists_isTransAdjunction`,
  `DCAG.CategoricalPreliminaries.isTriangulated_leftAdjoint_and_isTrinatural` and
  `DCAG.CategoricalPreliminaries.existsUnique_counitTransnatural`.

## References

* E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*
* J. Lipman, *Notes on derived functors and Grothendieck duality* (2009), §3.3

## Tags

category with translation, transnatural, trinatural, triangulated functor, adjunction, mate
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory Category Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ## Part I: categories with translation -/

namespace Trans

variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']

/-- The components of the translation isomorphism of the identity 1-morphism are identities. -/
@[simp] lemma idIso_hom_app (T : C ⥤ C) (c : C) : (idIso T).hom.app c = 𝟙 (T.obj c) := rfl

/-- The components of the inverse of the translation isomorphism of the identity 1-morphism are
identities. -/
@[simp] lemma idIso_inv_app (T : C ⥤ C) (c : C) : (idIso T).inv.app c = 𝟙 (T.obj c) := rfl

/-- The translation isomorphism of the composite of `(F, ξ)` and `(G, ζ)` has the component
$\zeta_{F(c)} \circ G(\xi_c)$ at an object `c`. -/
@[simp] lemma compIso_hom_app {T : C ⥤ C} {T' : C' ⥤ C'} {T'' : C'' ⥤ C''} {F : C ⥤ C'}
    {G : C' ⥤ C''} (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T'') (c : C) :
    (compIso ξ ζ).hom.app c = G.map (ξ.hom.app c) ≫ ζ.hom.app (F.obj c) := rfl

/-- The inverse of a transnatural isomorphism is transnatural; so transnatural isomorphisms
are the 2-isomorphisms of `Trans`. -/
lemma IsTransnatural.inv {T : C ⥤ C} {T' : C' ⥤ C'} {F G : C ⥤ C'}
    {ξ : T ⋙ F ≅ F ⋙ T'} {ζ : T ⋙ G ≅ G ⋙ T'} {e : F ≅ G}
    (h : IsTransnatural ξ ζ e.hom) : IsTransnatural ζ ξ e.inv := by
  refine isTransnatural_iff.2 fun c ↦ ?_
  have hc := isTransnatural_iff.1 h c
  rw [← cancel_epi (e.hom.app (T.obj c)), e.hom_inv_id_app_assoc, reassoc_of% hc,
    ← T'.map_comp, e.hom_inv_id_app, T'.map_id, comp_id]

section B4

variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T)

/-- The counit is transnatural if and only if the counit square of the pair `(ξ, ζ⁻¹)` commutes:
`ε T' ∘ F ζ⁻¹ = T' ε ∘ ξ G`. -/
lemma counitTransnatural_iff_counitSquare :
    CounitTransnatural adj ξ ζ ↔ CounitSquare adj adj ξ.hom ζ.inv := by
  have key (d : C') : adj.counit.app (T'.obj d) =
      F.map (ζ.hom.app d) ≫ ξ.hom.app (G.obj d) ≫ T'.map (adj.counit.app d) ↔
        ξ.hom.app (G.obj d) ≫ T'.map (adj.counit.app d) =
          F.map (ζ.inv.app d) ≫ adj.counit.app (T'.obj d) :=
    eq_comm.trans (Iso.eq_inv_comp (F.mapIso (ζ.app d))).symm
  rw [counitSquare_iff_app, counitTransnatural_iff, isTransnatural_iff]
  refine forall_congr' fun d ↦ ?_
  simpa using key d

/-- The unit is transnatural if and only if the unit square of the pair `(ξ, ζ⁻¹)` commutes:
`G ξ ∘ η T = ζ⁻¹ F ∘ T η`. -/
lemma unitTransnatural_iff_unitSquare :
    UnitTransnatural adj ξ ζ ↔ UnitSquare adj adj ξ.hom ζ.inv := by
  have key (c : C) : adj.unit.app (T.obj c) ≫ G.map (ξ.hom.app c) ≫ ζ.hom.app (F.obj c) =
      T.map (adj.unit.app c) ↔ adj.unit.app (T.obj c) ≫ G.map (ξ.hom.app c) =
        T.map (adj.unit.app c) ≫ ζ.inv.app (F.obj c) := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv (ζ.app (F.obj c))).symm
  rw [unitSquare_iff_app, unitTransnatural_iff, isTransnatural_iff]
  refine forall_congr' fun c ↦ ?_
  simpa [eq_comm] using key c

/-- The square of Hom-sets with rows `C'(Fc, d) ≅ C(c, Gd)` and `C'(FTc, T'd) ≅ C(Tc, GT'd)`
(`HomSquare`) commutes for all `c`, `d` if and only if the ladder of Hom-sets of the pair `(ξ, ζ⁻¹)`
(`HomLadder`) does. -/
lemma homSquare_iff_homLadder :
    HomSquare adj ξ ζ ↔ HomLadder adj adj ξ.hom ζ.inv := by
  rw [homSquare_iff, homLadder_iff]
  exact forall₃_congr fun _ _ _ ↦ eq_comm

/-- **Lemma B.4** (`lem:equiv_transadj`).  Let `(F, ξ) : (C, T) → (C', T')` and
`(G, ζ) : (C', T') → (C, T)` be 1-morphisms of categories with translation and `adj : F ⊣ G`
an adjunction in `Cat`.  The following are equivalent:
(1) `(ξ, ζ⁻¹)` are mates; (2) the counit is transnatural; (3) the unit is transnatural;
(4) the Hom-set square commutes; (5) `(F, ξ) ⊣ (G, ζ)` in `Trans` with the same unit and counit,
here in the unit/counit form `IsTransAdjunction` (equivalent to an adjunction in the bicategory
`Trans` by `Trans.isTransAdjunction_iff`; the TFAE with that form of (5) is `Trans.areMates_tfae`).
The equivalence of (1)–(4) is that of the characterizations of mates (`mate_eq_tfae`) for the pair
`(ξ, ζ⁻¹)`.  `T` and `T'` are arbitrary endofunctors, and the categories are in arbitrary universes.
-/
@[paper GL26 "lem:equiv_transadj" "unit and counit transnatural, any universes"]
theorem areMates_tfae_isTransAdjunction :
    List.TFAE [AreMates adj ξ ζ, CounitTransnatural adj ξ ζ, UnitTransnatural adj ξ ζ,
      HomSquare adj ξ ζ, IsTransAdjunction adj ξ ζ] := by
  have h := mate_eq_tfae adj adj ξ.hom ζ.inv
  rw [← areMates_iff] at h
  tfae_have 1 ↔ 2 := (h.out 1 2).trans (counitTransnatural_iff_counitSquare adj ξ ζ).symm
  tfae_have 1 ↔ 3 := (h.out 1 3).trans (unitTransnatural_iff_unitSquare adj ξ ζ).symm
  tfae_have 1 ↔ 4 := (h.out 1 4).trans (homSquare_iff_homLadder adj ξ ζ).symm
  tfae_have 5 → 3 := fun h₅ ↦ (isTransAdjunction_iff_and.1 h₅).1
  tfae_have 3 → 5 := fun h₃ ↦
    isTransAdjunction_iff_and.2 ⟨h₃, tfae_1_iff_2.1 (tfae_1_iff_3.2 h₃)⟩
  tfae_finish

/-- If the unit and the counit are transnatural, then `ζ` is determined by `ξ`: `ζ⁻¹` is the mate of
`ξ`. -/
private lemma inv_eq_mate_of_isTransAdjunction (h : IsTransAdjunction adj ξ ζ) :
    ζ.inv = mate adj adj ξ.hom := by
  have h₁ : AreMates adj ξ ζ := ((areMates_tfae_isTransAdjunction adj ξ ζ).out 5 1).1 h
  exact (areMates_iff.1 h₁).symm

end B4

section B5

variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T')

/-- If `T` and `T'` are equivalences and `ξ` is an isomorphism, then the right mate
`T G ⟶ G T'` of `ξ` is an isomorphism (`isIso_mate_iff_of_isEquivalence`). -/
lemma isIso_mate [T.IsEquivalence] [T'.IsEquivalence] : IsIso (mate adj adj ξ.hom) :=
  (isIso_mate_iff_of_isEquivalence adj adj ξ.hom).2 inferInstance

/-- The translation isomorphism `ζ : G T' ≅ T G` of the right adjoint, defined as the inverse
of the mate of `ξ`. -/
noncomputable def rightAdjointIso [T.IsEquivalence] [T'.IsEquivalence] : T' ⋙ G ≅ G ⋙ T :=
  haveI := isIso_mate adj ξ
  (asIso (mate adj adj ξ.hom)).symm

/-- **Lemma B.5(1)** (`lem:adj_in_trans`).  Let `(F, ξ) : (C, T) → (C', T')` be a
1-morphism of categories with translation (`T`, `T'` autoequivalences) and `adj : F ⊣ G` an
adjunction in `Cat`.  There is a unique `ζ : G T' ≅ T G` such that `η` and `ε` are
transnatural, i.e. `(F, ξ) ⊣ (G, ζ)` in `Trans` with unit and counit those of `adj`.  It is
`rightAdjointIso adj ξ`, the inverse of the mate of `ξ`.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ be a functor
of categories with translation. […] Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a
right adjoint in $\mathbf{Trans}$ in a unique way. Namely, suppose $F$ has a right adjoint $G$ in
$\mathbf{Cat}$, with unit and counit $\eta$ and $\epsilon$. Then there is a unique natural
transformation $\zeta\colon GT^\prime\cong TG$ such that $\eta$ and $\epsilon$ are transnatural.
Thus $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Trans}$ with unit and counit $\eta$ and $\epsilon$. […]

An adjunction in $\mathbf{Trans}$ is given by its unit and counit (`IsTransAdjunction`;
`Trans.isTransAdjunction_iff` compares it with Mathlib's `Bicategory.Adjunction`). -/
@[paper GL26 "lem:adj_in_trans" "(uniqueness)"]
theorem existsUnique_isTransAdjunction [T.IsEquivalence] [T'.IsEquivalence] :
    ∃! ζ : T' ⋙ G ≅ G ⋙ T, IsTransAdjunction adj ξ ζ := by
  refine ⟨rightAdjointIso adj ξ, ?_, fun ζ hζ ↦ ?_⟩
  · have h1 : AreMates adj ξ (rightAdjointIso adj ξ) := areMates_iff.2 rfl
    have := areMates_tfae_isTransAdjunction adj ξ (rightAdjointIso adj ξ)
    exact (this.out 1 5).1 h1
  · have h := inv_eq_mate_of_isTransAdjunction adj ξ ζ hζ
    ext1
    rw [← Iso.inv_eq_inv]
    exact h

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), first sentence: `F` has a right adjoint
in `Cat` if and only if `(F, ξ)` has a right adjoint in `Trans`.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ be a functor
of categories with translation. […] $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it
has a right adjoint in $\mathbf{Trans}$. […]

An adjunction in $\mathbf{Trans}$ is given by its unit and counit (`IsTransAdjunction`;
`Trans.isTransAdjunction_iff` compares it with Mathlib's `Bicategory.Adjunction`). -/
@[paper GL26 "lem:adj_in_trans"]
theorem isLeftAdjoint_iff_exists_isTransAdjunction [T.IsEquivalence] [T'.IsEquivalence] :
    F.IsLeftAdjoint ↔
      ∃ (G : C' ⥤ C) (ζ : T' ⋙ G ≅ G ⋙ T) (adj : F ⊣ G), IsTransAdjunction adj ξ ζ := by
  constructor
  · intro _
    let adj := Adjunction.ofIsLeftAdjoint F
    obtain ⟨ζ, hζ, -⟩ := existsUnique_isTransAdjunction adj ξ
    exact ⟨_, ζ, adj, hζ⟩
  · rintro ⟨G, -, adj, -⟩
    exact adj.isLeftAdjoint

/-- **Lemma B.5(2)** (`lem:equiv_in_trans`).  `F` is an equivalence in `Cat` if and
only if `(F, ξ)` is an equivalence in `Trans`: there are `(G, ζ)` and transnatural
isomorphisms `𝟭 ≅ (G, ζ)(F, ξ)` and `(F, ξ)(G, ζ) ≅ 𝟭`.
The source takes `T` and `T'` to be autoequivalences; here they are arbitrary endofunctors, since
the right mate of `ξ` with respect to an adjoint equivalence is an isomorphism
(`DCAG.CategoricalPreliminaries.isIso_mate`).

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ be a functor
of categories with translation. […] $F$ is an equivalence in $\mathbf{Cat}$ if, and only if, it is
an equivalence in $\mathbf{Trans}$. -/
@[paper GL26 "lem:equiv_in_trans"]
theorem isEquivalence_iff_exists_isTransnatural :
    F.IsEquivalence ↔
      ∃ (G : C' ⥤ C) (ζ : T' ⋙ G ≅ G ⋙ T) (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 C'),
        IsTransnatural (idIso T) (compIso ξ ζ) u.hom ∧
          IsTransnatural (compIso ζ ξ) (idIso T') v.hom := by
  constructor
  · intro _
    let adj : F ⊣ F.inv := F.asEquivalence.toAdjunction
    have := DCAG.CategoricalPreliminaries.isIso_mate adj adj ξ.hom
    let ζ : T' ⋙ F.inv ≅ F.inv ⋙ T := (asIso (mate adj adj ξ.hom)).symm
    have h1 : AreMates adj ξ ζ := areMates_iff.2 rfl
    have h5 := isTransAdjunction_iff_and.1
      (((areMates_tfae_isTransAdjunction adj ξ ζ).out 1 5).1 h1)
    exact ⟨F.inv, ζ, F.asEquivalence.unitIso, F.asEquivalence.counitIso,
      unitTransnatural_iff.1 h5.1, counitTransnatural_iff.1 h5.2⟩
  · rintro ⟨G, -, u, v, -, -⟩
    exact (CategoryTheory.Equivalence.mk F G u v).isEquivalence_functor

end B5

section B5Left

variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), "there is a similar statement for left adjoints": let
`(G, ζ) : (C', T') → (C, T)` be a 1-morphism of categories with translation (`T`, `T'`
autoequivalences) and `adj : F ⊣ G` an adjunction in `Cat`.  There is a unique
`ξ : F T ≅ T' F` such that `η` and `ε` are transnatural, i.e. `(F, ξ) ⊣ (G, ζ)` in `Trans`.
By duality: `ξ` is the left mate of `ζ⁻¹`, an isomorphism by `isIso_mate_iff_of_isEquivalence`; it
is unique, since `ξ` and `ζ⁻¹` are mates as soon as `η` and `ε` are transnatural.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ be a functor
of categories with translation. […] Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a
right adjoint in $\mathbf{Trans}$ in a unique way. Namely, suppose $F$ has a right adjoint $G$ in
$\mathbf{Cat}$, with unit and counit $\eta$ and $\epsilon$. Then there is a unique natural
transformation $\zeta\colon GT^\prime\cong TG$ such that $\eta$ and $\epsilon$ are transnatural.
Thus $(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Trans}$ with unit and counit $\eta$ and $\epsilon$. There
is a similar statement for left adjoints.

An adjunction in $\mathbf{Trans}$ is given by its unit and counit (`IsTransAdjunction`;
`Trans.isTransAdjunction_iff` compares it with Mathlib's `Bicategory.Adjunction`). -/
@[paper GL26 "lem:adj_in_trans" "(left adjoints, uniqueness)"]
theorem existsUnique_isTransAdjunction_left [T.IsEquivalence] [T'.IsEquivalence] :
    ∃! ξ : T ⋙ F ≅ F ⋙ T', IsTransAdjunction adj ξ ζ := by
  let α : T ⋙ F ⟶ F ⋙ T' := (mateEquiv adj adj).symm ζ.inv
  have hα : mate adj adj α = ζ.inv := by
    rw [mate_eq_mateEquiv]
    exact (mateEquiv adj adj).apply_symm_apply ζ.inv
  have : IsIso (mate adj adj α) := hα ▸ inferInstance
  have : IsIso α := (isIso_mate_iff_of_isEquivalence adj adj α).1 inferInstance
  have h1 : AreMates adj (asIso α) ζ := areMates_iff.2 hα
  refine ⟨asIso α, ((areMates_tfae_isTransAdjunction adj (asIso α) ζ).out 1 5).1 h1,
    fun ξ hξ ↦ ?_⟩
  have h : AreMates adj ξ ζ := ((areMates_tfae_isTransAdjunction adj ξ ζ).out 5 1).1 hξ
  ext1
  exact (mateEquiv adj adj).injective (by
    rw [← mate_eq_mateEquiv, ← mate_eq_mateEquiv]
    exact (areMates_iff.1 h).trans hα.symm)

/-- **Lemma B.5(1)** (`lem:adj_in_trans`), for left adjoints, first sentence: `G` has a left
adjoint in `Cat` if and only if `(G, ζ)` has a left adjoint in `Trans`.

Source statement: Let $(F,\xi)\colon (\mathcal{C},T)\to(\mathcal{C}^\prime,T^\prime)$ be a functor
of categories with translation. […] $F$ has a right adjoint in $\mathbf{Cat}$ if, and only if, it
has a right adjoint in $\mathbf{Trans}$. […] There is a similar statement for left adjoints.

An adjunction in $\mathbf{Trans}$ is given by its unit and counit (`IsTransAdjunction`;
`Trans.isTransAdjunction_iff` compares it with Mathlib's `Bicategory.Adjunction`). -/
@[paper GL26 "lem:adj_in_trans" "(left adjoints)"]
theorem isRightAdjoint_iff_exists_isTransAdjunction [T.IsEquivalence] [T'.IsEquivalence] :
    G.IsRightAdjoint ↔
      ∃ (F : C ⥤ C') (ξ : T ⋙ F ≅ F ⋙ T') (adj : F ⊣ G), IsTransAdjunction adj ξ ζ := by
  constructor
  · intro _
    obtain ⟨ξ, hξ, -⟩ := existsUnique_isTransAdjunction_left (Adjunction.ofIsRightAdjoint G) ζ
    exact ⟨_, ξ, _, hξ⟩
  · rintro ⟨F, -, adj, -⟩
    exact adj.isRightAdjoint

end B5Left

end Trans

/-! ## Part II: triangulated categories -/

section ShiftDegreeOne

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasShift C ℤ] [HasShift D ℤ]
  {F₁ F₂ : C ⥤ D} [F₁.CommShift ℤ] [F₂.CommShift ℤ] (τ : F₁ ⟶ F₂)

omit [HasShift C ℤ] [HasShift D ℤ] [F₁.CommShift ℤ] [F₂.CommShift ℤ] in
/-- Two natural transformations agreeing at an object agree at every isomorphic object. -/
private lemma app_eq_app_of_iso {P Q : C ⥤ D} (α β : P ⟶ Q) {X Y : C} (e : X ≅ Y)
    (h : α.app X = β.app X) : α.app Y = β.app Y := by
  rw [← cancel_epi (P.map e.hom), α.naturality, β.naturality, h]

/-- Compatibility of `τ` with the shift by `a` implies compatibility with the shift by `-a`. -/
private lemma commShiftCore_of_add_eq_zero {a b : ℤ} (h : a + b = 0)
    (ha : NatTrans.CommShiftCore τ a) : NatTrans.CommShiftCore τ b := by
  have hX : ∀ X : C, (F₁.commShiftIso b).hom.app (X⟦a⟧) ≫ (τ.app (X⟦a⟧))⟦b⟧' =
      τ.app (X⟦a⟧⟦b⟧) ≫ (F₂.commShiftIso b).hom.app (X⟦a⟧) := by
    intro X
    rw [← cancel_mono (((F₂.commShiftIso a).hom.app X)⟦b⟧' ≫
      (shiftFunctorCompIsoId D a b h).hom.app (F₂.obj X))]
    rw [assoc, assoc, ← F₂.map_shiftFunctorCompIsoId_hom_app X a b h,
      ← τ.naturality, ← (shiftFunctor D b).map_comp_assoc,
      ← NatTrans.CommShiftCore.shift_app_comm τ ha X, (shiftFunctor D b).map_comp_assoc]
    have hn := (shiftFunctorCompIsoId D a b h).hom.naturality (τ.app X)
    dsimp at hn
    simp only [hn, F₁.map_shiftFunctorCompIsoId_hom_app X a b h, assoc, Functor.id_obj]
  refine ⟨?_⟩
  ext Y
  have hba : b + a = 0 := by lia
  refine app_eq_app_of_iso _ _ ((shiftFunctorCompIsoId C b a hba).app Y) ?_
  exact hX (Y⟦b⟧)

/-- A natural transformation between functors commuting with the shift by `ℤ` is compatible
with all shifts as soon as it is compatible with the shift by `1`. -/
lemma natTransCommShift_of_one (h1 : NatTrans.CommShiftCore τ (1 : ℤ)) :
    NatTrans.CommShift τ ℤ := by
  have hm1 := commShiftCore_of_add_eq_zero τ (by norm_num : (1 : ℤ) + -1 = 0) h1
  refine NatTrans.CommShift.of_core (fun n ↦ ?_)
  induction n using Int.induction_on with
  | zero => exact NatTrans.CommShiftCore.zero ℤ
  | succ i hi => exact hi.add h1
  | pred i hi => rw [sub_eq_add_neg]; exact hi.add hm1

end ShiftDegreeOne

section Triangulated

open Limits Pretriangulated

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

section B7

variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]

/-- **Lemma B.7** (`lem:transnat_is_trinat`) for functors of categories with translation out of a
triangulated category: a family `η A : F A ⟶ G A` is a trinatural transformation `(F, ξ) ⇒ (G, ζ)`
if and only if it is a transnatural transformation, i.e. natural and compatible with
`ξ = F.commShiftIso 1` and `ζ = G.commShiftIso 1` (`ζ ∘ η_T = T η ∘ ξ`).  Here `F`, `G` are not
assumed triangulated, and only the source category is triangulated; for triangulated functors it is
`isTrinaturalTriangulated_iff`. -/
@[paper GL26 "lem:transnat_is_trinat"
  "functors of categories with translation, source triangulated"]
theorem isTrinatural_iff (η : ∀ A : C, F.obj A ⟶ G.obj A) :
    IsTrinatural F G η ↔
      (∀ ⦃A B : C⦄ (f : A ⟶ B), F.map f ≫ η B = η A ≫ G.map f) ∧
        ∀ A : C, η (A⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app A =
          (F.commShiftIso (1 : ℤ)).hom.app A ≫ (η A)⟦(1 : ℤ)⟧' := by
  constructor
  · intro h
    refine ⟨fun A B f ↦ ?_, fun A ↦ ?_⟩
    · obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle f
      exact (isTrinatural_iff_forall_distTriang.1 h _ hT).1
    · have h3 : (F.map (𝟙 (A⟦(1 : ℤ)⟧)) ≫ (F.commShiftIso (1 : ℤ)).hom.app A) ≫
          (η A)⟦(1 : ℤ)⟧' =
          η (A⟦(1 : ℤ)⟧) ≫ G.map (𝟙 (A⟦(1 : ℤ)⟧)) ≫ (G.commShiftIso (1 : ℤ)).hom.app A :=
        (isTrinatural_iff_forall_distTriang.1 h _ (contractible_distinguished₂ A)).2.2
      rw [F.map_id, G.map_id, id_comp, id_comp] at h3
      exact h3.symm
  · rintro ⟨hnat, hsh⟩
    refine isTrinatural_iff_forall_distTriang.2 fun T _ ↦ ?_
    refine ⟨hnat _, hnat _, ?_⟩
    rw [assoc, ← hsh, reassoc_of% (hnat T.mor₃)]

/-- **Lemma B.7** (`lem:transnat_is_trinat`).  Let `(F, ξ), (G, ζ) : (D, T) → (D', T')` be
triangulated functors between triangulated categories.  A collection of morphisms
`η A : F A ⟶ G A` defines a trinatural transformation `(F, ξ) ⇒ (G, ζ)` if and only if it
defines a transnatural transformation `(F, ξ) ⇒ (G, ζ)`: it is natural and compatible with
`ξ = F.commShiftIso 1` and `ζ = G.commShiftIso 1` (`ζ ∘ η_T = T η ∘ ξ`).  A corollary of
`isTrinatural_iff`, which does not use that `F`, `G` and the target are triangulated.

Source statement: Let $(F,\xi),(G,\zeta)\colon (\mathcal{D},T)\to(\mathcal{D}^\prime,T^\prime)$ be
triangulated functors between triangulated categories. A collection of morphisms $\eta_A\colon FA\to
GA$, $A\in\mathcal{D}$, defines a trinatural transformation $(F,\xi)\Rightarrow (G,\zeta)$ if, and
only if, it defines a transnatural transformation $(F,\xi)\Rightarrow (G,\zeta)$.

For given `ξ` and `ζ` the `CommShift` structures are `Functor.CommShift.ofOne ξ` and
`Functor.CommShift.ofOne ζ`, whose isomorphisms in degree one are `ξ` and `ζ`. -/
@[paper GL26 "lem:transnat_is_trinat"]
theorem isTrinaturalTriangulated_iff [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [F.IsTriangulated] [G.IsTriangulated] (η : ∀ A : C, F.obj A ⟶ G.obj A) :
    IsTrinaturalTriangulated F G η ↔
      (∀ ⦃A B : C⦄ (f : A ⟶ B), F.map f ≫ η B = η A ≫ G.map f) ∧
        ∀ A : C, η (A⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app A =
          (F.commShiftIso (1 : ℤ)).hom.app A ≫ (η A)⟦(1 : ℤ)⟧' :=
  isTrinatural_iff η

/-- A natural transformation compatible with the shifts (Mathlib's `NatTrans.CommShift`) is
trinatural. -/
lemma isTrinatural_of_commShift (α : F ⟶ G) [NatTrans.CommShift α ℤ] :
    IsTrinatural F G α.app :=
  (isTrinatural_iff α.app).2 ⟨fun _ _ f ↦ α.naturality f,
    fun X ↦ (NatTrans.shift_app_comm α (1 : ℤ) X).symm⟩

/-- A trinatural natural transformation is compatible with all shifts. -/
lemma commShift_of_isTrinatural (α : F ⟶ G) (h : IsTrinatural F G α.app) :
    NatTrans.CommShift α ℤ := by
  have h1 := ((isTrinatural_iff α.app).1 h).2
  refine natTransCommShift_of_one α ⟨?_⟩
  ext X
  exact (h1 X).symm

/-- A trinatural transformation given by its components (`IsTrinatural`) as a `Trinatural`: it is
natural and compatible with the shifts in every degree (`isTrinatural_iff`). -/
@[simps]
def Trinatural.ofIsTrinatural (η : ∀ A : C, F.obj A ⟶ G.obj A) (h : IsTrinatural F G η) :
    Trinatural F G where
  toNatTrans := ⟨η, ((isTrinatural_iff η).1 h).1⟩
  comm_shift X n := by
    let α : F ⟶ G := ⟨η, ((isTrinatural_iff η).1 h).1⟩
    have := commShift_of_isTrinatural α h
    exact NatTrans.shift_app_comm α n X
  triangle_lift T hT := by
    have h' := isTrinatural_iff_forall_distTriang.1 h T hT
    exact ⟨{ hom₁ := η T.obj₁
             hom₂ := η T.obj₂
             hom₃ := η T.obj₃
             comm₁ := h'.1
             comm₂ := h'.2.1
             comm₃ := h'.2.2 }, rfl, rfl, rfl⟩

/-- The inverse of a trinatural isomorphism is trinatural: trinatural isomorphisms are the
2-isomorphisms of `Triang`. -/
lemma IsTrinatural.inv (e : F ≅ G) (h : IsTrinatural F G e.hom.app) :
    IsTrinatural G F e.inv.app := by
  have := commShift_of_isTrinatural e.hom h
  exact isTrinatural_of_commShift e.inv

variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]

omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [Preadditive D] in
/-- **Lemma B.7** (`lem:transnat_is_trinat`) for a natural transformation `α : F ⟶ G` of
triangulated functors; the following are equivalent:
(1) `α` is trinatural (`IsTrinatural`); (2) `α` is transnatural for the degree-1
translation isomorphisms (`Trans.IsTransnatural`); (3) Mathlib's `NatTrans.CommShift α ℤ`
(compatibility with the shift in every degree); (4) `α` underlies a
`DCAG.CategoricalPreliminaries.Trinatural F G`.  (3) ⇒ (4) is `Trinatural.ofNatTrans`. -/
@[paper GL26 "lem:transnat_is_trinat" "for a natural transformation"]
theorem isTrinatural_tfae (α : F ⟶ G) :
    List.TFAE [IsTrinatural F G α.app,
      Trans.IsTransnatural (F.commShiftIso (1 : ℤ)) (G.commShiftIso (1 : ℤ)) α,
      NatTrans.CommShift α ℤ, ∃ t : Trinatural F G, t.toNatTrans = α] := by
  tfae_have 1 ↔ 2 := by
    rw [isTrinatural_iff]
    exact ⟨fun h ↦ Trans.isTransnatural_iff.2 h.2,
      fun h ↦ ⟨fun _ _ f ↦ α.naturality f, Trans.isTransnatural_iff.1 h⟩⟩
  tfae_have 1 → 3 := commShift_of_isTrinatural α
  tfae_have 3 → 1 := fun _ ↦ isTrinatural_of_commShift α
  tfae_have 3 → 4 := fun _ ↦ ⟨Trinatural.ofNatTrans α, Trinatural.toNatTrans_ofNatTrans α⟩
  tfae_have 4 → 2 := by
    rintro ⟨t, rfl⟩
    exact Trans.isTransnatural_iff.2 fun X ↦ (t.comm_shift X 1).symm
  tfae_finish

end B7

section B10

variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), existence.  Let `F` be a triangulated functor
and `adj : F ⊣ G` an adjunction in `Cat`.  With the translation structure
`adj.rightAdjointCommShift ℤ` of Mathlib on `G`, the functor `G` is triangulated (Mathlib's
`Adjunction.isTriangulated_rightAdjoint`; compare [Lipman, (3.3.8)]), `adj` is an adjunction of
triangulated functors (`Adjunction.IsTriangulated`), and the unit and counit are trinatural, being
compatible with the shifts; so `(F, ξ) ⊣ (G, ζ)` in `Triang`.  The degree-one translation
isomorphism of this structure is the unique `ζ` for which `η` is transnatural
(`existsUnique_unitTransnatural`).

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. $F$ has a
right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint in $\mathbf{Triang}$.
Actually, a right adjoint to $F$ in $\mathbf{Cat}$ promotes to a right adjoint in $\mathbf{Triang}$
in a unique way. Namely, let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$ with unit $\eta\colon
\operatorname{id} \to GF$ and counit $\epsilon\colon FG \to \operatorname{id}$. Then there is a
unique natural isomorphism $\zeta\colon GT\cong TG$ such that $\eta$ is transnatural. Moreover,
$(G,\zeta)$ is a triangulated functor, and $\eta$ and $\epsilon$ are trinatural. Therefore,
$(F,\xi)\dashv(G,\zeta)$ in $\mathbf{Triang}$ with unit and counit $\eta$ and $\epsilon$. […]

The first sentence follows: a right adjoint in $\mathbf{Triang}$ is one in $\mathbf{Cat}$, and the
converse is this statement.  For a given `ξ` the `CommShift` structure of `F` is
`Functor.CommShift.ofOne ξ`, and `F` is triangulated for it if and only if `(F, ξ)` is
(`Functor.isTriangulated_ofOne_iff`). -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(existence)"]
theorem isTriangulated_rightAdjoint_and_isTrinatural :
    letI := adj.rightAdjointCommShift ℤ
    G.IsTriangulated ∧ adj.IsTriangulated ∧
      IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  exact ⟨inferInstance, Adjunction.IsTriangulated.mk' adj, isTrinatural_of_commShift _,
    isTrinatural_of_commShift _⟩

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] in
/-- If the unit of `adj : F ⊣ G` is trinatural for `CommShift ℤ` structures on `F` and `G`, it is
transnatural for the translation isomorphisms `F.commShiftIso n`, `G.commShiftIso n` of every
degree `n`. -/
lemma unitTransnatural_commShiftIso [G.CommShift ℤ]
    (hη : IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app) (n : ℤ) :
    Trans.UnitTransnatural adj (F.commShiftIso n) (G.commShiftIso n) := by
  have := commShift_of_isTrinatural _ hη
  intro X
  have := NatTrans.shift_app_comm adj.unit n X
  simp only [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app,
    Functor.id_obj, Functor.comp_obj, id_comp] at this
  simpa using this.symm

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), the translation isomorphism: for a
triangulated functor `F` and an adjunction `adj : F ⊣ G` in `Cat`, the degree-one translation
isomorphism `ζ` of Mathlib's structure `adj.rightAdjointCommShift ℤ` on `G` makes the unit `η`
transnatural.  With `existsUnique_unitTransnatural` and
`isTriangulated_rightAdjoint_and_isTrinatural`, this says that the unique `ζ` for which `η` is
transnatural makes `(G, ζ)` a triangulated functor and `η`, `ε` trinatural.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. […] Namely,
let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$ with unit $\eta\colon \operatorname{id} \to GF$
and counit $\epsilon\colon FG \to \operatorname{id}$. Then there is a unique natural isomorphism
$\zeta\colon GT\cong TG$ such that $\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated
functor, and $\eta$ and $\epsilon$ are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in
$\mathbf{Triang}$ with unit and counit $\eta$ and $\epsilon$. […] -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(translation isomorphism)"]
theorem unitTransnatural_rightAdjointCommShift :
    letI := adj.rightAdjointCommShift ℤ
    Trans.UnitTransnatural adj (F.commShiftIso (1 : ℤ)) (G.commShiftIso (1 : ℤ)) := by
  let := adj.rightAdjointCommShift ℤ
  exact unitTransnatural_commShiftIso adj
    (isTriangulated_rightAdjoint_and_isTrinatural adj).2.2.1 1

omit [HasZeroObject C] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [F.IsTriangulated] in
/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), uniqueness: for an adjunction `F ⊣ G` in `Cat`
with unit `η`, where `(F, ξ)` is a functor of categories with translation, there is a unique natural
isomorphism `ζ : G T ≅ T G` such that `η` is transnatural.  By `unitTransnatural_commShiftIso` and
`isTriangulated_rightAdjoint_and_isTrinatural`, this `ζ` is the translation isomorphism of the
triangulated structure of `G`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. […] Namely,
let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$ with unit $\eta\colon \operatorname{id} \to GF$
and counit $\epsilon\colon FG \to \operatorname{id}$. Then there is a unique natural isomorphism
$\zeta\colon GT\cong TG$ such that $\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated
functor, and $\eta$ and $\epsilon$ are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in
$\mathbf{Triang}$ with unit and counit $\eta$ and $\epsilon$. […] -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(uniqueness)"]
theorem existsUnique_unitTransnatural :
    ∃! ζ : shiftFunctor D (1 : ℤ) ⋙ G ≅ G ⋙ shiftFunctor C (1 : ℤ),
      Trans.UnitTransnatural adj (F.commShiftIso (1 : ℤ)) ζ := by
  obtain ⟨ζ, hζ, -⟩ := Trans.existsUnique_isTransAdjunction adj (F.commShiftIso (1 : ℤ))
  have hη := (Trans.isTransAdjunction_iff_and.1 hζ).1
  refine ⟨ζ, hη, fun ζ' hζ' ↦ ?_⟩
  have h : Trans.AreMates adj (F.commShiftIso (1 : ℤ)) ζ :=
    ((Trans.areMates_tfae_isTransAdjunction adj _ ζ).out 3 1).1 hη
  have h' : Trans.AreMates adj (F.commShiftIso (1 : ℤ)) ζ' :=
    ((Trans.areMates_tfae_isTransAdjunction adj _ ζ').out 3 1).1 hζ'
  ext1
  rw [← Iso.inv_eq_inv]
  exact (Trans.areMates_iff.1 h').symm.trans (Trans.areMates_iff.1 h)

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] in
/-- Complement to **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`): in every degree the translation
isomorphism of the right adjoint is the inverse of the mate of that of `F`: if the unit is
trinatural then `(G.commShiftIso n)⁻¹` is the mate of `F.commShiftIso n`. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "the mate in all degrees"]
theorem commShiftIso_inv_eq_mate_of_isTrinatural_unit [G.CommShift ℤ]
    (hη : IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app) (n : ℤ) :
    (G.commShiftIso n).inv = mate adj adj (F.commShiftIso n).hom := by
  have h : Trans.AreMates adj (F.commShiftIso n) (G.commShiftIso n) :=
    ((Trans.areMates_tfae_isTransAdjunction adj (F.commShiftIso n)
      (G.commShiftIso n)).out 3 1).1 (unitTransnatural_commShiftIso adj hη n)
  exact (Trans.areMates_iff.1 h).symm

/-- Complement to **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), uniqueness in all degrees:
any `CommShift ℤ` structure on the right adjoint `G` for which the unit is trinatural is Mathlib's
`adj.rightAdjointCommShift ℤ`.  The two translation isomorphisms of degree one agree by
`existsUnique_unitTransnatural`, and a commutation with the shifts
by `ℤ` is determined in degree one (`Functor.CommShift.ext_of_one`). -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "uniqueness in all degrees"]
theorem commShift_eq_rightAdjointCommShift_of_isTrinatural_unit [inst : G.CommShift ℤ]
    (hη : IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app) :
    inst = adj.rightAdjointCommShift ℤ :=
  Functor.CommShift.ext_of_one ((existsUnique_unitTransnatural adj).unique
    (unitTransnatural_commShiftIso adj hη 1) (unitTransnatural_rightAdjointCommShift adj))

/-- **Lemma B.10(2)** (`lem:triequiv_iff_equiv`).  A triangulated functor `F` is an
equivalence in `Cat` if and only if it is an equivalence in `Triang`: there are a
triangulated functor `G` and trinatural isomorphisms `𝟭 ≅ F ⋙ G`, `G ⋙ F ≅ 𝟭`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. […] $F$ is an
equivalence in $\mathbf{Cat}$ if, and only if, it is an equivalence in $\mathbf{Triang}$. -/
@[paper GL26 "lem:triequiv_iff_equiv"]
theorem isEquivalence_iff_exists_isTrinatural :
    F.IsEquivalence ↔
      ∃ (G : D ⥤ C) (_ : G.CommShift ℤ), G.IsTriangulated ∧
        ∃ (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 D),
          IsTrinatural (𝟭 C) (F ⋙ G) u.hom.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) v.hom.app := by
  constructor
  · intro _
    let adj : F ⊣ F.inv := F.asEquivalence.toAdjunction
    obtain ⟨h1, -, h3, h4⟩ := isTriangulated_rightAdjoint_and_isTrinatural adj
    exact ⟨F.inv, adj.rightAdjointCommShift ℤ, h1, F.asEquivalence.unitIso,
      F.asEquivalence.counitIso, h3, h4⟩
  · rintro ⟨G, _, _, u, v, -, -⟩
    exact (CategoryTheory.Equivalence.mk F G u v).isEquivalence_functor

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), first sentence, for functors: a
triangulated functor `F` has a right adjoint in `Cat` if and only if it has a right adjoint in
`Triang`: a triangulated functor `G` and an adjunction `F ⊣ G` whose unit and counit are
trinatural.  The categories lie in arbitrary universes; the statement in the 2-category `Triang`
is `Triang.isLeftAdjoint_iff`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. $F$ has
a right adjoint in $\mathbf{Cat}$ if, and only if, it has a right adjoint in $\mathbf{Triang}$. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(functors)"]
theorem isLeftAdjoint_iff_exists_isTrinatural :
    F.IsLeftAdjoint ↔
      ∃ (G : D ⥤ C) (_ : G.CommShift ℤ) (adj : F ⊣ G), G.IsTriangulated ∧
        IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  constructor
  · intro _
    obtain ⟨h1, -, h3, h4⟩ :=
      isTriangulated_rightAdjoint_and_isTrinatural (Adjunction.ofIsLeftAdjoint F)
    exact ⟨_, (Adjunction.ofIsLeftAdjoint F).rightAdjointCommShift ℤ, _, h1, h3, h4⟩
  · rintro ⟨G, -, adj, -⟩
    exact adj.isLeftAdjoint

end B10

section B10Left

variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ] [G.IsTriangulated]

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", existence.  Let `G` be a triangulated functor and `adj : F ⊣ G` an adjunction in
`Cat`.  With the translation structure `adj.leftAdjointCommShift ℤ` of Mathlib on `F`, the
functor `F` is triangulated (Mathlib's `Adjunction.isTriangulated_leftAdjoint`), `adj` is an
adjunction of triangulated functors, and the unit and counit are trinatural, being compatible with
the shifts; so `(F, ξ) ⊣ (G, ζ)` in `Triang`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. […] Namely,
let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$ with unit $\eta\colon \operatorname{id} \to GF$
and counit $\epsilon\colon FG \to \operatorname{id}$. Then there is a unique natural isomorphism
$\zeta\colon GT\cong TG$ such that $\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated
functor, and $\eta$ and $\epsilon$ are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in
$\mathbf{Triang}$ with unit and counit $\eta$ and $\epsilon$. There is a similar statement for left
adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, existence)"]
theorem isTriangulated_leftAdjoint_and_isTrinatural :
    letI := adj.leftAdjointCommShift ℤ
    F.IsTriangulated ∧ adj.IsTriangulated ∧
      IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  exact ⟨inferInstance, Adjunction.IsTriangulated.mk' adj, isTrinatural_of_commShift _,
    isTrinatural_of_commShift _⟩

omit [HasZeroObject C] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] [G.IsTriangulated] in
/-- If the counit of `adj : F ⊣ G` is trinatural for `CommShift ℤ` structures on `F` and `G`, it is
transnatural for the translation isomorphisms `F.commShiftIso n`, `G.commShiftIso n` of every
degree `n`. -/
lemma counitTransnatural_commShiftIso [F.CommShift ℤ]
    (hε : IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app) (n : ℤ) :
    Trans.CounitTransnatural adj (F.commShiftIso n) (G.commShiftIso n) := by
  have := commShift_of_isTrinatural _ hε
  intro X
  have := NatTrans.shift_app_comm adj.counit n X
  simp only [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_id_hom_app,
    Functor.id_obj, Functor.comp_obj, comp_id] at this
  simpa using this.symm

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", the translation isomorphism: for a triangulated functor `G` and an adjunction
`adj : F ⊣ G` in `Cat`, the degree-one translation isomorphism `ξ` of Mathlib's structure
`adj.leftAdjointCommShift ℤ` on `F` makes the counit `ε` transnatural.  With
`existsUnique_counitTransnatural` and `isTriangulated_leftAdjoint_and_isTrinatural`, this says
that the unique `ξ` is the one for which `(F, ξ)` is a triangulated functor.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. […] Namely,
let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$ with unit $\eta\colon \operatorname{id} \to GF$
and counit $\epsilon\colon FG \to \operatorname{id}$. Then there is a unique natural isomorphism
$\zeta\colon GT\cong TG$ such that $\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated
functor, and $\eta$ and $\epsilon$ are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in
$\mathbf{Triang}$ with unit and counit $\eta$ and $\epsilon$. There is a similar statement for left
adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, translation isomorphism)"]
theorem counitTransnatural_leftAdjointCommShift :
    letI := adj.leftAdjointCommShift ℤ
    Trans.CounitTransnatural adj (F.commShiftIso (1 : ℤ)) (G.commShiftIso (1 : ℤ)) := by
  let := adj.leftAdjointCommShift ℤ
  exact counitTransnatural_commShiftIso adj
    (isTriangulated_leftAdjoint_and_isTrinatural adj).2.2.2 1

omit [HasZeroObject C] [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [G.IsTriangulated] in
/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", uniqueness: for an adjunction `F ⊣ G` in `Cat` with counit `ε`, where `(G, ζ)` is a
functor of categories with translation, there is a unique natural isomorphism `ξ : F T ≅ T F`
such that `ε` is transnatural (equivalently, `η` is, `Trans.areMates_tfae_isTransAdjunction`).
Existence is `Trans.existsUnique_isTransAdjunction_left`; `ξ` is unique, since `ξ` and `ζ⁻¹` are
mates as soon as `ε` is transnatural.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. […] Namely,
let $G$ be a right adjoint to $F$ in $\mathbf{Cat}$ with unit $\eta\colon \operatorname{id} \to GF$
and counit $\epsilon\colon FG \to \operatorname{id}$. Then there is a unique natural isomorphism
$\zeta\colon GT\cong TG$ such that $\eta$ is transnatural. Moreover, $(G,\zeta)$ is a triangulated
functor, and $\eta$ and $\epsilon$ are trinatural. Therefore, $(F,\xi)\dashv(G,\zeta)$ in
$\mathbf{Triang}$ with unit and counit $\eta$ and $\epsilon$. There is a similar statement for left
adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, uniqueness)"]
theorem existsUnique_counitTransnatural :
    ∃! ξ : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ),
      Trans.CounitTransnatural adj ξ (G.commShiftIso (1 : ℤ)) := by
  obtain ⟨ξ, hξ, -⟩ := Trans.existsUnique_isTransAdjunction_left adj (G.commShiftIso (1 : ℤ))
  have hε := (Trans.isTransAdjunction_iff_and.1 hξ).2
  refine ⟨ξ, hε, fun ξ' hξ' ↦ ?_⟩
  have h : Trans.AreMates adj ξ (G.commShiftIso (1 : ℤ)) :=
    ((Trans.areMates_tfae_isTransAdjunction adj ξ _).out 2 1).1 hε
  have h' : Trans.AreMates adj ξ' (G.commShiftIso (1 : ℤ)) :=
    ((Trans.areMates_tfae_isTransAdjunction adj ξ' _).out 2 1).1 hξ'
  ext1
  exact (mateEquiv adj adj).injective (by
    rw [← mate_eq_mateEquiv, ← mate_eq_mateEquiv]
    exact (Trans.areMates_iff.1 h').trans (Trans.areMates_iff.1 h).symm)

/-- Complement to **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement
for left adjoints", uniqueness in all degrees: any `CommShift ℤ` structure on the left adjoint `F`
for which the counit is trinatural is Mathlib's `adj.leftAdjointCommShift ℤ`.  The two translation
isomorphisms of degree one agree by `existsUnique_counitTransnatural`, and a commutation with the
shifts by `ℤ` is determined in degree one (`Functor.CommShift.ext_of_one`).

The source statement is quoted at `Triang.isRightAdjoint_iff`. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(left adjoints, uniqueness in all degrees)"]
theorem commShift_eq_leftAdjointCommShift_of_isTrinatural_counit [inst : F.CommShift ℤ]
    (hε : IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app) :
    inst = adj.leftAdjointCommShift ℤ :=
  Functor.CommShift.ext_of_one ((existsUnique_counitTransnatural adj).unique
    (counitTransnatural_commShiftIso adj hε 1) (counitTransnatural_leftAdjointCommShift adj))

/-- **Lemma B.10(1)** (`lem:triadjoint_iff_adjoint`), "there is a similar statement for left
adjoints", first sentence, for functors: a triangulated functor `G` has a left adjoint in `Cat`
if and only if it has a left adjoint in `Triang`: a triangulated functor `F` and an adjunction
`F ⊣ G` whose unit and counit are trinatural.  The categories lie in arbitrary universes; the
statement in the 2-category `Triang` is `Triang.isRightAdjoint_iff`.

Source statement: Let $(F,\xi)$ be a triangulated functor of triangulated categories. [...] There is
a similar statement for left adjoints. -/
@[paper GL26 "lem:triadjoint_iff_adjoint" "(functors, left adjoints)"]
theorem isRightAdjoint_iff_exists_isTrinatural :
    G.IsRightAdjoint ↔
      ∃ (F : C ⥤ D) (_ : F.CommShift ℤ) (adj : F ⊣ G), F.IsTriangulated ∧
        IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app := by
  constructor
  · intro _
    obtain ⟨h1, -, h3, h4⟩ :=
      isTriangulated_leftAdjoint_and_isTrinatural (Adjunction.ofIsRightAdjoint G)
    exact ⟨_, (Adjunction.ofIsRightAdjoint G).leftAdjointCommShift ℤ, _, h1, h3, h4⟩
  · rintro ⟨F, -, adj, -⟩
    exact adj.isRightAdjoint

end B10Left

end Triangulated

end DCAG.CategoricalPreliminaries
