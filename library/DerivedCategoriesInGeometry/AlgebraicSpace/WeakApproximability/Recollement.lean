/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FppfMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocusRelativeSizeBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteCoproductLargeValued
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardShift
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.HomVanishing
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.OpenPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.StandardTStructure
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt
public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout
public import TriangulatedCategories.StacksBridges
public import TriangulatedCategories.VerdierLocalization.KernelAdjoint
public import TriangulatedCategories.WeakApproximability.Recollement

/-!
# The open–closed recollement of `D_{qc,W}(X)` over an algebraic space (GL26 Lemmas A.4, A.6)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma A.4** (`lem:spacey_recollement`): for `X` a quasi-compact quasi-separated algebraic
space, `j : U ⟶ X` a quasi-compact open immersion, `Z = |X| ∖ |U|` and `W ⊆ |X|` closed with
quasi-compact complement, there is a recollement
`D_{qc,|U| ∩ W}(U) → D_{qc,W}(X) → D_{qc,W ∩ Z}(X)` in which `Rj_*` and the natural inclusion
`i_*` are the middle functors and `Lj^*` is the left adjoint of `Rj_*`.  The right adjoints `j^!_W`
of `Rj_*` and `i^!` of `i_*` and the left adjoint `i^*` of `i_*` are constructed here.

GL26 **Lemma A.6** (`lem:etale_nbhd_preferred_class_equivalences`): for an elementary
distinguished square `(U ⊆ X, f : V ⟶ X)` and `Z = |X| ∖ |U|`, the restrictions of `Lf^*` and
`Rf_*` are inverse `t`-exact equivalences `D_{qc,Z}(X) ≃ D_{qc,f⁻¹ Z}(V)`, also on bounded objects.

## Main definitions

* `pushFullyFaithful`: `Rj_*` is fully faithful on `D(𝒪_U)` for an open immersion `j`.

## Main results

* `RecollementOfAdjoints.Data.toRecollement` (no geometry): six exact functors in two adjoint
  triples `i^* ⊣ i_* ⊣ i^!`, `j_! ⊣ j^* ⊣ j_*`, with `i_*`, `j_!` fully faithful and
  `ker i^* = ess. im. j_!`, form a recollement (`DCAG.WeakApproximability.Recollement`): the
  two gluing triangles are constructed, with natural connecting maps (`exists_distinguished`,
  `exists_natural_connecting`), and `j_*` is fully faithful by `Adjunction.Triple`.
* `exists_recollement_dqcZ_of_isOpenImmersion`: **GL26 Lemma A.4**, the recollement with supports
  (the first claim of the lemma is
  the case `W = |X|`).
* `isIso_edsAdj_unit_counit_and_tExact`: **GL26 Lemma A.6**, clause (1), for every closed `W ⊆ Z`
  (for LP26 Proposition 5.8, `W = T ∩ S`): the unit and counit of the restricted adjunction
  `Lf^* ⊣ Rf_*` (`edsAdj`) are invertible and both functors are `t`-exact (Mathlib's
  `Functor.TExact`) for the standard `t`-structures (`standardTStructure`).
  `isBounded_pullZ_iff_and_isBounded_pushZ_edsEtaleMap`
  is clause (2), `isIso_edsAdj_unit_counit_and_preserves_isLE_isGE` the elementary form.
* `isLE_isGE_rightAdjoint_of_equivalence` (no geometry): the inverse of a `t`-exact equivalence is
  `t`-exact.

## Implementation notes

The proof uses AxiomMath's `smallEtaleDerivedModulePullbackIsoEtale`,
`isIso_unit_derivedRestrict_of_cohomologySupportedOn` (Stacks 08GG),
`isIso_counit_derivedPushforward_of_cohomologySupportedOn` (Stacks 08GG),
`qcohDerived_derivedModulePushforward_obj` and
`derivedQuasicoherent_smallEtaleDerivedModulePullback` (Stacks 08F4).

### Formal statements

* `D_{qc,T}(X)` is `AlgebraicSpace.DqcZ X T` (AxiomMath's `D_{QCoh,T}(𝒪_X)`); `|U| ∩ W` is
  `|j|⁻¹ W ⊆ |U|`, `Z` is `(Set.range |j|)ᶜ`; `Rj_*`, `Lj^*` are `AlgebraicSpace.push j`,
  `AlgebraicSpace.pull j` restricted (`pushZ`, `pullZ`), and `i_*` is the inclusion `inclZ`.
* A recollement `D_Z → D → D_U` is `DCAG.WeakApproximability.Recollement`: two adjoint triples
  `i^* ⊣ i_* ⊣ i^!` and `j_! ⊣ j^* ⊣ j_*` with two gluing triangles ([LP26, Setup 4.1]).  Here `D_Z`
  is `D_{qc,|j|⁻¹ W}(U)` and `D_U` is `D_{qc,W ∩ Z}(X)`; the functors on the left are those of the
  recollement, on the right those of the lemma: `i^* = Lj^*`, `i_* = Rj_*`, `i^! = j^!_W`;
  `j_! = i_*`, `j^* = i^!`, `j_* = i^*`.
* "Compactly generated" and "preserves small coproducts" are for `Type u`-indexed direct sums,
  the sums of AxiomMath's model of `D(𝒪_X)` (morphisms in `Type (u + 1)`).
* Lemma A.4 records the identification of `i^*`, `i_*`, `j_!` of the recollement with `Lj^*`,
  `Rj_*` and the inclusion (isomorphisms after the inclusions into `D(𝒪)`); the right adjoints are
  existential (unique up to isomorphism).

## References

* [GL26] Lemmas A.2, A.3, A.4 and A.6.
* [LP26] Proposition 5.8, Setup 4.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04K5, 06UQ, 073B, 079Q, 08DZ, 08F4,
  08FA, 08GF, 08GG, 08GM, 08H6, 0A8G, 0AEC, 0AED, 0AFJ, 0CQS.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.WeakApproximability.RecollementOfAdjoints

section Connecting

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  {F₁ : C₁ ⥤ D} {G₁ : D ⥤ C₁} (adj₁ : F₁ ⊣ G₁)
  {G₂ : D ⥤ C₂} {F₂ : C₂ ⥤ D} (adj₂ : G₂ ⊣ F₂)

include adj₂ in
/-- Maps out of `F₂ G₂ X` into the image of `F₂` are determined by their composite with the
unit. -/
lemma unit_cancel [F₂.Full] {X : D} {Z : C₂} {c c' : F₂.obj (G₂.obj X) ⟶ F₂.obj Z}
    (h : adj₂.unit.app X ≫ c = adj₂.unit.app X ≫ c') : c = c' := by
  obtain ⟨g, rfl⟩ := F₂.map_surjective c
  obtain ⟨g', rfl⟩ := F₂.map_surjective c'
  have h' : adj₂.homEquiv _ _ g = adj₂.homEquiv _ _ g' := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]; exact h
  rw [(adj₂.homEquiv _ _).injective h']

include adj₁ in
/-- Maps from the image of `F₁` into `F₁ G₁ Y` are determined by their composite with the
counit. -/
lemma counit_cancel [F₁.Full] {Y : D} {N : C₁} {a a' : F₁.obj N ⟶ F₁.obj (G₁.obj Y)}
    (h : a ≫ adj₁.counit.app Y = a' ≫ adj₁.counit.app Y) : a = a' := by
  obtain ⟨g, rfl⟩ := F₁.map_surjective a
  obtain ⟨g', rfl⟩ := F₁.map_surjective a'
  have h' : (adj₁.homEquiv _ _).symm g = (adj₁.homEquiv _ _).symm g' := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]; exact h
  rw [(adj₁.homEquiv _ _).symm.injective h']

variable [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]

include adj₁ adj₂ in
/-- **The gluing triangle with the counit and the unit.**  If `F₁` is full, maps
from the image of `F₁` to the shifts of the image of `F₂` vanish, and the unit
`X ⟶ F₂ G₂ X` sits in a distinguished triangle `K ⟶ X ⟶ F₂ G₂ X ⟶ K[1]` with `K` in the
essential image of `F₁`, then `F₁ G₁ X ⟶ X ⟶ F₂ G₂ X ⟶ (F₁ G₁ X)[1]`, with the counit and the
unit as its first two maps, is distinguished for a suitable third map. -/
lemma exists_distinguished [F₁.Full] (horth : ∀ (N : C₁) (Z : C₂) (n : ℤ)
      (f : F₁.obj N ⟶ (F₂.obj Z)⟦n⟧), f = 0)
    (X : D) (K : D) (u : K ⟶ X) (w : F₂.obj (G₂.obj X) ⟶ K⟦(1 : ℤ)⟧)
    (hT : Triangle.mk u (adj₂.unit.app X) w ∈ distTriang D) (N : C₁) (e : K ≅ F₁.obj N) :
    ∃ δ : F₂.obj (G₂.obj X) ⟶ (F₁.obj (G₁.obj X))⟦(1 : ℤ)⟧,
      Triangle.mk (adj₁.counit.app X) (adj₂.unit.app X) δ ∈ distTriang D := by
  have horthK : ∀ (Z : C₂) (n : ℤ) (f : K ⟶ (F₂.obj Z)⟦n⟧), f = 0 := fun Z n f ↦ by
    rw [← cancel_epi e.inv, horth N Z n (e.inv ≫ f), comp_zero]
  have hεη : adj₁.counit.app X ≫ adj₂.unit.app X = 0 := by
    have h := horth (G₁.obj X) (G₂.obj X) 0
      ((adj₁.counit.app X ≫ adj₂.unit.app X) ≫ (shiftFunctorZero D ℤ).inv.app _)
    rw [← cancel_mono ((shiftFunctorZero D ℤ).inv.app _), h, zero_comp]
  obtain ⟨φ, hφ⟩ : ∃ φ : F₁.obj (G₁.obj X) ⟶ K, adj₁.counit.app X = φ ≫ u :=
    Triangle.coyoneda_exact₂ _ hT (adj₁.counit.app X) hεη
  let ψ : K ⟶ F₁.obj (G₁.obj X) := e.hom ≫ F₁.map (adj₁.homEquiv _ _ (e.inv ≫ u))
  have hψ : ψ ≫ adj₁.counit.app X = u := by
    simp [ψ, Adjunction.homEquiv_unit]
  have h₁ : φ ≫ ψ = 𝟙 _ := by
    apply counit_cancel adj₁
    rw [Category.assoc, hψ]
    simpa using hφ.symm
  have h₂ : ψ ≫ φ = 𝟙 _ := by
    rw [← sub_eq_zero]
    have hz : (ψ ≫ φ - 𝟙 K) ≫ u = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← hφ, hψ, Category.id_comp, sub_self]
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) _ hz
    have hg0 : g = 0 := horthK _ _ g
    rw [hg, hg0]
    exact zero_comp
  refine ⟨w ≫ ψ⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _ ?_⟩
  refine Triangle.isoMk _ _ ⟨φ, ψ, h₁, h₂⟩ (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simp [hφ]
  · simp
  · dsimp
    rw [Category.id_comp, Category.assoc, ← Functor.map_comp, h₂, CategoryTheory.Functor.map_id,
      Category.comp_id]

include adj₁ adj₂ in
/-- **Natural connecting maps.**  If, for every `X`, the triangle with the counit
`F₁ G₁ X ⟶ X` and the unit `X ⟶ F₂ G₂ X` can be completed to a distinguished triangle, and
`F₂` is full, then the third maps can be chosen naturally in `X`. -/
lemma exists_natural_connecting [F₂.Full]
    (h : ∀ X : D, ∃ δ : F₂.obj (G₂.obj X) ⟶ (F₁.obj (G₁.obj X))⟦(1 : ℤ)⟧,
      Triangle.mk (adj₁.counit.app X) (adj₂.unit.app X) δ ∈ distTriang D) :
    ∃ δ : G₂ ⋙ F₂ ⟶ G₁ ⋙ F₁ ⋙ shiftFunctor D (1 : ℤ), ∀ X : D,
      Triangle.mk (adj₁.counit.app X) (adj₂.unit.app X) (δ.app X) ∈ distTriang D := by
  choose δ hδ using h
  refine ⟨{ app := δ, naturality := fun X Y f ↦ ?_ }, hδ⟩
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism _ _ (hδ X) (hδ Y)
    (F₁.map (G₁.map f)) f (adj₁.counit.naturality f).symm
  have hc : c = F₂.map (G₂.map f) := unit_cancel adj₂ (by
    dsimp at hc₁ ⊢
    rw [hc₁]
    exact (adj₂.unit.naturality f))
  subst hc
  exact hc₂.symm

end Connecting

section Construction

universe vZ uZ vD uD vU uU

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]

variable (DZ D DU) in
/-- **The data of a recollement, without its triangles.**  Six exact functors in two adjoint
triples `i^* ⊣ i_* ⊣ i^!` and `j_! ⊣ j^* ⊣ j_*`, with `i_*` and `j_!` fully faithful, such that
the kernel of `i^*` is the essential image of `j_!`.  This is the shape in which a recollement
arises from a Verdier localization sequence with adjoints on both sides
(Krause, *Localization theory for triangulated categories*, §4; Gao–Psaroudakis, Lemma 2.2;
GL26, proof of Lemma A.4).  `Data.toRecollement` constructs the two gluing triangles, their
natural connecting maps and the remaining conditions of
`DCAG.WeakApproximability.Recollement`. -/
structure Data where
  /-- `i^*` -/
  iStar : D ⥤ DZ
  /-- `i_*` -/
  iLower : DZ ⥤ D
  /-- `i^!` -/
  iShriek : D ⥤ DZ
  /-- `j_!` -/
  jShriek : DU ⥤ D
  /-- `j^*` -/
  jStar : D ⥤ DU
  /-- `j_*` -/
  jUpper : DU ⥤ D
  [iStarCommShift : iStar.CommShift ℤ]
  [iLowerCommShift : iLower.CommShift ℤ]
  [iShriekCommShift : iShriek.CommShift ℤ]
  [jShriekCommShift : jShriek.CommShift ℤ]
  [jStarCommShift : jStar.CommShift ℤ]
  [jUpperCommShift : jUpper.CommShift ℤ]
  [iStar_exact : iStar.IsTriangulated]
  [iLower_exact : iLower.IsTriangulated]
  [iShriek_exact : iShriek.IsTriangulated]
  [jShriek_exact : jShriek.IsTriangulated]
  [jStar_exact : jStar.IsTriangulated]
  [jUpper_exact : jUpper.IsTriangulated]
  /-- `i^* ⊣ i_*` -/
  iStarAdj : iStar ⊣ iLower
  /-- `i_* ⊣ i^!` -/
  iLowerAdj : iLower ⊣ iShriek
  /-- `j_! ⊣ j^*` -/
  jShriekAdj : jShriek ⊣ jStar
  /-- `j^* ⊣ j_*` -/
  jStarAdj : jStar ⊣ jUpper
  [iLower_full : iLower.Full]
  [iLower_faithful : iLower.Faithful]
  [jShriek_full : jShriek.Full]
  [jShriek_faithful : jShriek.Faithful]
  /-- The kernel of `i^*` lies in the essential image of `j_!`. -/
  mem_essImage_of_isZero (X : D) : IsZero (iStar.obj X) → ∃ Y : DU, Nonempty (X ≅ jShriek.obj Y)
  /-- `i^* j_! = 0` on objects. -/
  isZero_iStar_jShriek (Y : DU) : IsZero (iStar.obj (jShriek.obj Y))

attribute [instance] Data.iStarCommShift Data.iLowerCommShift Data.iShriekCommShift
  Data.jShriekCommShift Data.jStarCommShift Data.jUpperCommShift Data.iStar_exact
  Data.iLower_exact Data.iShriek_exact Data.jShriek_exact Data.jStar_exact Data.jUpper_exact
  Data.iLower_full Data.iLower_faithful Data.jShriek_full Data.jShriek_faithful

namespace Data

variable (R : Data DZ D DU)

/-- Maps from the image of `j_!` to the image of `i_*` vanish. -/
lemma hom_jShriek_iLower {N : DU} {Z : DZ} (f : R.jShriek.obj N ⟶ R.iLower.obj Z) : f = 0 := by
  have h : (R.iStarAdj.homEquiv _ _).symm f = 0 := (R.isZero_iStar_jShriek N).eq_of_src _ _
  rw [← (R.iStarAdj.homEquiv _ _).apply_symm_apply f, h, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

/-- Maps from the image of `j_!` to the shifts of the image of `i_*` vanish. -/
lemma hom_jShriek_iLower_shift (N : DU) (Z : DZ) (n : ℤ)
    (f : R.jShriek.obj N ⟶ (R.iLower.obj Z)⟦n⟧) : f = 0 := by
  rw [← cancel_mono ((R.iLower.commShiftIso n).inv.app Z), zero_comp]
  exact R.hom_jShriek_iLower _

/-- `j^* i_* = 0` on objects. -/
lemma isZero_jStar_iLower (Z : DZ) : IsZero (R.jStar.obj (R.iLower.obj Z)) := by
  rw [IsZero.iff_id_eq_zero]
  have h : (R.jShriekAdj.homEquiv _ _).symm (𝟙 (R.jStar.obj (R.iLower.obj Z))) = 0 :=
    R.hom_jShriek_iLower _
  rw [← (R.jShriekAdj.homEquiv _ _).apply_symm_apply (𝟙 _), h, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

/-- `j_*` is fully faithful (adjoint triple `j_! ⊣ j^* ⊣ j_*` with `j_!` fully faithful). -/
def jUpperFullyFaithful : R.jUpper.FullyFaithful :=
  (Adjunction.Triple.mk R.jShriekAdj R.jStarAdj).fullyFaithfulEquiv
    (Functor.FullyFaithful.ofFullyFaithful R.jShriek)

instance : R.jUpper.Full := R.jUpperFullyFaithful.full

instance : R.jUpper.Faithful := R.jUpperFullyFaithful.faithful

/-- Maps from the image of `i_*` to the image of `j_*` vanish. -/
lemma hom_iLower_jUpper {Z : DZ} {M : DU} (f : R.iLower.obj Z ⟶ R.jUpper.obj M) : f = 0 := by
  have h : (R.jStarAdj.homEquiv _ _).symm f = 0 := (R.isZero_jStar_iLower Z).eq_of_src _ _
  rw [← (R.jStarAdj.homEquiv _ _).apply_symm_apply f, h, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

/-- Maps from the image of `i_*` to the shifts of the image of `j_*` vanish. -/
lemma hom_iLower_jUpper_shift (Z : DZ) (M : DU) (n : ℤ)
    (f : R.iLower.obj Z ⟶ (R.jUpper.obj M)⟦n⟧) : f = 0 := by
  rw [← cancel_mono ((R.jUpper.commShiftIso n).inv.app M), zero_comp]
  exact R.hom_iLower_jUpper _

/-- `i^! j_* = 0` on objects. -/
lemma isZero_iShriek_jUpper (M : DU) : IsZero (R.iShriek.obj (R.jUpper.obj M)) := by
  rw [IsZero.iff_id_eq_zero]
  have h : (R.iLowerAdj.homEquiv _ _).symm (𝟙 (R.iShriek.obj (R.jUpper.obj M))) = 0 :=
    R.hom_iLower_jUpper _
  rw [← (R.iLowerAdj.homEquiv _ _).apply_symm_apply (𝟙 _), h, Adjunction.homEquiv_unit,
    Functor.map_zero, comp_zero]

/-- The first gluing triangle `j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ (j_! j^* X)[1]` exists. -/
lemma exists_first (X : D) :
    ∃ δ : R.iLower.obj (R.iStar.obj X) ⟶ (R.jShriek.obj (R.jStar.obj X))⟦(1 : ℤ)⟧,
      Triangle.mk (R.jShriekAdj.counit.app X) (R.iStarAdj.unit.app X) δ ∈ distTriang D := by
  obtain ⟨K, u, w, hT⟩ := distinguished_cocone_triangle₁ (R.iStarAdj.unit.app X)
  have hK : IsZero (R.iStar.obj K) := by
    have := DCAG.isIso_leftAdjoint_map_unit_app R.iStarAdj X inferInstance
    exact Triangle.isZero₁_of_isIso₂ _ (R.iStar.map_distinguished _ hT) (by
      dsimp; infer_instance)
  obtain ⟨N, ⟨e⟩⟩ := R.mem_essImage_of_isZero K hK
  exact exists_distinguished R.jShriekAdj R.iStarAdj R.hom_jShriek_iLower_shift X K u w hT N e

/-- The natural connecting map of the first gluing triangle. -/
def firstConnecting : R.iStar ⋙ R.iLower ⟶ R.jStar ⋙ R.jShriek ⋙ shiftFunctor D (1 : ℤ) :=
  (exists_natural_connecting R.jShriekAdj R.iStarAdj R.exists_first).choose

/-- For every object `X` of `D` the first gluing triangle `j_!j^*X ⟶ X ⟶ i_*i^*X ⟶ (j_!j^*X)[1]`,
formed by the counit, the unit and the natural connecting map, is distinguished. -/
lemma first_distinguished (X : D) :
    Triangle.mk (R.jShriekAdj.counit.app X) (R.iStarAdj.unit.app X)
      (R.firstConnecting.app X) ∈ distTriang D :=
  (exists_natural_connecting R.jShriekAdj R.iStarAdj R.exists_first).choose_spec X

/-- An object killed by `j^*` is in the essential image of `i_*`: the unit `X ⟶ i_* i^* X` is an
isomorphism. -/
lemma isIso_iStarAdj_unit_of_isZero {X : D} (hX : IsZero (R.jStar.obj X)) :
    IsIso (R.iStarAdj.unit.app X) :=
  (Triangle.isZero₁_iff_isIso₂ _ (R.first_distinguished X)).1 (R.jShriek.map_isZero hX)

/-- The second gluing triangle `i_* i^! X ⟶ X ⟶ j_* j^* X ⟶ (i_* i^! X)[1]` exists. -/
lemma exists_second (X : D) :
    ∃ δ : R.jUpper.obj (R.jStar.obj X) ⟶ (R.iLower.obj (R.iShriek.obj X))⟦(1 : ℤ)⟧,
      Triangle.mk (R.iLowerAdj.counit.app X) (R.jStarAdj.unit.app X) δ ∈ distTriang D := by
  obtain ⟨K, u, w, hT⟩ := distinguished_cocone_triangle₁ (R.jStarAdj.unit.app X)
  have hK : IsZero (R.jStar.obj K) := by
    have := DCAG.isIso_leftAdjoint_map_unit_app R.jStarAdj X inferInstance
    exact Triangle.isZero₁_of_isIso₂ _ (R.jStar.map_distinguished _ hT) (by
      dsimp; infer_instance)
  have := R.isIso_iStarAdj_unit_of_isZero hK
  exact exists_distinguished R.iLowerAdj R.jStarAdj R.hom_iLower_jUpper_shift X K u w hT _
    (asIso (R.iStarAdj.unit.app K))

/-- The natural connecting map of the second gluing triangle. -/
def secondConnecting : R.jStar ⋙ R.jUpper ⟶ R.iShriek ⋙ R.iLower ⋙ shiftFunctor D (1 : ℤ) :=
  (exists_natural_connecting R.iLowerAdj R.jStarAdj R.exists_second).choose

/-- For every object `X` of `D` the second gluing triangle `i_*i^!X ⟶ X ⟶ j_*j^*X ⟶ (i_*i^!X)[1]`,
formed by the counit, the unit and the natural connecting map, is distinguished. -/
lemma second_distinguished (X : D) :
    Triangle.mk (R.iLowerAdj.counit.app X) (R.jStarAdj.unit.app X)
      (R.secondConnecting.app X) ∈ distTriang D :=
  (exists_natural_connecting R.iLowerAdj R.jStarAdj R.exists_second).choose_spec X

/-- **The recollement** of `Data`: the six functors and four adjunctions of `R`, the two gluing
triangles with natural connecting maps, the kernel condition and the three vanishing composites,
all constructed from the fields of `R`. -/
def toRecollement [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
    [CategoryTheory.IsTriangulated DU] : Recollement DZ D DU where
  iStar := R.iStar
  iLower := R.iLower
  iShriek := R.iShriek
  jShriek := R.jShriek
  jStar := R.jStar
  jUpper := R.jUpper
  iStarAdj := R.iStarAdj
  iLowerAdj := R.iLowerAdj
  jShriekAdj := R.jShriekAdj
  jStarAdj := R.jStarAdj
  kernel X := by
    constructor
    · rintro ⟨e⟩
      have := R.isIso_iStarAdj_unit_of_isZero (IsZero.of_iso (isZero_zero _) e)
      exact ⟨_, ⟨asIso (R.iStarAdj.unit.app X)⟩⟩
    · rintro ⟨Y, ⟨e⟩⟩
      exact ⟨((R.isZero_jStar_iLower Y).of_iso (R.jStar.mapIso e)).isoZero⟩
  iLowerCompJStarIso := (Functor.isZero _ fun Z ↦ R.isZero_jStar_iLower Z).isoZero
  jUpperCompIShriekIso := (Functor.isZero _ fun M ↦ R.isZero_iShriek_jUpper M).isoZero
  jShriekCompIStarIso := (Functor.isZero _ fun Y ↦ R.isZero_iStar_jShriek Y).isoZero
  firstConnecting := R.firstConnecting
  secondConnecting := R.secondConnecting
  first_distinguished := R.first_distinguished
  second_distinguished := R.second_distinguished

end Data

end Construction

end DCAG.WeakApproximability.RecollementOfAdjoints

namespace DCAG.WeakApproximability

universe u

-- overrides AxiomMath's global `ChaoticComparison.sheafOfModules_hasDerivedCategory`
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

open DCAG.AlgebraicSpace DCAG.WeakApproximability.RecollementOfAdjoints

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Restricting functors to `D_{qc,T}` -/

section Lift

variable {Y X : AlgebraicSpaces B S hS}
  {T₁ : Set (points B S hS Y.1)}
  {T₂ : Set (points B S hS X.1)}

/-- The restriction `D_{qc,T₁}(Y) ⥤ D_{qc,T₂}(X)` of a functor `F : D(𝒪_Y) ⥤ D(𝒪_X)` which sends
`D_{qc,T₁}(Y)` into `D_{qc,T₂}(X)`. -/
def liftZ (F : D B S hS Y ⥤ D B S hS X)
    (h₁ : ∀ E : DqcZ Y T₁, QcohDerived B S hS X (F.obj ((ιZ Y T₁).obj E)))
    (h₂ : ∀ E : DqcZ Y T₁, CohomologySupportedOn B S hS X.1 X.2 T₂ (F.obj ((ιZ Y T₁).obj E))) :
    DqcZ Y T₁ ⥤ DqcZ X T₂ :=
  (quasicoherentDerivedSupportedOn X T₂).lift ((QcohDerived B S hS X).lift (ιZ Y T₁ ⋙ F) h₁) h₂

section

variable (F : D B S hS Y ⥤ D B S hS X)
    (h₁ : ∀ E : DqcZ Y T₁, QcohDerived B S hS X (F.obj ((ιZ Y T₁).obj E)))
    (h₂ : ∀ E : DqcZ Y T₁, CohomologySupportedOn B S hS X.1 X.2 T₂ (F.obj ((ιZ Y T₁).obj E)))

/-- The restriction to `D_{qc,T₁}(Y)` with values in `D_qc(X)` commutes with shifts (Mathlib's
`ObjectProperty.commShiftLift`). -/
instance instCommShiftLiftQc [F.CommShift ℤ] :
    ((QcohDerived B S hS X).lift (ιZ Y T₁ ⋙ F) h₁).CommShift ℤ :=
  let G : DqcZ Y T₁ ⥤ DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2) := ιZ Y T₁ ⋙ F
  letI : G.CommShift ℤ := (inferInstance : (ιZ Y T₁ ⋙ F).CommShift ℤ)
  ObjectProperty.commShiftLift (QcohDerived B S hS X) (F := G) h₁

/-- The restriction of an exact functor to `D_{qc,T₁}(Y)` with values in `D_qc(X)` is exact
(Mathlib's `ObjectProperty.isTriangulated_lift`). -/
instance instIsTriangulatedLiftQc [F.CommShift ℤ] [F.IsTriangulated] :
    ((QcohDerived B S hS X).lift (ιZ Y T₁ ⋙ F) h₁).IsTriangulated :=
  let G : DqcZ Y T₁ ⥤ DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2) := ιZ Y T₁ ⋙ F
  letI : G.CommShift ℤ := (inferInstance : (ιZ Y T₁ ⋙ F).CommShift ℤ)
  haveI : G.IsTriangulated := (inferInstance : (ιZ Y T₁ ⋙ F).IsTriangulated)
  ObjectProperty.isTriangulated_lift (QcohDerived B S hS X) (F := G) h₁

/-- The restriction commutes with shifts (Mathlib's `ObjectProperty.commShiftLift`, twice). -/
instance instCommShiftLiftZ [hF : F.CommShift ℤ] : (liftZ F h₁ h₂).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

/-- The restriction of an exact functor is exact (Mathlib's `ObjectProperty.isTriangulated_lift`,
twice). -/
instance instIsTriangulatedLiftZ [hF : F.CommShift ℤ] [hF' : F.IsTriangulated] :
    (liftZ F h₁ h₂).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

end

/-- On objects, the restriction followed by the inclusion is `F`. -/
theorem ιZ_obj_liftZ_obj (F : D B S hS Y ⥤ D B S hS X)
    (h₁ : ∀ E : DqcZ Y T₁, QcohDerived B S hS X (F.obj ((ιZ Y T₁).obj E)))
    (h₂ : ∀ E : DqcZ Y T₁, CohomologySupportedOn B S hS X.1 X.2 T₂ (F.obj ((ιZ Y T₁).obj E)))
    (E : DqcZ Y T₁) : (ιZ X T₂).obj ((liftZ F h₁ h₂).obj E) = F.obj ((ιZ Y T₁).obj E) :=
  rfl

/-- The restriction followed by the inclusion is `F` on `D_{qc,T₁}(Y)`. -/
def liftZCompιZ (F : D B S hS Y ⥤ D B S hS X)
    (h₁ : ∀ E : DqcZ Y T₁, QcohDerived B S hS X (F.obj ((ιZ Y T₁).obj E)))
    (h₂ : ∀ E : DqcZ Y T₁, CohomologySupportedOn B S hS X.1 X.2 T₂ (F.obj ((ιZ Y T₁).obj E))) :
    liftZ F h₁ h₂ ⋙ ιZ X T₂ ≅ ιZ Y T₁ ⋙ F :=
  Iso.refl _

/-- The components of `liftZCompιZ` are identities. -/
theorem liftZCompιZ_hom_app (F : D B S hS Y ⥤ D B S hS X)
    (h₁ : ∀ E : DqcZ Y T₁, QcohDerived B S hS X (F.obj ((ιZ Y T₁).obj E)))
    (h₂ : ∀ E : DqcZ Y T₁, CohomologySupportedOn B S hS X.1 X.2 T₂ (F.obj ((ιZ Y T₁).obj E)))
    (E : DqcZ Y T₁) : (liftZCompιZ F h₁ h₂).hom.app E = 𝟙 (F.obj ((ιZ Y T₁).obj E)) :=
  rfl

/-- The components of the inverse of `liftZCompιZ` are identities. -/
theorem liftZCompιZ_inv_app (F : D B S hS Y ⥤ D B S hS X)
    (h₁ : ∀ E : DqcZ Y T₁, QcohDerived B S hS X (F.obj ((ιZ Y T₁).obj E)))
    (h₂ : ∀ E : DqcZ Y T₁, CohomologySupportedOn B S hS X.1 X.2 T₂ (F.obj ((ιZ Y T₁).obj E)))
    (E : DqcZ Y T₁) : (liftZCompιZ F h₁ h₂).inv.app E = 𝟙 (F.obj ((ιZ Y T₁).obj E)) :=
  rfl

end Lift

/-! ### The six functors of the open–closed recollement -/

section Instances

variable {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)

/-- `Lj^*` commutes with shifts (AxiomMath's instance, in the spelling `D(𝒪) = DerivedCategory
(Modules …)` of `D_{qc,T}`). -/
instance instCommShiftPull : (pull j : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2) ⥤
    DerivedCategory (Space.Modules.{u, u} B S hS U.1 U.2)).CommShift ℤ :=
  instCommShiftSmallEtaleDerivedModulePullback B S hS j

/-- `Lj^*` is exact (AxiomMath's instance). -/
instance instIsTriangulatedPull : (pull j : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2) ⥤
    DerivedCategory (Space.Modules.{u, u} B S hS U.1 U.2)).IsTriangulated :=
  isTriangulated_smallEtaleDerivedModulePullback B S hS j

end Instances

section Functors

variable {U X : AlgebraicSpaces B S hS}
  (j : U ⟶ X) (W : Set (points B S hS X.1))

/-- `Rf_*` sends objects supported on `|f|⁻¹ W` to objects supported on `W`, for `W` closed
(Stacks 0AFJ; GL26 Lemma A.3, `lem:support_for_pushforward`, for the support). -/
theorem cohomologySupportedOn_push {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hW : IsClosed W)
    {E : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2)}
    (hE : CohomologySupportedOn B S hS Y.1 Y.2 (pointsMap B S hS Y.1 f.hom ⁻¹' W) E) :
    CohomologySupportedOn B S hS X.1 X.2 W ((push f).obj E) := by
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have h := (AlgebraicGeometry.Space.derivedCategoryB_supportedModules_derivedPushforward B S hS) f
    W hW
    (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f))
    ((DCAG.DerivedFunctor.homotopyMap (modulePushforward B S hS f)).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) E hE
  exact (AlgebraicGeometry.Space.isClosedUnderIsomorphisms_cohomologySupportedOn X _).of_iso
    ((smallEtaleDerivedModulePushforwardIso B S hS f).app E).symm h

/-- `Rj_*` sends `D_{qc,|j|⁻¹ W}(U)` into `D_qc(X)` (Stacks 08FA (1)). -/
theorem qcohDerived_push_ιZ_obj (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom) (E : DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) :
    QcohDerived B S hS X ((push j).obj ((ιZ U _).obj E)) :=
  AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS j hjqc hjqs _
    E.obj.property

/-- `Rj_*` sends `D_{qc,|j|⁻¹ W}(U)` to complexes with cohomology supported on `W`
(`cohomologySupportedOn_push`). -/
theorem cohomologySupportedOn_push_ιZ_obj (hW : IsClosed W)
    (E : DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) :
    CohomologySupportedOn B S hS X.1 X.2 W ((push j).obj ((ιZ U _).obj E)) :=
  cohomologySupportedOn_push W j hW E.property

/-- `Lj^*` sends `D_{qc,W}(X)` into `D_qc(U)` (Stacks 08F4). -/
theorem qcohDerived_pull_ιZ_obj (E : DqcZ X W) :
    QcohDerived B S hS U ((pull j).obj ((ιZ X W).obj E)) :=
  AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS j E.obj.obj
    E.obj.property

/-- `Lj^*` sends `D_{qc,W}(X)` to complexes with cohomology supported on `|j|⁻¹ W`
(Stacks 08GF). -/
theorem cohomologySupportedOn_pull_ιZ_obj (E : DqcZ X W) :
    CohomologySupportedOn B S hS U.1 U.2 (pointsMap B S hS U.1 j.hom ⁻¹' W)
      ((pull j).obj ((ιZ X W).obj E)) :=
  AlgebraicGeometry.Space.cohomologySupportedOn_smallEtaleDerivedModulePullback j E.obj.obj
    E.property

/-- `Rj_* : D_{qc,|j|⁻¹ W}(U) ⥤ D_{qc,W}(X)` for `j` quasi-compact and quasi-separated and `W`
closed (Stacks 08FA (1), 0AFJ). -/
def pushZ (hjqc : IsQuasiCompact B S hS j.hom) (hjqs : IsQuasiSeparated B S hS j.hom)
    (hW : IsClosed W) :
    DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W) ⥤ DqcZ X W :=
  liftZ (push j) (qcohDerived_push_ιZ_obj j W hjqc hjqs) (cohomologySupportedOn_push_ιZ_obj j W hW)

/-- `Lj^* : D_{qc,W}(X) ⥤ D_{qc,|j|⁻¹ W}(U)` (Stacks 08F4 and 08GF; GL26 Lemma A.2,
`lem:support_for_pullback`). -/
def pullZ : DqcZ X W ⥤ DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W) :=
  liftZ (pull j) (qcohDerived_pull_ιZ_obj j W) (cohomologySupportedOn_pull_ιZ_obj j W)

/-- `Lj^*` with supports is `Lj^*` restricted by `liftZ`. -/
theorem pullZ_eq : pullZ j W =
    liftZ (pull j) (qcohDerived_pull_ιZ_obj j W) (cohomologySupportedOn_pull_ιZ_obj j W) :=
  rfl

/-- The object of `D(𝒪_U)` underlying `Lj^*E` is `Lj^*E`. -/
@[simp]
theorem ιZ_obj_pullZ_obj (E : DqcZ X W) :
    (ιZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)).obj ((pullZ j W).obj E) =
      (pull j).obj ((ιZ X W).obj E) :=
  rfl

instance instCommShiftPushZ (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom) (hW : IsClosed W) :
    (pushZ j W hjqc hjqs hW).CommShift ℤ :=
  instCommShiftLiftZ (push j) _ _ (hF := instCommShiftPush j)

instance instIsTriangulatedPushZ (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom) (hW : IsClosed W) :
    (pushZ j W hjqc hjqs hW).IsTriangulated :=
  instIsTriangulatedLiftZ (push j) _ _ (hF := instCommShiftPush j) (hF' := instIsTriangulatedPush j)

instance instCommShiftPullZ : (pullZ j W).CommShift ℤ :=
  instCommShiftLiftZ (pull j) _ _ (hF := instCommShiftPull j)

instance instIsTriangulatedPullZ : (pullZ j W).IsTriangulated :=
  instIsTriangulatedLiftZ (pull j) _ _ (hF := instCommShiftPull j) (hF' := instIsTriangulatedPull j)

/-- `Lj^* ⊣ Rj_*` restricted to `D_{qc,W}(X)` and `D_{qc,|j|⁻¹ W}(U)`. -/
def pullPushZAdj (hjqc : IsQuasiCompact B S hS j.hom) (hjqs : IsQuasiSeparated B S hS j.hom)
    (hW : IsClosed W) :
    pullZ j W ⊣ pushZ j W hjqc hjqs hW :=
  (pullPushAdj j).restrictFullyFaithful (fullyFaithfulιZ X W) (fullyFaithfulιZ U _)
    (liftZCompιZ _ _ _).symm (liftZCompιZ _ _ _).symm

/-- The inclusion `D_{qc,W ∩ T}(X) ⥤ D_{qc,W}(X)`. -/
def inclZ (T : Set (points B S hS X.1)) : DqcZ X (W ∩ T) ⥤ DqcZ X W :=
  (quasicoherentDerivedSupportedOn X W).lift (quasicoherentDerivedSupportedOn X (W ∩ T)).ι
    (fun E i ↦ (E.property i).trans Set.inter_subset_left)

/-- The inclusion commutes with shifts. -/
instance instCommShiftInclZ (T : Set (points B S hS X.1)) : (inclZ W T).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

/-- The inclusion is exact. -/
instance instIsTriangulatedInclZ (T : Set (points B S hS X.1)) : (inclZ W T).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- The inclusion followed by the inclusion into `D_qc(X)` is the inclusion. -/
def inclZCompι (T : Set (points B S hS X.1)) :
    inclZ W T ⋙ (quasicoherentDerivedSupportedOn X W).ι ≅
      (quasicoherentDerivedSupportedOn X (W ∩ T)).ι :=
  Iso.refl _

/-- The inclusion `D_{qc,W ∩ T}(X) ⥤ D_{qc,W}(X)` is fully faithful. -/
def inclZFullyFaithful (T : Set (points B S hS X.1)) : (inclZ W T).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := (quasicoherentDerivedSupportedOn X W).ι)
    ((quasicoherentDerivedSupportedOn X (W ∩ T)).fullyFaithfulι.ofIso (inclZCompι W T).symm)

end Functors

/-! ### Exactness, full faithfulness, vanishing -/

section Properties

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable {U X : AlgebraicSpaces B S hS}

/-- An open immersion is a monomorphism of algebraic spaces. -/
theorem mono_of_isOpenImmersion (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) : Mono j :=
  have : Mono j.hom := mono_of_presheaf_isOpenImmersion hj
  Functor.mono_of_mono_map (ObjectProperty.ι _) this

/-- **`Rj_*` is fully faithful on `D(𝒪_U)`** for an open immersion `j`: the counit of
`(-)|_U ⊣ Rj_*` is invertible
(`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`, base change along `U
×_X U = U`). -/
def pushFullyFaithful (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) : (push j).FullyFaithful :=
  have := mono_of_isOpenImmersion j hj
  have := (AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono B S hS) j
    (isEtale_of_isOpenImmersion B S hS hj)
  (etaleDerivedModuleAdjunction B S hS j (isEtale_of_isOpenImmersion B S hS hj)
    ).fullyFaithfulROfIsIsoCounit

variable (j : U ⟶ X) (W : Set (points B S hS X.1))

/-- **`Rj_* : D_{qc,|j|⁻¹ W}(U) ⥤ D_{qc,W}(X)` is fully faithful.** -/
def pushZFullyFaithful
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom) (hW : IsClosed W) :
    (pushZ j W hjqc (isQuasiSeparated_of_isOpenImmersion j hj) hW).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := ιZ X W)
    (((fullyFaithfulιZ U _).comp (pushFullyFaithful j hj)).ofIso (liftZCompιZ _ _ _).symm)

/-- `Lj^*` kills the objects of `D_{qc,W}(X)` supported on `W ∖ |U|`. -/
theorem isZero_pullZ_inclZ
    (E : DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)) :
    IsZero ((pullZ j W).obj ((inclZ W _).obj E)) := by
  refine IsZero.of_full_of_faithful_of_isZero (ιZ U _) _ ?_
  exact AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint j _ E.obj.obj
    E.property
    (Set.disjoint_left.2 fun x hx hx' ↦ hx'.2 hx)

/-- **The kernel of `Lj^*` on `D_{qc,W}(X)` is `D_{qc,W ∖ |U|}(X)`**: an object of `D_{qc,W}(X)`
whose restriction to `U` vanishes is supported on `W ∖ |U|` (Stacks 08GF, 04K5, through the
identification of `Lj^*` with étale restriction). -/
theorem exists_inclZ_of_isZero_pullZ
    (hj : IsOpenImmersion B S hS j.hom) (E : DqcZ X W)
    (hE : IsZero ((pullZ j W).obj E)) :
    ∃ Y : DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ),
      Nonempty (E ≅ (inclZ W _).obj Y) := by
  have h := cohomologySupportedOn_compl_range_of_isZero_pull j
    (isEtale_of_isOpenImmersion B S hS hj) E.obj.obj ((ιZ U _).map_isZero hE)
  exact ⟨⟨E.obj, fun i ↦ Set.subset_inter (E.property i) (h i)⟩, ⟨Iso.refl _⟩⟩

end Properties

/-! ### Right adjoints by Brown representability -/

section Brown

variable {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
  [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Brown representability (Stacks 0A8G).**  An exact functor preserving `Type u`-indexed
coproducts out of a locally `u`-small triangulated category with `Type u`-indexed coproducts and a
compact generator, into a locally `u`-small pretriangulated category, is a left adjoint. -/
theorem isLeftAdjoint_of_brown [IsTriangulated C]
    [LocallySmall.{u} C] [LocallySmall.{u} D] [HasCoproducts.{u} C]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) F) (P : C)
    (hPc : IsCompactObject.{u} P) (hPg : IsZeroDetecting P) : F.IsLeftAdjoint :=
  CategoryTheory.Pretriangulated.isLeftAdjoint_of_compact_generator F inferInstance inferInstance P
    ((CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff P).2 hPg)

/-- The right adjoint of a left adjoint exact functor, with the shift of
`Adjunction.rightAdjointCommShift`, is exact. -/
theorem isTriangulated_rightAdjoint_of_isLeftAdjoint (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.IsLeftAdjoint] :
    let := (Adjunction.ofIsLeftAdjoint F).rightAdjointCommShift ℤ
    F.rightAdjoint.IsTriangulated :=
  let := (Adjunction.ofIsLeftAdjoint F).rightAdjointCommShift ℤ
  have := (Adjunction.ofIsLeftAdjoint F).commShift_of_leftAdjoint ℤ
  (Adjunction.ofIsLeftAdjoint F).isTriangulated_rightAdjoint

/-- **A recollement from a Bousfield localization** (Krause, *Localization theory for triangulated
categories*, §4; Gao–Psaroudakis, Lemma 2.2; GL26, proof of Lemma A.4).  Let `i^* ⊣ i_*` be exact
functors with `i_*` fully faithful and a left adjoint, and `j_!` an exact fully faithful functor
whose essential image is the kernel of `i^*`.  Then `i^*`, `i_*` and `j_!` are the functors of
these names in a recollement. -/
theorem exists_recollement_of_essImage_eq_kernel {K : Type (u + 1)} [Category.{u + 1} K]
    [HasZeroObject K] [Preadditive K] [HasShift K ℤ] [∀ n : ℤ, (shiftFunctor K n).Additive]
    [Pretriangulated K] [IsTriangulated C] [IsTriangulated D] [IsTriangulated K]
    {iS : C ⥤ D} {iL : D ⥤ C} {jSh : K ⥤ C} [iS.CommShift ℤ] [iL.CommShift ℤ]
    [jSh.CommShift ℤ] [iS.IsTriangulated] [iL.IsTriangulated] [jSh.IsTriangulated]
    [iL.Full] [iL.Faithful] [jSh.Full] [jSh.Faithful] [iL.IsLeftAdjoint]
    (a : iS ⊣ iL) (hker : jSh.essImage = iS.kernel) :
    ∃ R : Recollement D C K, R.iStar = iS ∧ R.iLower = iL ∧ R.jShriek = jSh := by
  let := (Adjunction.ofIsLeftAdjoint iL).rightAdjointCommShift ℤ
  have := isTriangulated_rightAdjoint_of_isLeftAdjoint iL
  have : jSh.IsLeftAdjoint := a.isLeftAdjoint_of_essImage_eq_kernel hker
  let := (Adjunction.ofIsLeftAdjoint jSh).rightAdjointCommShift ℤ
  have := isTriangulated_rightAdjoint_of_isLeftAdjoint jSh
  have : jSh.rightAdjoint.IsLeftAdjoint :=
    a.isLeftAdjoint_of_essImage_eq_kernel_of_adjunction hker (Adjunction.ofIsLeftAdjoint jSh)
  let := (Adjunction.ofIsLeftAdjoint jSh.rightAdjoint).rightAdjointCommShift ℤ
  have := isTriangulated_rightAdjoint_of_isLeftAdjoint jSh.rightAdjoint
  let R : Data D C K :=
    { iStar := iS
      iLower := iL
      iShriek := iL.rightAdjoint
      jShriek := jSh
      jStar := jSh.rightAdjoint
      jUpper := jSh.rightAdjoint.rightAdjoint
      iStarAdj := a
      iLowerAdj := Adjunction.ofIsLeftAdjoint iL
      jShriekAdj := Adjunction.ofIsLeftAdjoint jSh
      jStarAdj := Adjunction.ofIsLeftAdjoint jSh.rightAdjoint
      mem_essImage_of_isZero := fun X hX ↦ by
        obtain ⟨Y, ⟨e⟩⟩ : jSh.essImage X := hker ▸ hX
        exact ⟨Y, ⟨e.symm⟩⟩
      isZero_iStar_jShriek := fun Y ↦ by
        have h : iS.kernel (jSh.obj Y) := hker ▸ jSh.obj_mem_essImage Y
        exact h }
  exact ⟨R.toRecollement, rfl, rfl, rfl⟩

end Brown

/-! ### Local smallness -/

/-- **`D_{qc,T}(X)` is locally `u`-small** (Stacks 079Q for `D(𝒪_X)`, then full subcategories). -/
theorem locallySmall_dqcZ (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) : LocallySmall.{u} (DqcZ X T) :=
  have := isGrothendieckAbelian_modules B S hS X.1 X.2
  have : LocallySmall.{u} (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) :=
    DerivedCategory.locallySmall_of_isGrothendieckAbelian _
  inferInstance

/-! ### The recollement with supports -/

section LemmaA4

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- **`Rj_* : D_{qc,|j|⁻¹ W}(U) ⥤ D_{qc,W}(X)` has a right adjoint**, for a quasi-compact and
quasi-separated morphism `j` into a quasi-compact quasi-separated `X` and `W` closed with
quasi-compact complement, by Brown representability (Stacks 0A8G): `D_{qc,|j|⁻¹ W}(U)` is
compactly generated by a perfect object (Stacks 0AEC, 0AED), and `Rj_*` preserves coproducts because
`Lj^*` preserves the compactness of a generator (Stacks 08H6, 0AED). -/
theorem isLeftAdjoint_pushZ {U X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (j : U ⟶ X) (hjqc : IsQuasiCompact B S hS j.hom) (hjqs : IsQuasiSeparated B S hS j.hom)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ) :
    (pushZ j W hjqc hjqs hW).IsLeftAdjoint := by
  have hUqc : IsQuasiCompactSpace B S hS U.1 :=
    (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS) X.2 hXqc j.hom hjqc
  have hUqs : IsQuasiSeparatedSpace U :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS U.2 hXqs hjqs
  let WU := pointsMap B S hS U.1 j.hom ⁻¹' W
  have hWU : IsClosed WU := hW.preimage (continuous_pointsMap B S hS j.hom)
  have hWUc : _root_.IsCompact WUᶜ :=
    AlgebraicGeometry.Space.isCompact_compl_preimage_of_isQuasiCompact j hUqc hXqs W hW hWc
  obtain ⟨PU, -, hPUc, hPUg⟩ := exists_perfect_compact_generator U hUqc hUqs WU hWU hWUc
  obtain ⟨PX, hPXp, hPXc, hPXg⟩ := exists_perfect_compact_generator X hXqc hXqs W hW hWc
  have : LocallySmall.{u} (DqcZ U WU) := locallySmall_dqcZ U WU
  have : LocallySmall.{u} (DqcZ X W) := locallySmall_dqcZ X W
  have : HasCoproducts.{u} (DqcZ U WU) := hasCoproducts U WU hWU
  have : HasCoproducts.{u} (DqcZ X W) := hasCoproducts X W hW
  have : (pullZ j W).Additive := Functor.IsTriangulated.instAdditive _
  have : (pushZ j W hjqc hjqs hW).Additive := Functor.IsTriangulated.instAdditive _
  exact isLeftAdjoint_of_brown _
    (CategoryTheory.Pretriangulated.preservesCoproducts_of_isCompactObject_map
      (pullPushZAdj j W hjqc hjqs hW) PX
      ((CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff PX).2 hPXg) hPXc
      ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported U hUqc hUqs WU hWU hWUc
        _).2 (AlgebraicGeometry.Space.isPerfect_smallEtaleDerivedModulePullback j _ hPXp)))
    PU hPUc hPUg

/-- **Lemma A.4** (`lem:spacey_recollement`), the recollement with supports, over algebraic spaces.
Let `X` be a quasi-compact quasi-separated algebraic space, `j : U ⟶ X` a quasi-compact open
immersion, `Z = |X| ∖ |U|` and `W ⊆ |X|` closed with quasi-compact complement.  There is a
recollement
`D_{qc,|U| ∩ W}(U) → D_{qc,W}(X) → D_{qc,W ∩ Z}(X)`
whose middle functors are `Rj_*` and the natural inclusion `i_*`, and in which `Lj^*` is the left
adjoint of `Rj_*` (and `j^!_W`, `i^!`, `i^*` are the remaining adjoints).

The recollement is a `DCAG.WeakApproximability.Recollement`, two adjoint triples
`i^* ⊣ i_* ⊣ i^!` and `j_! ⊣ j^* ⊣ j_*` with two gluing triangles.  Its outer terms are
`D_Z := D_{qc,|j|⁻¹ W}(U)` with `i^* = Lj^*`, `i_* = Rj_*`, `i^! = j^!_W`;
`D_U := D_{qc,W ∖ |U|}(X)` with `j_! = ` the inclusion, `j^* = i^!`, `j_* = i^*` of GL26's
diagram.  The statement records that `R.iLower` restricts `Rj_*`, `R.iStar` restricts `Lj^*` and
`R.jShriek` is the inclusion, as isomorphisms after the inclusions into `D(𝒪)`.  The first claim
of GL26's lemma (no support, `D_qc(U) → D_qc(X) → D_{qc,Z}(X)`) is the case `W = |X|`
(`D_{qc,|X|}(X) = D_qc(X)` and `|j|⁻¹ |X| = |U|`).

The right adjoints exist by Brown representability ([Stacks, Tag 0A8G]), because the categories have
a compact generator ([Stacks, Tags 0AEC, 0AED]) and `Rj_*` and the inclusion preserve direct sums.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. Let $j\colon U\to X$
be a quasi-compact open immersion. Let $Z:=|X|\setminus |U|$. There exists a recollement
\begin{displaymath} \begin{tikzcd} {D_{\operatorname{qc}}(U)} && {D_{\operatorname{qc}}(X)} &&
{D_{\operatorname{qc},Z}(X)} \arrow["{\mathbf{R}j_\ast}"{description}, from=1-1, to=1-3]
\arrow["{\mathbf{L}j^\ast}"', shift right=3, bend right=30, from=1-3, to=1-1] \arrow["{j^\times}",
shift left=3, bend left=30, from=1-3, to=1-1] \arrow["{i^!}"{description}, from=1-3, to=1-5]
\arrow["{i_\ast}"', shift right=3, bend right=30, from=1-5, to=1-3] \arrow["{i^\ast}", shift left=3,
bend left=30, from=1-5, to=1-3] \end{tikzcd} \end{displaymath} where $i_\ast$ is the natural
inclusion and $j^\times$ the right adjoint of $\mathbf{R}j_\ast$. Additionally, given a closed
$W\subseteq |X|$ subset with quasi-compact complement, there exists a recollement
\begin{displaymath} \begin{tikzcd} {D_{\operatorname{qc},|U|\cap W}(U)} &&
{D_{\operatorname{qc},W}(X)} && {D_{\operatorname{qc},W\cap Z}(X)}
\arrow["{\mathbf{R}j_\ast}"{description}, from=1-1, to=1-3] \arrow["{\mathbf{L}j^\ast}"', shift
right=3, bend right=30, from=1-3, to=1-1] \arrow["{j^!_W}", shift left=3, bend left=30, from=1-3,
to=1-1] \arrow["{i^!}"{description}, from=1-3, to=1-5] \arrow["{i_\ast}"', shift right=3, bend
right=30, from=1-5, to=1-3] \arrow["{i^\ast}", shift left=3, bend left=30, from=1-5, to=1-3]
\end{tikzcd} \end{displaymath} where $i_\ast$ is the natural inclusion. -/
@[paper GL26 "lem:spacey_recollement"]
theorem exists_recollement_dqcZ_of_isOpenImmersion
    {U X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (W : Set (points B S hS X.1)) (hW : IsClosed W) (hWc : _root_.IsCompact Wᶜ) :
    ∃ R : Recollement (DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) (DqcZ X W)
        (DqcZ X (W ∩ (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)),
      Nonempty (R.iLower ⋙ ιZ X W ≅ ιZ U _ ⋙ push j) ∧
      Nonempty (R.iStar ⋙ ιZ U _ ≅ ιZ X W ⋙ pull j) ∧
      Nonempty (R.jShriek ⋙ ιZ X W ≅ ιZ X _) := by
  have hjqs := isQuasiSeparated_of_isOpenImmersion j hj
  let T := (Set.range (pointsMap B S hS U.1 j.hom))ᶜ
  -- `i^* ⊣ i_*` is `Lj^* ⊣ Rj_*`, and `i^! = j^!_W` exists by Brown representability
  have := (pushZFullyFaithful j W hj hjqc hW).full
  have := (pushZFullyFaithful j W hj hjqc hW).faithful
  have := isLeftAdjoint_pushZ hXqc hXqs j hjqc hjqs W hW hWc
  -- `j_!` is the inclusion of the kernel of `Lj^*`; `j^* = i^!` and `j_* = i^*` are its adjoints
  have := (inclZFullyFaithful W T).full
  have := (inclZFullyFaithful W T).faithful
  have hker : (inclZ W T).essImage = (pullZ j W).kernel := le_antisymm
    (fun E ⟨N, ⟨e⟩⟩ ↦ (isZero_pullZ_inclZ j W N).of_iso ((pullZ j W).mapIso e.symm))
    fun E hE ↦ let ⟨N, ⟨e⟩⟩ := exists_inclZ_of_isZero_pullZ j W hj E hE
      ⟨N, ⟨e.symm⟩⟩
  obtain ⟨R, h₁, h₂, h₃⟩ :=
    exists_recollement_of_essImage_eq_kernel (pullPushZAdj j W hjqc hjqs hW) hker
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [h₂]
    exact ⟨liftZCompιZ _ _ _⟩
  · rw [h₁]
    exact ⟨liftZCompιZ _ _ _⟩
  · rw [h₃]
    exact ⟨Iso.refl _⟩

end LemmaA4

/-! ### The equivalence with supports along an elementary distinguished square -/

section TExact

open CategoryTheory.Triangulated

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (t₁ : TStructure C) (t₂ : TStructure D)

/-- **The inverse of a `t`-exact equivalence is `t`-exact.**  Let `F ⊣ G` be an adjoint
equivalence (unit and counit invertible) of pretriangulated categories with `t`-structures, and
let `F` preserve `D^{≤ n}` and `D^{≥ n}`.  Then so does `G` (orthogonality,
`TStructure.isLE_iff_orthogonal`, `TStructure.isGE_iff_orthogonal`). -/
theorem isLE_isGE_rightAdjoint_of_equivalence {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [IsIso adj.unit] [IsIso adj.counit] [G.Additive]
    (hle : ∀ (X : C) (n : ℤ), t₁.IsLE X n → t₂.IsLE (F.obj X) n)
    (hge : ∀ (X : C) (n : ℤ), t₁.IsGE X n → t₂.IsGE (F.obj X) n) (Y : D) (n : ℤ) :
    (t₂.IsLE Y n → t₁.IsLE (G.obj Y) n) ∧ (t₂.IsGE Y n → t₁.IsGE (G.obj Y) n) := by
  have hGff : G.FullyFaithful := adj.fullyFaithfulROfIsIsoCounit
  refine ⟨fun hY ↦ ?_, fun hY ↦ ?_⟩
  · rw [t₁.isLE_iff_orthogonal n (n + 1) rfl]
    intro Z f hZ
    have hFZ := hge Z (n + 1) hZ
    obtain ⟨h, hh⟩ : ∃ h : Y ⟶ F.obj Z, G.map h = f ≫ adj.unit.app Z :=
      ⟨hGff.preimage _, hGff.map_preimage _⟩
    have h0 : h = 0 := t₂.zero h n (n + 1) (by lia)
    rw [h0, G.map_zero] at hh
    rw [← cancel_mono (adj.unit.app Z), ← hh, zero_comp]
  · rw [t₁.isGE_iff_orthogonal (n - 1) n (by lia)]
    intro Z f hZ
    have hFZ := hle Z (n - 1) hZ
    have h0 : (adj.homEquiv _ _).symm f = 0 := t₂.zero _ (n - 1) n (by lia)
    rw [← (adj.homEquiv _ _).apply_symm_apply f, h0, Adjunction.homEquiv_unit, G.map_zero,
      comp_zero]

end TExact

section LemmaA6

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

/-- The unit of `Lf^* ⊣ Rf_*` is the unit of `(f^*)_D ⊣ Rf_*` followed by an isomorphism. -/
theorem isIso_pullPushAdj_unit_app {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
    (h : IsIso ((etaleDerivedModuleAdjunction B S hS f hf).unit.app E)) :
    IsIso ((pullPushAdj f).unit.app E) := by
  have e : (etaleDerivedModuleAdjunction B S hS f hf).unit.app E =
      (pullPushAdj f).unit.app E ≫
        (push f).map ((smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).hom.app E) :=
    rfl
  rw [e] at h
  have : IsIso ((push f).map ((smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).hom.app E)) :=
    ((push f).mapIso ((smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).app E)).isIso_hom
  exact (isIso_comp_right_iff _ _).1 h

/-- The counit of `Lf^* ⊣ Rf_*` is an isomorphism followed by the counit of `(f^*)_D ⊣ Rf_*`. -/
theorem isIso_pullPushAdj_counit_app {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (F : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
    (h : IsIso ((etaleDerivedModuleAdjunction B S hS f hf).counit.app F)) :
    IsIso ((pullPushAdj f).counit.app F) := by
  have e : (etaleDerivedModuleAdjunction B S hS f hf).counit.app F =
      (smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).inv.app ((push f).obj F) ≫
        (pullPushAdj f).counit.app F :=
    rfl
  rw [e] at h
  have : IsIso ((smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).inv.app ((push f).obj F)) :=
    ((smallEtaleDerivedModulePullbackIsoEtale B S hS f hf).app ((push f).obj F)).isIso_inv
  exact (isIso_comp_left_iff _ _).1 h

end LemmaA6

section LemmaA6Main

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

open CategoryTheory.Triangulated

/-- The unit of the restricted adjunction `Lj^* ⊣ Rj_*` is the unit of `Lj^* ⊣ Rj_*`. -/
theorem pullPushZAdj_unit_app {U X : AlgebraicSpaces B S hS}
    (j : U ⟶ X) (W : Set (points B S hS X.1)) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom) (hW : IsClosed W) (E : DqcZ X W) :
    (ιZ X W).map ((pullPushZAdj j W hjqc hjqs hW).unit.app E) =
      (pullPushAdj j).unit.app ((ιZ X W).obj E) := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app (pullPushAdj j) (fullyFaithfulιZ X W)
    (fullyFaithfulιZ U _)
    (liftZCompιZ (pull j) (qcohDerived_pull_ιZ_obj j W)
      (cohomologySupportedOn_pull_ιZ_obj j W)).symm
    (liftZCompιZ (push j) (qcohDerived_push_ιZ_obj j W hjqc hjqs)
      (cohomologySupportedOn_push_ιZ_obj j W hW)).symm E
  refine h.trans ?_
  dsimp only [Iso.symm_hom, liftZCompιZ_inv_app, Functor.comp_obj, ιZ_obj_liftZ_obj]
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The counit of the restricted adjunction `Lj^* ⊣ Rj_*` is the counit of `Lj^* ⊣ Rj_*`. -/
theorem pullPushZAdj_counit_app {U X : AlgebraicSpaces B S hS}
    (j : U ⟶ X) (W : Set (points B S hS X.1)) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom) (hW : IsClosed W)
    (F : DqcZ U (pointsMap B S hS U.1 j.hom ⁻¹' W)) :
    (ιZ U _).map ((pullPushZAdj j W hjqc hjqs hW).counit.app F) =
      (pullPushAdj j).counit.app ((ιZ U _).obj F) := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (pullPushAdj j) (fullyFaithfulιZ X W)
    (fullyFaithfulιZ U _)
    (liftZCompιZ (pull j) (qcohDerived_pull_ιZ_obj j W)
      (cohomologySupportedOn_pull_ιZ_obj j W)).symm
    (liftZCompιZ (push j) (qcohDerived_push_ιZ_obj j W hjqc hjqs)
      (cohomologySupportedOn_push_ιZ_obj j W hW)).symm F
  refine h.trans ?_
  dsimp only [Iso.symm_inv, liftZCompιZ_hom_app, Functor.comp_obj, ιZ_obj_liftZ_obj]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

end LemmaA6Main

section LemmaA6Statement

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

open CategoryTheory.Triangulated

variable {X : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor X.1} {fV : V ⟶ X.1}

/-- The étale morphism of an elementary distinguished square of quasi-compact quasi-separated
spaces is quasi-compact (Stacks 073B (1)). -/
theorem isQuasiCompact_edsEtaleMap
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    (hXqs : IsQuasiSeparatedSpace X) (hVqc : IsQuasiCompactSpace B S hS V) :
    IsQuasiCompact B S hS (edsEtaleHom B S hS hsq).hom :=
  (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) X.2
    hXqs hVqc
    (edsEtaleHom B S hS hsq).hom

/-- The étale morphism of an elementary distinguished square with quasi-separated source is
quasi-separated (Stacks 073B (2)). -/
theorem isQuasiSeparated_edsEtaleMap
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    (hVqs : IsAbsolutelyQuasiSeparated B S hS V) :
    IsQuasiSeparated B S hS (edsEtaleHom B S hS hsq).hom :=
  (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
    hsq.isAlgebraicSpace hVqs (edsEtaleHom B S hS hsq).hom

variable (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
  (hXqs : IsQuasiSeparatedSpace X)
  (hVqc : IsQuasiCompactSpace B S hS V) (hVqs : IsAbsolutelyQuasiSeparated B S hS V)
  (W : Set (points B S hS X.1)) (hW : IsClosed W)

/-- The preimage `|f|⁻¹ W ⊆ |V|` of `W ⊆ |X|` under the étale morphism of the square. -/
abbrev edsW (W : Set (points B S hS X.1)) : Set (points B S hS (edsEtale B S hS hsq).1) :=
  pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹' W

/-- The restricted adjunction `Lf^* ⊣ Rf_*` between `D_{qc,W}(X)` and `D_{qc,|f|⁻¹ W}(V)`, for the
étale morphism `f : V ⟶ X` of an elementary distinguished square. -/
abbrev edsAdj :=
  pullPushZAdj (edsEtaleHom B S hS hsq) W
    (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
    (isQuasiSeparated_edsEtaleMap hsq hVqs) hW

/-- The unit of the restricted adjunction `Lf^* ⊣ Rf_*` of an elementary distinguished square is
invertible for `W ⊆ |X| ∖ |U|` (Stacks 08GG (1)(a)). -/
theorem isIso_edsAdj_unit_app
    (hWZ : W ⊆ (Set.range (pointsMap B S hS Uo.toFunctor Uo.ι))ᶜ) (E : DqcZ X W) :
    IsIso ((edsAdj hsq hXqs hVqc hVqs W hW).unit.app E) := by
  let f := edsEtaleHom B S hS hsq
  have hét := isEtale_edsEtaleHom B S hS hsq
  have h₁ : IsIso ((etaleDerivedModuleAdjunction B S hS f hét).unit.app E.obj.obj) :=
    (AlgebraicGeometry.Space.isIso_unit_derivedRestrict_of_cohomologySupportedOn B S hS) hsq
      (etaleDerivedModuleAdjunction B S hS f hét) E.obj.obj
      (fun i ↦ (E.property i).trans hWZ)
  have : IsIso ((ιZ X W).map ((edsAdj hsq hXqs hVqc hVqs W hW).unit.app E)) := by
    rw [pullPushZAdj_unit_app f W (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
      (isQuasiSeparated_edsEtaleMap hsq hVqs) hW E]
    exact isIso_pullPushAdj_unit_app f hét E.obj.obj h₁
  exact isIso_of_fully_faithful (ιZ X W) _

/-- The counit of the restricted adjunction `Lf^* ⊣ Rf_*` of an elementary distinguished square is
invertible for `W ⊆ |X| ∖ |U|` (Stacks 08GG (2)(b)). -/
theorem isIso_edsAdj_counit_app
    (hWZ : W ⊆ (Set.range (pointsMap B S hS Uo.toFunctor Uo.ι))ᶜ)
    (F : DqcZ (edsEtale B S hS hsq) (edsW hsq W)) :
    IsIso ((edsAdj hsq hXqs hVqc hVqs W hW).counit.app F) := by
  let f := edsEtaleHom B S hS hsq
  have hét := isEtale_edsEtaleHom B S hS hsq
  have h₁ : IsIso ((etaleDerivedModuleAdjunction B S hS f hét).counit.app F.obj.obj) :=
    (AlgebraicGeometry.Space.isIso_counit_derivedPushforward_of_cohomologySupportedOn B S hS) hsq
      (etaleDerivedModuleAdjunction B S hS f hét) F.obj.obj
      (fun i ↦ (F.property i).trans (Set.preimage_mono hWZ))
  have : IsIso ((ιZ _ _).map ((edsAdj hsq hXqs hVqc hVqs W hW).counit.app F)) := by
    rw [pullPushZAdj_counit_app f W (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
      (isQuasiSeparated_edsEtaleMap hsq hVqs) hW F]
    exact isIso_pullPushAdj_counit_app f hét F.obj.obj h₁
  exact isIso_of_fully_faithful (ιZ _ _) _

/-- Lemma A.6 in elementary form: the unit and counit of the restricted adjunction
`Lf^* ⊣ Rf_*` are invertible, and both functors preserve `D^{≤ n}` and `D^{≥ n}` of the standard
`t`-structures.  `isIso_edsAdj_unit_counit_and_tExact` packages it. -/
theorem isIso_edsAdj_unit_counit_and_preserves_isLE_isGE (hWZ : W ⊆ (Set.range (pointsMap B S hS
    Uo.toFunctor Uo.ι))ᶜ) :
    IsIso (edsAdj hsq hXqs hVqc hVqs W hW).unit ∧
      IsIso (edsAdj hsq hXqs hVqc hVqs W hW).counit ∧
      (∀ (E : DqcZ X W) (n : ℤ), ((standardTStructure X W).IsLE E n →
        (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsLE
          ((pullZ (edsEtaleHom B S hS hsq) W).obj E) n) ∧
        ((standardTStructure X W).IsGE E n →
        (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsGE
          ((pullZ (edsEtaleHom B S hS hsq) W).obj E) n)) ∧
      ∀ (F : DqcZ (edsEtale B S hS hsq) (edsW hsq W)) (n : ℤ),
        ((standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsLE F n →
          (standardTStructure X W).IsLE ((pushZ (edsEtaleHom B S hS hsq) W
            (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
            (isQuasiSeparated_edsEtaleMap hsq hVqs) hW).obj F) n) ∧
        ((standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsGE F n →
          (standardTStructure X W).IsGE ((pushZ (edsEtaleHom B S hS hsq) W
            (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
            (isQuasiSeparated_edsEtaleMap hsq hVqs) hW).obj F) n) := by
  let f := edsEtaleHom B S hS hsq
  have hfqc := isQuasiCompact_edsEtaleMap hsq hXqs hVqc
  have hfqs := isQuasiSeparated_edsEtaleMap hsq hVqs
  let adj := edsAdj hsq hXqs hVqc hVqs W hW
  have hét := isEtale_edsEtaleHom B S hS hsq
  -- the unit and the counit are invertible (Stacks 08GG (1)(a), (2)(b))
  have := isIso_edsAdj_unit_app hsq hXqs hVqc hVqs W hW hWZ
  have := isIso_edsAdj_counit_app hsq hXqs hVqc hVqs W hW hWZ
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  -- `Lf^*` is `t`-exact: `f` is étale
  have hle : ∀ (E : DqcZ X W) (n : ℤ), (standardTStructure X W).IsLE E n →
      (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsLE ((pullZ f W).obj E) n :=
    fun E n hE ↦ by
      rw [standardTStructure_isLE_iff, DerivedCategory.isLE_iff] at hE ⊢
      exact fun i hi ↦ isZero_homology_pull_of_isEtale f hét _ i (hE i hi)
  have hge : ∀ (E : DqcZ X W) (n : ℤ), (standardTStructure X W).IsGE E n →
      (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsGE ((pullZ f W).obj E) n :=
    fun E n hE ↦ by
      rw [standardTStructure_isGE_iff, DerivedCategory.isGE_iff] at hE ⊢
      exact fun i hi ↦ isZero_homology_pull_of_isEtale f hét _ i (hE i hi)
  -- `Rf_*` is `t`-exact: it is an inverse of `Lf^*`
  have : (pullZ f W).Additive := Functor.IsTriangulated.instAdditive _
  have : (pushZ f W hfqc hfqs hW).Additive := Functor.IsTriangulated.instAdditive _
  have hG := isLE_isGE_rightAdjoint_of_equivalence _ _ adj hle hge
  exact ⟨inferInstance, inferInstance, fun E n ↦ ⟨hle E n, hge E n⟩, hG⟩

include hXqs hVqc hVqs hW in
/-- The equivalence of GL26 Lemma A.6 (`lem:etale_nbhd_preferred_class_equivalences`) as an
equivalence of triangulated categories: for `W ⊆ |X| ∖ |U|` closed there is a triangulated
equivalence `e` between `D_{qc,W}(X)` and `D_{qc,|f|⁻¹ W}(V)` such that `e(E)` lies in `D^{≤ n}` iff
`E` does. -/
theorem exists_triangulatedEquivalence_edsW
    (hWZ : W ⊆ (Set.range (pointsMap B S hS Uo.toFunctor Uo.ι))ᶜ) :
    ∃ (e : DqcZ X W ≌ DqcZ (edsEtale B S hS hsq) (edsW hsq W)) (_ : e.functor.CommShift ℤ)
      (_ : e.inverse.CommShift ℤ), e.functor.Additive ∧ e.functor.IsTriangulated ∧
      e.inverse.IsTriangulated ∧ ∀ (E : DqcZ X W) (n : ℤ),
        (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).le n (e.functor.obj E) ↔
          (standardTStructure X W).le n E := by
  have hA6 := isIso_edsAdj_unit_counit_and_preserves_isLE_isGE hsq hXqs hVqc hVqs W hW hWZ
  let adj := edsAdj hsq hXqs hVqc hVqs W hW
  have := hA6.1
  have := hA6.2.1
  refine ⟨adj.toEquivalence, instCommShiftPullZ (edsEtaleHom B S hS hsq) W,
    instCommShiftPushZ (edsEtaleHom B S hS hsq) W (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
      (isQuasiSeparated_edsEtaleMap hsq hVqs) hW,
    Functor.IsTriangulated.instAdditive (pullZ (edsEtaleHom B S hS hsq) W),
    instIsTriangulatedPullZ (edsEtaleHom B S hS hsq) W,
    instIsTriangulatedPushZ (edsEtaleHom B S hS hsq) W (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
      (isQuasiSeparated_edsEtaleMap hsq hVqs) hW, fun E n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact ((standardTStructure X W).le n).prop_of_iso (asIso (adj.unit.app E)).symm
      ((hA6.2.2.2 _ n).1 ⟨h⟩).le
  · exact ((hA6.2.2.1 E n).1 ⟨h⟩).le

/-- **Lemma A.6** (`lem:etale_nbhd_preferred_class_equivalences`), clause (1), over algebraic
spaces.  Let `(U ⊆ X, f : V ⟶ X)` be an elementary distinguished square (Stacks 08GM) with `X`
quasi-separated and `V` quasi-compact quasi-separated, `Z = |X| ∖ |U|`, and `W ⊆ Z` closed.  Then
the restrictions of `Lf^*` and `Rf_*` are inverse equivalences between `D_{qc,W}(X)` and
`D_{qc,|f|⁻¹ W}(V)` (the unit and counit of the restricted adjunction are invertible, Stacks
08GG (1)(a), (2)(b)), and both are `t`-exact for the standard `t`-structures
(`Functor.TExact`): `Lf^*` because `f` is étale, `Rf_*` because it is an inverse of a `t`-exact
equivalence.  (`X` quasi-separated and `V` quasi-compact quasi-separated make `f` quasi-compact
and quasi-separated, Stacks 073B, so that `Rf_*` preserves `D_qc`.)

Source statement: Consider an elementary distinguished square $j\colon U \to X$ and $f\colon V \to
X$ where $X$ is quasi-separated and $V$ is quasi-compact and quasi-separated. Set $Z:= |X|\setminus
|U|$, and let $W\subseteq Z$ be a closed subset. Then the restrictions of $\mathbf{L}f^\ast$ and
$\mathbf{R}f_\ast$ yield $t$-exact equivalences: (1) $D_{\operatorname{qc},f^{-1}(W)}(V)$ and
$D_{\operatorname{qc},W}(X)$ -/
@[paper GL26 "lem:etale_nbhd_preferred_class_equivalences" "(1)"]
theorem isIso_edsAdj_unit_counit_and_tExact (hWZ : W ⊆ (Set.range (pointsMap B S hS Uo.toFunctor
    Uo.ι))ᶜ) :
    IsIso (edsAdj hsq hXqs hVqc hVqs W hW).unit ∧
      IsIso (edsAdj hsq hXqs hVqc hVqs W hW).counit ∧
      (pullZ (edsEtaleHom B S hS hsq) W).TExact (standardTStructure X W)
        (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)) ∧
      (pushZ (edsEtaleHom B S hS hsq) W (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
        (isQuasiSeparated_edsEtaleMap hsq hVqs) hW).TExact
        (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)) (standardTStructure X W) := by
  have h := isIso_edsAdj_unit_counit_and_preserves_isLE_isGE
      hsq hXqs hVqc hVqs
    W hW hWZ
  have hL := h.2.2.1
  have hR := h.2.2.2
  refine ⟨h.1, h.2.1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Functor.RightTExact.mk _ _ _ fun E _ ↦ (hL E 0).1 inferInstance
  · exact Functor.LeftTExact.mk _ _ _ fun E _ ↦ (hL E 0).2 inferInstance
  · exact Functor.RightTExact.mk _ _ _ fun F _ ↦ (hR F 0).1 inferInstance
  · exact Functor.LeftTExact.mk _ _ _ fun F _ ↦ (hR F 0).2 inferInstance

/-- **Lemma A.6** (`lem:etale_nbhd_preferred_class_equivalences`), clause (2): the equivalence of
`isIso_edsAdj_unit_counit_and_tExact` restricts to the bounded objects `D^b_{qc,W}(X)` and
`D^b_{qc,|f|⁻¹ W}(V)` (bounded
for the standard `t`-structures): an object `E` of `D_{qc,W}(X)` is bounded iff `Lf^* E` is, and
`Rf_*` sends bounded objects to bounded objects.

Source statement: Consider an elementary distinguished square $j\colon U \to X$ and $f\colon V \to
X$ where $X$ is quasi-separated and $V$ is quasi-compact and quasi-separated. Set $Z:= |X|\setminus
|U|$, and let $W\subseteq Z$ be a closed subset. Then the restrictions of $\mathbf{L}f^\ast$ and
$\mathbf{R}f_\ast$ yield $t$-exact equivalences: […] (2) $D_{\operatorname{qc},f^{-1}(W)}^b(V)$ and
$D_{\operatorname{qc},W}^b(X)$. -/
@[paper GL26 "lem:etale_nbhd_preferred_class_equivalences" "(2)"]
theorem isBounded_pullZ_iff_and_isBounded_pushZ_edsEtaleMap (hWZ : W ⊆ (Set.range (pointsMap B S hS
    Uo.toFunctor Uo.ι))ᶜ) :
    (∀ E : DqcZ X W, (∃ a b : ℤ, (standardTStructure X W).IsGE E a ∧
        (standardTStructure X W).IsLE E b) ↔
      ∃ a b : ℤ, (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsGE
          ((pullZ (edsEtaleHom B S hS hsq) W).obj E) a ∧
        (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsLE
          ((pullZ (edsEtaleHom B S hS hsq) W).obj E) b) ∧
      ∀ F : DqcZ (edsEtale B S hS hsq) (edsW hsq W),
        (∃ a b : ℤ, (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsGE F a ∧
          (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsLE F b) →
        ∃ a b : ℤ, (standardTStructure X W).IsGE ((pushZ (edsEtaleHom B S hS hsq) W
            (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
            (isQuasiSeparated_edsEtaleMap hsq hVqs) hW).obj F) a ∧
          (standardTStructure X W).IsLE ((pushZ (edsEtaleHom B S hS hsq) W
            (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
            (isQuasiSeparated_edsEtaleMap hsq hVqs) hW).obj F) b := by
  have h := isIso_edsAdj_unit_counit_and_preserves_isLE_isGE
      hsq hXqs hVqc hVqs
    W hW hWZ
  have hu := h.1
  have hL := h.2.2.1
  have hR := h.2.2.2
  have hpushBd : ∀ F : DqcZ (edsEtale B S hS hsq) (edsW hsq W),
      (∃ a b : ℤ, (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsGE F a ∧
        (standardTStructure (edsEtale B S hS hsq) (edsW hsq W)).IsLE F b) →
      ∃ a b : ℤ, (standardTStructure X W).IsGE ((pushZ (edsEtaleHom B S hS hsq) W
          (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
          (isQuasiSeparated_edsEtaleMap hsq hVqs) hW).obj F) a ∧
        (standardTStructure X W).IsLE ((pushZ (edsEtaleHom B S hS hsq) W
          (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
          (isQuasiSeparated_edsEtaleMap hsq hVqs) hW).obj F) b :=
    fun F ↦ Exists.imp fun a ↦ Exists.imp fun b h ↦ ⟨(hR F a).2 h.1, (hR F b).1 h.2⟩
  refine ⟨fun E ↦ ⟨Exists.imp fun a ↦ Exists.imp fun b h ↦ ⟨(hL E a).2 h.1, (hL E b).1 h.2⟩,
    fun h ↦ ?_⟩, hpushBd⟩
  obtain ⟨a, b, ha, hb⟩ := hpushBd _ h
  have e := asIso ((edsAdj hsq hXqs hVqc hVqs W hW).unit.app E)
  have ha' : (standardTStructure X W).IsGE (((pullZ (edsEtaleHom B S hS hsq) W ⋙
      pushZ (edsEtaleHom B S hS hsq) W (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
        (isQuasiSeparated_edsEtaleMap hsq hVqs) hW)).obj E) a := ha
  have hb' : (standardTStructure X W).IsLE (((pullZ (edsEtaleHom B S hS hsq) W ⋙
      pushZ (edsEtaleHom B S hS hsq) W (isQuasiCompact_edsEtaleMap hsq hXqs hVqc)
        (isQuasiSeparated_edsEtaleMap hsq hVqs) hW)).obj E) b := hb
  exact ⟨a, b, (standardTStructure X W).isGE_of_iso e.symm a,
    (standardTStructure X W).isLE_of_iso e.symm b⟩

end LemmaA6Statement

end DCAG.WeakApproximability
