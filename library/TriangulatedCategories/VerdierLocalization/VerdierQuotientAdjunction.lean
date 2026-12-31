/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ring
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.Tags.Attribute

/-!
# Exact functors and adjunctions on Verdier quotients

Let `A` and `B` be thick subcategories of triangulated categories `C` and `D`, with Verdier
quotients `q : C ⥤ C/A` and `q' : D ⥤ D/B`.  An exact functor `F : C ⥤ D` with `F(A) ⊆ B` induces an
exact functor `C/A ⥤ D/B`, and an adjunction `F ⊣ G` of exact functors with `F(A) ⊆ B` and
`G(B) ⊆ A` induces an adjunction of the induced functors.

A Verdier quotient of `C` by `A` is any exact functor which is a localization at `A.trW`, the
morphisms whose cone lies in `A`.

## Main definitions

* `CategoryTheory.Functor.mapVerdierQuotient`: the functor `C/A ⥤ D/B` induced by `F`.
* `CategoryTheory.Adjunction.mapVerdierQuotient`: the adjunction of the induced functors.

## Main results

* `CategoryTheory.ObjectProperty.trW_iff_isIso_map`: the cone of `f` lies in the thick subcategory
  `A` if and only if `q(f)` is an isomorphism.
* `CategoryTheory.Functor.isTriangulated_mapVerdierQuotient`: the induced functor is exact.
* `CategoryTheory.Adjunction.mapVerdierQuotient_unit_app`, `…_counit_app`: the unit and the counit.
* `CategoryTheory.Adjunction.full_and_faithful_mapVerdierQuotient_iff`,
  `…_rightAdjoint_iff`: the induced functors are fully faithful if and only if the cones of the
  unit, respectively of the counit, lie in the thick subcategory.
* `CategoryTheory.NatTrans.instIsTriangulatedConeMem`, `…instIsStableUnderRetractsConeMem`: for a
  natural transformation `τ` of exact functors, the objects at which the cone of `τ` lies in a thick
  subcategory form a thick subcategory.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 4.1.
* [Stacks] The Stacks Project, Tags 05RI, 05RJ and 05RK.

## Tags

triangulated category, Verdier quotient, adjunction, thick subcategory
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-! ### Morphisms with cone in a thick subcategory -/

/-- The cone of a morphism `f` lies in the thick subcategory `A` if and only if `f` is an
isomorphism in the Verdier quotient by `A`.  The kernel of the quotient is `A` (Stacks, Tag 05RK,
AxiomMath's `kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel`). -/
theorem ObjectProperty.trW_iff_isIso_map [IsTriangulated C] (A : ObjectProperty C)
    [A.IsTriangulated] [A.IsStableUnderRetracts] (q : C ⥤ D) [q.CommShift ℤ] [q.IsTriangulated]
    [q.IsLocalization A.trW] {X Y : C} (f : X ⟶ Y) : A.trW f ↔ IsIso (q.map f) := by
  refine ⟨Localization.inverts q A.trW f, fun h ↦ ?_⟩
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hZ : IsZero (q.obj Z) := (Triangle.isZero₃_iff_isIso₁ _ (q.map_distinguished _ hT)).2 ‹_›
  obtain ⟨Z', hZ'⟩ := ((kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel A q).1 Z).1 hZ
  rw [isoClosure_eq_self] at hZ'
  exact ⟨Z, g, h, hT, A.prop_of_retract (BinaryBiproduct.bicone Z Z').retract_left hZ'⟩

/-! ### The objects at which a natural transformation has its cone in a thick subcategory -/

section Cone

variable {K H : C ⥤ D} (τ : K ⟶ H) (A : ObjectProperty D)

/-- The objects `X` for which the cone of `τ.app X` lies in `A`. -/
def NatTrans.coneMem : ObjectProperty C := fun X ↦ A.trW (τ.app X)

variable {τ A} in
omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The cone of `τ.app X` lies in `A` if and only if `τ.app X` is in the class of morphisms with
cone in `A`. -/
theorem NatTrans.coneMem_iff {X : C} : τ.coneMem A X ↔ A.trW (τ.app X) :=
  Iff.rfl

variable [A.IsTriangulated] [A.IsStableUnderRetracts] [K.CommShift ℤ] [H.CommShift ℤ]
  [K.IsTriangulated] [H.IsTriangulated]

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [A.IsTriangulated] [K.CommShift ℤ] [H.CommShift ℤ]
  [K.IsTriangulated] [H.IsTriangulated] in
/-- For a natural transformation `τ` of functors that preserve finite products, the cone at a finite
product is the product of the cones.  So if it lies in a thick subcategory, then so does each of
them. -/
theorem NatTrans.coneMem_of_coneMem_pi {J : Type*} [Finite J] (Z : J → C) [HasProduct Z]
    [PreservesLimit (Discrete.functor Z) K] [PreservesLimit (Discrete.functor Z) H]
    (hZ : τ.coneMem A (∏ᶜ Z)) (j : J) : τ.coneMem A (Z j) := by
  classical
  -- the distinguished triangles on the components of `τ` and their product
  choose W u v hW using fun j ↦ distinguished_cocone_triangle (τ.app (Z j))
  let T (j : J) := Triangle.mk (τ.app (Z j)) (u j) (v j)
  have hτ : A.trW (productTriangle T).mor₁ := by
    refine (A.trW.arrow_mk_iso_iff (Arrow.isoMk (PreservesProduct.iso K Z)
      (PreservesProduct.iso H Z) ?_)).1 hZ
    have h : piComparison K Z ≫ Limits.Pi.map (fun j ↦ τ.app (Z j)) =
        τ.app (∏ᶜ Z) ≫ piComparison H Z := Pi.hom_ext _ _ fun j ↦ by simp
    exact h
  have hA := (A.trW_iff_of_distinguished _ (productTriangle_distinguished T hW)).1 hτ
  refine ⟨W j, u j, v j, hW j, A.prop_of_retract (Y := ∏ᶜ W) ?_ hA⟩
  exact ⟨Pi.lift fun i ↦ if h : j = i then eqToHom (congrArg W h) else 0, Pi.π W j, by simp⟩

/-- The objects at which the cone of a natural transformation of exact functors lies in a thick
subcategory are closed under direct summands. -/
instance NatTrans.instIsStableUnderRetractsConeMem : (τ.coneMem A).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    obtain ⟨X', g, h, hT⟩ := distinguished_cocone_triangle r.i
    have h₀ : h = 0 := by
      have : Mono (r.i⟦(1 : ℤ)⟧') := (r.map (shiftFunctor C (1 : ℤ))).splitMono.mono
      exact Mono.right_cancellation _ _ (by simpa using comp_distTriang_mor_zero₃₁ _ hT)
    obtain ⟨(e : Y ≅ X ⊞ X'), -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT h₀
    let Z : Bool → C := fun b ↦ bif b then X else X'
    have hZ : IsIso (Pi.lift fun | true => biprod.fst | false => biprod.snd : X ⊞ X' ⟶ ∏ᶜ Z) := by
      let p : ∏ᶜ Z ⟶ X := Pi.π Z true
      let p' : ∏ᶜ Z ⟶ X' := Pi.π Z false
      refine ⟨biprod.lift p p', ?_, ?_⟩
      · apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, Category.id_comp]
          exact Pi.lift_comp_π _ _
        · rw [Category.assoc, biprod.lift_snd, Category.id_comp]
          exact Pi.lift_comp_π _ _
      · refine Pi.hom_ext _ _ fun b ↦ ?_
        rw [Category.assoc, Pi.lift_comp_π, Category.id_comp]
        cases b
        exacts [biprod.lift_snd p p', biprod.lift_fst p p']
    let φ : Y ≅ ∏ᶜ Z := e ≪≫ asIso (Pi.lift fun | true => biprod.fst | false => biprod.snd)
    exact τ.coneMem_of_coneMem_pi A Z ((A.trW.arrow_mk_iso_iff
      (Arrow.isoMk (K.mapIso φ) (H.mapIso φ) (τ.naturality φ.hom))).1 hY) true

/-- The objects at which the cone of a natural transformation of exact functors, compatible with the
shifts, lies in a thick subcategory form a triangulated subcategory. -/
instance NatTrans.instIsTriangulatedConeMem [IsTriangulated D] [NatTrans.CommShift τ ℤ] :
    (τ.coneMem A).IsTriangulated where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
    have : IsIso (τ.app Z) := (K.map_isZero hZ).isIso (H.map_isZero hZ) _
    exact ⟨Z, hZ, A.trW_of_isIso _⟩
  isStableUnderShiftBy n := ⟨fun X hX ↦ (A.trW.arrow_mk_iso_iff (Arrow.isoMk
    ((K.commShiftIso n).app X) ((H.commShiftIso n).app X)
      (NatTrans.shift_app_comm τ n X))).2 (hX.shift n)⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    let q := A.trW.Q
    let φ : K.mapTriangle.obj T ⟶ H.mapTriangle.obj T :=
      { hom₁ := τ.app _
        hom₂ := τ.app _
        hom₃ := τ.app _
        comm₁ := (τ.naturality _)
        comm₂ := (τ.naturality _)
        comm₃ := by
          simp [NatTrans.shift_app_comm] }
    refine (A.trW_iff_isIso_map q _).2 (isIso₂_of_isIso₁₃ (q.mapTriangle.map φ)
      (q.map_distinguished _ (K.map_distinguished _ hT))
      (q.map_distinguished _ (H.map_distinguished _ hT))
      ((A.trW_iff_isIso_map q _).1 h₁) ((A.trW_iff_isIso_map q _).1 h₃))

end Cone

/-! ### The induced functor -/

variable {C' D' : Type*} [Category* C'] [Category* D'] {A : ObjectProperty C} {B : ObjectProperty D}

namespace Functor

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hF : A ≤ B.inverseImage F) (q : C ⥤ C')
  [q.IsLocalization A.trW] (q' : D ⥤ D') [q'.IsLocalization B.trW]

include hF in
/-- An exact functor `F` with `F(A) ⊆ B` sends morphisms with cone in `A` to morphisms with cone in
`B`. -/
theorem trW_map_of_le_inverseImage {X Y : C} (f : X ⟶ Y) (hf : A.trW f) : B.trW (F.map f) := by
  obtain ⟨Z, g, h, hT, hZ⟩ := hf
  exact .mk B (F.map_distinguished _ hT) (hF Z hZ)

/-- The functor `C/A ⥤ D/B` induced by an exact functor `F : C ⥤ D` with `F(A) ⊆ B` (Stacks, Tag
05RJ). -/
def mapVerdierQuotient : C' ⥤ D' :=
  Localization.lift (F ⋙ q') (fun _ _ f hf ↦
    Localization.inverts q' B.trW _ (F.trW_map_of_le_inverseImage hF f hf)) q

instance : Localization.Lifting q A.trW (F ⋙ q') (F.mapVerdierQuotient hF q q') :=
  Localization.liftingLift _ _ _

/-- The induced functor on the quotients commutes with the quotient functors. -/
def mapVerdierQuotientIso : q ⋙ F.mapVerdierQuotient hF q q' ≅ F ⋙ q' :=
  Localization.Lifting.iso q A.trW (F ⋙ q') (F.mapVerdierQuotient hF q q')

instance : CatCommSq F q q' (F.mapVerdierQuotient hF q q') :=
  ⟨(F.mapVerdierQuotientIso hF q q').symm⟩

section Triangulated

variable [HasShift C' ℤ] [HasShift D' ℤ] [q.CommShift ℤ] [q'.CommShift ℤ] [A.IsTriangulated]

/-- The induced functor on the quotients commutes with the shifts. -/
instance instCommShiftMapVerdierQuotient : (F.mapVerdierQuotient hF q q').CommShift ℤ :=
  commShiftOfLocalization q A.trW ℤ (F ⋙ q') _

instance instCommShiftMapVerdierQuotientIsoHom :
    NatTrans.CommShift (F.mapVerdierQuotientIso hF q q').hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization q A.trW ℤ (F ⋙ q') _

variable [CategoryTheory.IsTriangulated C] [HasZeroObject C'] [HasZeroObject D']
  [Preadditive C'] [Preadditive D'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated C'] [Pretriangulated D']
  [q.IsTriangulated] [q'.IsTriangulated]

/-- **Lemma 4.1** (`lem:restrict_adjunction_to_Verdier_quotient`), exactness: the functor
`C/A ⥤ D/B` induced by an exact functor `F` with `F(A) ⊆ B` is exact (Stacks, Tag 05RJ).

Source statement: "Let $\mathcal{T}$ and $\mathcal{S}$ be triangulated categories. Suppose
$\mathcal{A}\subseteq \mathcal{T}$ and $\mathcal{B}\subseteq \mathcal{S}$ are thick subcategories.
[...] If $F(\mathcal{A})\subseteq \mathcal{B}$ and $G(\mathcal{B})\subseteq \mathcal{A}$, then there
exists an induced pair of adjoint exact functors $\overline{F} \colon \mathcal{T}/\mathcal{A}
\leftrightarrows \mathcal{S}/\mathcal{B} \colon \overline{G}.$" The statement is about one functor,
and gives the exactness of $\overline{F}$ and of $\overline{G}$. -/
@[paper Lan26g "lem:restrict_adjunction_to_Verdier_quotient" "(exactness)"]
instance isTriangulated_mapVerdierQuotient : (F.mapVerdierQuotient hF q q').IsTriangulated :=
  have := Localization.essSurj_mapArrow q A.trW
  isTriangulated_of_precomp_iso (F.mapVerdierQuotientIso hF q q')

end Triangulated

end Functor

/-! ### The induced adjunction -/

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ]
  [G.IsTriangulated] (adj : F ⊣ G) (hF : A ≤ B.inverseImage F) (hG : B ≤ A.inverseImage G)
  (q : C ⥤ C') [q.IsLocalization A.trW] (q' : D ⥤ D') [q'.IsLocalization B.trW]

/-- **Lemma 4.1** (`lem:restrict_adjunction_to_Verdier_quotient`), the adjunction: an adjunction
`F ⊣ G` of exact functors with `F(A) ⊆ B` and `G(B) ⊆ A` induces an adjunction of the induced
functors on the Verdier quotients (Mathlib's `Adjunction.localization`).

Source statement: "Let $\mathcal{T}$ and $\mathcal{S}$ be triangulated categories. Suppose
$\mathcal{A}\subseteq \mathcal{T}$ and $\mathcal{B}\subseteq \mathcal{S}$ are thick subcategories.
Consider a pair of adjoint exact functors $F \colon \mathcal{T} \leftrightarrows \mathcal{S} \colon
G.$ If $F(\mathcal{A})\subseteq \mathcal{B}$ and $G(\mathcal{B})\subseteq \mathcal{A}$, then there
exists an induced pair of adjoint exact functors $\overline{F} \colon \mathcal{T}/\mathcal{A}
\leftrightarrows \mathcal{S}/\mathcal{B} \colon \overline{G}.$" -/
@[paper Lan26g "lem:restrict_adjunction_to_Verdier_quotient" "(adjunction)"]
def mapVerdierQuotient : F.mapVerdierQuotient hF q q' ⊣ G.mapVerdierQuotient hG q' q :=
  adj.localization q A.trW q' B.trW _ _

/-- **Lemma 4.1** (`lem:restrict_adjunction_to_Verdier_quotient`), the unit: at `q(X)`, the unit
of the induced adjunction is `q(η_X)`, up to the comparison of the induced functors with `F` and
`G`.

Source statement: "Let $\mathcal{T}$ and $\mathcal{S}$ be triangulated categories. Suppose
$\mathcal{A}\subseteq \mathcal{T}$ and $\mathcal{B}\subseteq \mathcal{S}$ are thick subcategories.
[...] In particular, if $\epsilon$ and $\eta$ are respectively the counit and unit of $F\dashv G$,
then the unit and counit of $\overline{F}\dashv \overline{G}$ are respectively induced by
$\pi_\mathcal{A} (\eta_U)$ and $\pi_\mathcal{B} (\epsilon_V)$ for all $\pi_\mathcal{A} (U)\in
\mathcal{T}/\mathcal{A}$ and $\pi_{\mathcal{B}} (V)\in \mathcal{S}/\mathcal{B}$." -/
@[paper Lan26g "lem:restrict_adjunction_to_Verdier_quotient" "(unit)"]
theorem mapVerdierQuotient_unit_app (X : C) :
    (adj.mapVerdierQuotient hF hG q q').unit.app (q.obj X) =
      q.map (adj.unit.app X) ≫ (G.mapVerdierQuotientIso hG q' q).inv.app (F.obj X) ≫
        (G.mapVerdierQuotient hG q' q).map ((F.mapVerdierQuotientIso hF q q').inv.app X) :=
  adj.localization_unit_app q A.trW q' B.trW _ _ X

/-- **Lemma 4.1** (`lem:restrict_adjunction_to_Verdier_quotient`), the counit: at `q'(Y)`, the
counit of the induced adjunction is `q'(ε_Y)`, up to the comparison of the induced functors with `F`
and `G`.

Source statement: "Let $\mathcal{T}$ and $\mathcal{S}$ be triangulated categories. Suppose
$\mathcal{A}\subseteq \mathcal{T}$ and $\mathcal{B}\subseteq \mathcal{S}$ are thick subcategories.
[...] In particular, if $\epsilon$ and $\eta$ are respectively the counit and unit of $F\dashv G$,
then the unit and counit of $\overline{F}\dashv \overline{G}$ are respectively induced by
$\pi_\mathcal{A} (\eta_U)$ and $\pi_\mathcal{B} (\epsilon_V)$ for all $\pi_\mathcal{A} (U)\in
\mathcal{T}/\mathcal{A}$ and $\pi_{\mathcal{B}} (V)\in \mathcal{S}/\mathcal{B}$." -/
@[paper Lan26g "lem:restrict_adjunction_to_Verdier_quotient" "(counit)"]
theorem mapVerdierQuotient_counit_app (Y : D) :
    (adj.mapVerdierQuotient hF hG q q').counit.app (q'.obj Y) =
      (F.mapVerdierQuotient hF q q').map ((G.mapVerdierQuotientIso hG q' q).hom.app Y) ≫
        (F.mapVerdierQuotientIso hF q q').hom.app (G.obj Y) ≫ q'.map (adj.counit.app Y) :=
  adj.localization_counit_app q A.trW q' B.trW _ _ Y

include hF hG in
/-- The induced functor `C/A ⥤ D/B` is fully faithful if and only if the cone of the unit of `F ⊣ G`
lies in `A` at each object (Stacks, Tag 07RB, for the induced adjunction). -/
theorem full_and_faithful_mapVerdierQuotient_iff [CategoryTheory.IsTriangulated C]
    [A.IsTriangulated] [A.IsStableUnderRetracts] [HasZeroObject C'] [HasShift C' ℤ] [Preadditive C']
    [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C'] [q.CommShift ℤ]
    [q.IsTriangulated] :
    (F.mapVerdierQuotient hF q q').Full ∧ (F.mapVerdierQuotient hF q q').Faithful ↔
      ∀ X, A.trW (adj.unit.app X) := by
  let adj' := adj.mapVerdierQuotient hF hG q q'
  have h (X : C) : A.trW (adj.unit.app X) ↔ IsIso (adj'.unit.app (q.obj X)) := by
    rw [A.trW_iff_isIso_map q, adj.mapVerdierQuotient_unit_app hF hG q q', isIso_comp_right_iff]
  refine ⟨fun ⟨_, _⟩ X ↦ (h X).2 inferInstance, fun hX ↦ ?_⟩
  have := Localization.essSurj q A.trW
  have : IsIso adj'.unit := (NatTrans.isIso_iff_isIso_app _).2 fun X ↦
    (NatTrans.isIso_app_iff_of_iso adj'.unit (q.objObjPreimageIso X)).1 ((h _).1 (hX _))
  exact ⟨adj'.fullyFaithfulLOfIsIsoUnit.full, adj'.fullyFaithfulLOfIsIsoUnit.faithful⟩

include hF hG in
/-- The induced functor `D/B ⥤ C/A` is fully faithful if and only if the cone of the counit of
`F ⊣ G` lies in `B` at each object (Stacks, Tag 07RB, for the induced adjunction). -/
theorem full_and_faithful_mapVerdierQuotient_rightAdjoint_iff [CategoryTheory.IsTriangulated D]
    [B.IsTriangulated] [B.IsStableUnderRetracts] [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
    [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D'] [q'.CommShift ℤ]
    [q'.IsTriangulated] :
    (G.mapVerdierQuotient hG q' q).Full ∧ (G.mapVerdierQuotient hG q' q).Faithful ↔
      ∀ Y, B.trW (adj.counit.app Y) := by
  let adj' := adj.mapVerdierQuotient hF hG q q'
  have h (Y : D) : B.trW (adj.counit.app Y) ↔ IsIso (adj'.counit.app (q'.obj Y)) := by
    rw [B.trW_iff_isIso_map q', adj.mapVerdierQuotient_counit_app hF hG q q', isIso_comp_left_iff,
      isIso_comp_left_iff]
  refine ⟨fun ⟨_, _⟩ Y ↦ (h Y).2 inferInstance, fun hY ↦ ?_⟩
  have := Localization.essSurj q' B.trW
  have : IsIso adj'.counit := (NatTrans.isIso_iff_isIso_app _).2 fun Y ↦
    (NatTrans.isIso_app_iff_of_iso adj'.counit (q'.objObjPreimageIso Y)).1 ((h _).1 (hY _))
  exact ⟨adj'.fullyFaithfulROfIsIsoCounit.full, adj'.fullyFaithfulROfIsIsoCounit.faithful⟩

end Adjunction

/-! ### The thick subcategories attached to an adjunction -/

namespace Adjunction

variable {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated] (adj : F ⊣ G)

/-- **Lemma 4.1** (`lem:restrict_adjunction_to_Verdier_quotient`), the subcategory `T₁`: for an
adjunction `F ⊣ G` with `F` exact and a thick subcategory `A` of `C`, the objects at which the cone
of the unit lies in `A` form a thick subcategory.

Source statement: "Let $\mathcal{T}$ and $\mathcal{S}$ be triangulated categories. Suppose
$\mathcal{A}\subseteq \mathcal{T}$ and $\mathcal{B}\subseteq \mathcal{S}$ are thick subcategories.
[...] Furthermore, the strictly full subcategory $\mathcal{T}_1$ of $E\in \mathcal{T}$ such that
$\operatorname{cone}(\eta_E) \in \mathcal{A}$ is thick, and similarly for $\mathcal{S}_1$ given by
$B\in \mathcal{S}$ such that $\operatorname{cone}(\epsilon_B) \in \mathcal{B}$." The conditions
`F(A) ⊆ B` and `G(B) ⊆ A` are not used. -/
@[paper Lan26g "lem:restrict_adjunction_to_Verdier_quotient" "(T₁)"]
theorem isTriangulated_and_isStableUnderRetracts_coneMem_unit [CategoryTheory.IsTriangulated C]
    (A : ObjectProperty C) [A.IsTriangulated] [A.IsStableUnderRetracts] :
    (adj.unit.coneMem A).IsTriangulated ∧ (adj.unit.coneMem A).IsStableUnderRetracts := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  exact ⟨inferInstance, inferInstance⟩

/-- **Lemma 4.1** (`lem:restrict_adjunction_to_Verdier_quotient`), the subcategory `S₁`: for an
adjunction `F ⊣ G` with `F` exact and a thick subcategory `B` of `D`, the objects at which the cone
of the counit lies in `B` form a thick subcategory.

Source statement: "Let $\mathcal{T}$ and $\mathcal{S}$ be triangulated categories. Suppose
$\mathcal{A}\subseteq \mathcal{T}$ and $\mathcal{B}\subseteq \mathcal{S}$ are thick subcategories.
[...] Furthermore, the strictly full subcategory $\mathcal{T}_1$ of $E\in \mathcal{T}$ such that
$\operatorname{cone}(\eta_E) \in \mathcal{A}$ is thick, and similarly for $\mathcal{S}_1$ given by
$B\in \mathcal{S}$ such that $\operatorname{cone}(\epsilon_B) \in \mathcal{B}$." The conditions
`F(A) ⊆ B` and `G(B) ⊆ A` are not used. -/
@[paper Lan26g "lem:restrict_adjunction_to_Verdier_quotient" "(S₁)"]
theorem isTriangulated_and_isStableUnderRetracts_coneMem_counit [CategoryTheory.IsTriangulated D]
    (B : ObjectProperty D) [B.IsTriangulated] [B.IsStableUnderRetracts] :
    (adj.counit.coneMem B).IsTriangulated ∧ (adj.counit.coneMem B).IsStableUnderRetracts := by
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  exact ⟨inferInstance, inferInstance⟩

end Adjunction

end CategoryTheory
