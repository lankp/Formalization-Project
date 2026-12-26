/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Tags.Attribute
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.Triangulated.Generators
import StacksFrontier.CategoryTheory.Triangulated.Quotient

/-!
# Generation in a Verdier quotient

Let `K` be a thick subcategory of a triangulated category `T`, with Verdier quotient
`q : T ⥤ T/K`.  If `q(E)` is finitely built from `q(G)`, then `E` is finitely built from the
objects `G ⊞ K₀` with `K₀` in `K`, with a bound on the number of extensions.

The Verdier quotient is any triangulated functor `q` which is a localization at `K.trW`, the
morphisms whose cone lies in `K`.  In terms of the filtration `⟨S⟩ₙ` of a thick envelope, `⟨S⟩ₙ₊₁`
is Mathlib's `S.triangEnvelopeIter n`.

## Main results

* `CategoryTheory.ObjectProperty.trW_of_isIso_map`: a morphism which becomes invertible in the
  Verdier quotient has its cone in `K`.
* `CategoryTheory.ObjectProperty.triangEnvelopeIter_of_iso_map`: if `q(X) ≅ q(Y)` and `Y ∈ ⟨P⟩ₙ`,
  with `K ⊆ ⟨P⟩₁`, then `X ∈ ⟨P⟩ₙ₊₂`.
* `CategoryTheory.ObjectProperty.triangEnvelopeIter_of_triangEnvelopeIter_map`: if
  `q(E) ∈ ⟨q(G)⟩ₙ` for some `n ≥ 1`, then `E ∈ ⟨G ⊞ K₀ | K₀ ∈ K⟩₆ₙ₋₃`.

## References

* [Lan26g, Lemma 3.8]
* [Stacks Project, Tag 05RK](https://stacks.math.columbia.edu/tag/05RK)
-/

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D]

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

variable (K : ObjectProperty C) [K.IsTriangulated] [K.IsStableUnderRetracts] (q : C ⥤ D)
  [q.CommShift ℤ] [q.IsTriangulated] [q.IsLocalization K.trW]

include K in
/-- A morphism whose image in the Verdier quotient by the thick subcategory `K` is invertible has
its cone in `K`: the cone is sent to zero, so it is a direct summand of an object of `K`
([Stacks, Tag 05RK], AxiomMath's
`CategoryTheory.ObjectProperty.kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel`). -/
theorem trW_of_isIso_map {X Y : C} (f : X ⟶ Y) [IsIso (q.map f)] : K.trW f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hZ : IsZero (q.obj Z) := (Triangle.isZero₃_iff_isIso₁ _ (q.map_distinguished _ hT)).2 ‹_›
  obtain ⟨Z', hZ'⟩ := ((kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel K q).1 Z).1 hZ
  rw [isoClosure_eq_self] at hZ'
  exact ⟨Z, g, h, hT, K.prop_of_retract (BinaryBiproduct.bicone Z Z').retract_left hZ'⟩

variable {K} {P : ObjectProperty C}

include K in
/-- If `q(X) ≅ q(Y)` in the Verdier quotient by `K`, where `Y` is built from `P` with at most `n`
extensions and `K` lies in `⟨P⟩₁`, then `X` is built from `P` with at most `n + 2` extensions: the
two morphisms of a roof representing the isomorphism have their cones in `K`. -/
theorem triangEnvelopeIter_of_iso_map (hK : K ≤ P.triangEnvelopeIter 0) {X Y : C}
    (e : q.obj X ≅ q.obj Y) {n : ℕ} (hY : P.triangEnvelopeIter n Y) :
    P.triangEnvelopeIter (n + 2) X := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction q K.trW e.hom
  have hs : IsIso (q.map φ.s) := Localization.inverts q K.trW _ φ.hs
  have hf : IsIso (q.map φ.f) := by
    have h : q.map φ.f = q.map φ.s ≫ e.hom := by
      rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
    rw [h]
    infer_instance
  have hF : P.triangEnvelopeIter (n + 1) φ.X' := by
    obtain ⟨Z, g, h, hT, hZ⟩ := (K.trW_iff' φ.f).1 (K.trW_of_isIso_map q φ.f)
    rw [triangEnvelopeIter_succ]
    exact le_retractClosure _ _ ⟨_, _, _, _, _, hT, by simpa using hK _ hZ, hY⟩
  obtain ⟨Z, g, h, hT, hZ⟩ := φ.hs
  rw [triangEnvelopeIter_succ']
  exact le_retractClosure _ _ ⟨_, _, _, _, _, hT, hF, by simpa using hK _ hZ⟩

include K in
/-- If `q(E)` is a direct summand of `q(X)`, where `X` is built from `P` with at most `n`
extensions and `K` lies in `⟨P⟩₁`, then `E` is built from `P` with at most `n + 2` extensions. -/
theorem triangEnvelopeIter_of_retract_map (hK : K ≤ P.triangEnvelopeIter 0) {E X : C}
    (r : Retract (q.obj E) (q.obj X)) {n : ℕ} (hX : P.triangEnvelopeIter n X) :
    P.triangEnvelopeIter (n + 2) E := by
  have := Localization.essSurj q K.trW
  have := preservesBinaryBiproducts_of_preservesBinaryProducts q
  obtain ⟨A, g, h, hT⟩ := distinguished_cocone_triangle r.i
  have h₀ : h = 0 := by
    have : Mono (r.i⟦(1 : ℤ)⟧') := (r.map (shiftFunctor D (1 : ℤ))).splitMono.mono
    exact Mono.right_cancellation _ _ (by simpa using comp_distTriang_mor_zero₃₁ _ hT)
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT h₀
  let E' := q.objPreimage A
  let i : q.obj (E ⊞ E') ≅ q.obj X :=
    q.mapBiprod E E' ≪≫ biprod.mapIso (Iso.refl _) (q.objObjPreimageIso A) ≪≫ e.symm
  exact prop_of_retract _ (BinaryBiproduct.bicone E E').retract_left
    (triangEnvelopeIter_of_iso_map q hK i hX)

omit [IsTriangulated C] in
/-- A triangulated functor `q` commutes with finite direct sums of shifts: a finite direct sum of
shifts of objects of `q(P)` is isomorphic to the image under `q` of a finite direct sum of shifts of
objects of `P`. -/
theorem binaryProductsClosure_shiftClosure_map_le (P : ObjectProperty C) :
    ((P.map q).shiftClosure ℤ).binaryProductsClosure ≤
      ((P.shiftClosure ℤ).binaryProductsClosure).map q := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts q
  let R := (P.shiftClosure ℤ).binaryProductsClosure
  have : (R.map q).IsClosedUnderBinaryProducts := ⟨by
    rintro Y ⟨p⟩
    obtain ⟨X₁, h₁, ⟨e₁⟩⟩ := p.prop_diag_obj ⟨.left⟩
    obtain ⟨X₂, h₂, ⟨e₂⟩⟩ := p.prop_diag_obj ⟨.right⟩
    refine ⟨X₁ ⊞ X₂, R.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X₁ X₂) h₁ h₂, ⟨?_⟩⟩
    exact q.mapBiprod X₁ X₂ ≪≫ biprod.mapIso e₁ e₂ ≪≫
      (BinaryBiproduct.isLimit _ _).conePointsIsoOfNatIso p.isLimit
        (NatIso.ofComponents (by rintro ⟨_ | _⟩ <;> exact Iso.refl _) (by
          rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨⟨⟨⟩⟩⟩ <;> simp))⟩
  refine limitsClosure_le ?_
  rintro Z ⟨W, n, e, X, hX, ⟨e'⟩⟩
  exact ⟨X⟦n⟧, le_limitsClosure _ _ _ (P.shiftClosure ℤ |>.le_shift n _ (le_shiftClosure _ _ hX)),
    ⟨(q.commShiftIso n).app X ≪≫ (shiftFunctor D n).mapIso e' ≪≫ e.symm⟩⟩

include K in
/-- **Lemma 3.8** (`lem:generation_verdier_quotient`).  Let `K` be a thick subcategory of a
triangulated category and `q` its Verdier quotient.  If `q(E)` is built from `q(G)` with at most
`n` extensions, then `E` is built from the objects `G ⊞ K₀`, `K₀` in `K`, with at most `6n + 2`
extensions.

Source statement: Let $\mathcal{T}$ be a triangulated category.  Fix a thick subcategory
$\mathcal{K}\subseteq\mathcal{T}$.  Denote by $q\colon \mathcal{T}\to\mathcal{T}/\mathcal{K}$ the
Verdier quotient.  Choose $E,G\in \mathcal{T}$.  If $q(E)\in\langle q(G) \rangle_n$ for some
$n\geq 1$, then $E\in\langle \{G\oplus K: K\in \mathcal{K}\} \rangle_{6n-3}$.

Mathlib's `S.triangEnvelopeIter n` is $\langle S \rangle_{n+1}$, so the bound `6n + 2` here is the
printed $6(n+1)-3$. -/
@[paper Lan26g "lem:generation_verdier_quotient"]
theorem triangEnvelopeIter_of_triangEnvelopeIter_map (G : C) {n : ℕ} {E : C}
    (hE : (singleton (q.obj G)).triangEnvelopeIter n (q.obj E)) :
    (ofObj fun K₀ : K.FullSubcategory ↦ G ⊞ K₀.obj).triangEnvelopeIter (6 * n + 2) E := by
  let P : ObjectProperty C := ofObj fun K₀ : K.FullSubcategory ↦ G ⊞ K₀.obj
  have := Localization.essSurj_mapArrow q K.trW
  have : IsTriangulated D := Triangulated.Localization.isTriangulated q K.trW
  have hK : K ≤ P.triangEnvelopeIter 0 := fun X hX ↦
    prop_of_retract _ (BinaryBiproduct.bicone G X).retract_right
      (P.le_triangEnvelopeIter 0 _ (ofObj_apply _ (⟨X, hX⟩ : K.FullSubcategory)))
  have hG : (singleton G).shiftClosure ℤ ≤ P.shiftClosure ℤ := by
    obtain ⟨Z, hZ, hKZ⟩ := K.exists_prop_of_containsZero
    rintro X ⟨_, m, e, ⟨⟩⟩
    exact ⟨_, m, e ≪≫ (shiftFunctor C m).mapIso (isoBiprodZero hZ),
      ofObj_apply _ (⟨Z, hKZ⟩ : K.FullSubcategory)⟩
  have h₀ {X : C} (hX : (singleton (q.obj G)).triangEnvelopeIter 0 (q.obj X)) :
      P.triangEnvelopeIter 2 X := by
    rw [triangEnvelopeIter_zero] at hX
    obtain ⟨W, hW, ⟨r⟩⟩ := hX
    obtain ⟨Y, hY, ⟨e⟩⟩ := binaryProductsClosure_shiftClosure_map_le q (singleton G) W
      (limitsClosure_monotone _ (monotone_shiftClosure
        (singleton_le_iff.2 (prop_map_obj _ q (by simp)))) _ hW)
    refine triangEnvelopeIter_of_retract_map q hK (r.trans (.ofIso e.symm)) ?_
    rw [triangEnvelopeIter_zero]
    exact le_retractClosure _ _ (limitsClosure_monotone _ hG _ hY)
  induction n generalizing E with
  | zero => exact h₀ hE
  | succ n ih =>
    rw [triangEnvelopeIter_succ', ← triangEnvelopeIter_zero] at hE
    obtain ⟨W, ⟨A, B, f, g, h, hT, hA, hB⟩, ⟨r⟩⟩ := hE
    obtain ⟨T, e, hT'⟩ := (q.distTriang_iff _).1 hT
    have hA' := ih (prop_of_iso _ (Triangle.π₁.mapIso e) hA)
    have hB' := h₀ (prop_of_iso _ (Triangle.π₃.mapIso e) hB)
    have hT₂ : P.triangEnvelopeIter (6 * n + 2 + 3) T.obj₂ := by
      rw [triangEnvelopeIter_add' P (m' := 2)]
      exact le_retractClosure _ _ ⟨_, _, _, _, _, hT', hA', hB'⟩
    exact monotone'_triangEnvelopeIter P (by lia) _
      (triangEnvelopeIter_of_retract_map q hK (r.trans (.ofIso (Triangle.π₂.mapIso e))) hT₂)

/-- If `q(G)` is a classical generator of the Verdier quotient by `K`, then a thick subcategory
which contains `K` and `G` is everything. -/
theorem prop_of_triangEnvelope_singleton_obj_eq_top {G : C}
    (hG : (singleton (q.obj G)).triangEnvelope = ⊤) (N : ObjectProperty C) [N.IsTriangulated]
    [N.IsStableUnderRetracts] (hN : K ≤ N) (h : N G) (X : C) : N X := by
  obtain ⟨n, hn⟩ := (prop_triangEnvelope_iff _ _).1 (hG.ge (q.obj X) trivial)
  refine (triangEnvelope_le_iff _).2 ?_ _ (triangEnvelopeIter_le_triangEnvelope _ _ _
    (triangEnvelopeIter_of_triangEnvelopeIter_map (K := K) q G hn))
  rintro _ ⟨K₀⟩
  exact N.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit G K₀.obj) h (hN _ K₀.property)

end CategoryTheory.ObjectProperty
