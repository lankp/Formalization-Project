/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Preliminaries.Categories.ObjectProperty.RetractDense
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.Pretriangulated
public import TriangulatedCategories.WeakApproximability.Basic
public import TriangulatedCategories.WeakApproximability.Closure
public import TriangulatedCategories.WeakApproximability.Octahedron
public import TriangulatedCategories.WeakApproximability.PLift
public import TriangulatedCategories.WeakApproximability.Shift

/-!
# Closure properties of the class of `P`-liftable objects

For a functor `iStar : D ⥤ DZ` and a class `P` of objects of `D`, a `P`-lift (`PLift`) of
`f' : E' ⟶ iStar.obj Y` consists of `q : E ⟶ Y` with `E ∈ P` and
`θ : iStar.obj E ≅ E'` such that `iStar.map q = θ.hom ≫ f'`.  The *liftable class*
(`liftableClass`) consists of the objects `E'` all of whose morphisms to `iStar.obj Y`, for `Y` in a
class `K`, have a `P`-lift.  This file proves that it is strictly full and closed under coproducts
and extensions, and that it contains `Coprod((i^*G)[-A,A+1])` as soon as it contains the shifts of
`i^*G` in this range.  These are the parts of [LP26, Proposition 4.8], which is
`GluingSetup.liftableClass_closure` in
`library/TriangulatedCategories/WeakApproximability/GluingConverse.lean`.  The coproducts are
indexed by any universe `w`, in the last inclusion by the Hom universe of `DZ`; `iStar` is assumed
to preserve them and `P` to be closed under them.  The extension theorem is stated for an arbitrary
target class `K`, with the closure and positive-shift properties of an aisle as explicit hypotheses.

## Main definitions

* `DCAG.WeakApproximability.swindleHom`: Forward map in the `ULift ℕ`-indexed Eilenberg
  swindle.
* `DCAG.WeakApproximability.swindleInv`: Inverse map in the `ULift ℕ`-indexed Eilenberg
  swindle.
* `DCAG.WeakApproximability.swindleIso`: The countable-coproduct form of the Eilenberg
  swindle for a binary biproduct `X ⊞ X'`, indexed by `ULift ℕ` in any universe.

## Main results

* `DCAG.WeakApproximability.envelope_le_coprod_shiftInterval_succ`: every
  direct summand of an object of `Coprod(H[a,b])` belongs to `Coprod(H[a,b+1])`.
* `DCAG.WeakApproximability.coprod_shiftInterval_le_liftableClass`: under the closure hypotheses
  above, a class of liftable objects that contains the shifts `(i^*G)[n]`, `-A-1 ≤ n ≤ A`, contains
  `Coprod((i^*G)[-A,A+1])`.

## References

* [LP26, Lemma 3.1 (5), Proposition 4.8]
-/

@[expose] public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w vZ uZ vD uD

noncomputable section

section BasicClosure

variable {DZ : Type uZ} {D : Type uD} [Category.{vZ} DZ] [Category.{vD} D]
  (iStar : D ⥤ DZ) (P : ObjectProperty D) (K : ObjectProperty D)

/-- The liftable class is strictly full. -/
theorem liftableClass_strictFull :
    (liftableClass iStar P K).IsClosedUnderIsomorphisms where
  of_iso e hE := by
    refine liftableClass_iff.mpr fun {Y} hY f' ↦ ?_
    obtain ⟨L⟩ := liftableClass_iff.mp hE hY (e.hom ≫ f')
    exact e.inv_hom_id_assoc f' ▸ ⟨L.transportDomain e⟩

/-- Coproducts of lifts assemble into a lift of the coproduct map. -/
theorem liftableClass_of_sigma [HasCoproducts.{w} DZ] [HasCoproducts.{w} D]
    [∀ (J : Type w), PreservesColimitsOfShape (Discrete J) iStar]
    [∀ (J : Type w), P.IsClosedUnderColimitsOfShape (Discrete J)]
    {ι : Type w} (E' : ι → DZ)
    (hE : ∀ j, liftableClass iStar P K (E' j)) :
    liftableClass iStar P K (∐ E') := by
  refine liftableClass_iff.mpr fun {Y} hY f' ↦ ?_
  let L (j : ι) : PLift iStar P (Sigma.ι E' j ≫ f') := (liftableClass_iff.mp (hE j) hY _).some
  let E : ι → D := fun j ↦ (L j).source
  let q : (∐ E) ⟶ Y := Sigma.desc fun j ↦ (L j).q
  let θ : iStar.obj (∐ E) ≅ ∐ E' :=
    PreservesCoproduct.iso iStar E ≪≫ Sigma.mapIso (fun j ↦ (L j).θ)
  have hP : P (∐ E) := P.prop_colimit (Discrete.functor E) (fun j ↦ (L j.as).source_mem)
  refine ⟨{ source := ∐ E, source_mem := hP, q := q, θ := θ, comm := ?_ }⟩
  let hc := isColimitOfHasCoproductOfPreservesColimit iStar E
  apply hc.hom_ext
  rintro ⟨j⟩
  change iStar.map (Sigma.ι E j) ≫ iStar.map q =
    iStar.map (Sigma.ι E j) ≫ θ.hom ≫ f'
  rw [← iStar.map_comp]
  have hq : Sigma.ι E j ≫ q = (L j).q := by simp [q]
  rw [hq, (L j).comm]
  simp only [θ, Iso.trans_hom, Category.assoc]
  have hpreserved : iStar.map (Sigma.ι E j) ≫ (PreservesCoproduct.iso iStar E).hom =
      Sigma.ι (fun j ↦ iStar.obj (E j)) j :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (isColimitOfHasCoproductOfPreservesColimit iStar E) (colimit.isColimit _) ⟨j⟩
  simp only [← Category.assoc, hpreserved, Sigma.ι_mapIso_hom]

/-- The liftable class has the coproduct closure required by `Coprod.le`. -/
theorem liftableClass_coproducts [HasCoproducts.{w} DZ] [HasCoproducts.{w} D]
    [∀ (J : Type w), PreservesColimitsOfShape (Discrete J) iStar]
    [∀ (J : Type w), P.IsClosedUnderColimitsOfShape (Discrete J)]
    (J : Type w) :
    (liftableClass iStar P K).IsClosedUnderColimitsOfShape (Discrete J) := by
  let := liftableClass_strictFull iStar P K
  constructor
  rintro X ⟨hX⟩
  have h : liftableClass iStar P K (∐ fun j : J ↦ hX.diag.obj ⟨j⟩) :=
    liftableClass_of_sigma iStar P K (fun j : J ↦ hX.diag.obj ⟨j⟩)
      (fun j ↦ hX.prop_diag_obj ⟨j⟩)
  let e₁ : (∐ fun j : J ↦ hX.diag.obj ⟨j⟩) ≅ colimit hX.diag :=
    (HasColimit.isoOfNatIso (F := hX.diag) Discrete.natIsoFunctor).symm
  let e₂ : colimit hX.diag ≅ X :=
    (hX.isColimit.coconePointUniqueUpToIso (colimit.isColimit _)).symm
  rwa [← (liftableClass iStar P K).prop_iff_of_iso (e₁.trans e₂)]

end BasicClosure

section TriangleHelpers

variable {C : Type uD} [Category.{vD} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The first object of a distinguished triangle may be replaced by an isomorphic one: if
`T.mor₁ = e ≫ f` for an isomorphism `e : T.obj₁ ≅ X`, then `f` and `T.mor₂` are the first two
morphisms of a distinguished triangle. -/
theorem exists_distinguished_triangle_same_mor₂ (T : Triangle C) (hT : T ∈ distTriang C)
    {X : C} (e : T.obj₁ ≅ X) (f : X ⟶ T.obj₂) (comm : T.mor₁ = e.hom ≫ f) :
    ∃ w : T.obj₃ ⟶ X⟦(1 : ℤ)⟧, Triangle.mk f T.mor₂ w ∈ distTriang C :=
  ⟨T.mor₃ ≫ e.hom⟦(1 : ℤ)⟧', isomorphic_distinguished T hT _
    (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) (by simp [comm]) (by simp)
      (by simp [← Functor.map_comp]))⟩

/-- Let `T = (u, v, w)` and `S = (q, r, s)` be distinguished triangles, `θ : S.obj₁ ≅ T.obj₁` and
`f : T.obj₂ ⟶ S.obj₂` with `q = θ ≫ u ≫ f`.  Then there are a distinguished triangle `(f, p, z)` and
a distinguished triangle from the cone of `u` to the cone of `q` to the cone `R` of `f`, whose
second morphism `m₃` satisfies `r ≫ m₃ = p`. -/
theorem exists_distTriang_cones_comp_of_iso [IsTriangulated C] {T S : Triangle C}
    (hT : T ∈ distTriang C) (hS : S ∈ distTriang C) (θ : S.obj₁ ≅ T.obj₁) (f : T.obj₂ ⟶ S.obj₂)
    (comm : S.mor₁ = θ.hom ≫ T.mor₁ ≫ f) :
    ∃ (R : C) (p : S.obj₂ ⟶ R) (z : R ⟶ T.obj₂⟦(1 : ℤ)⟧) (m₁ : T.obj₃ ⟶ S.obj₃)
      (m₃ : S.obj₃ ⟶ R) (m : R ⟶ T.obj₃⟦(1 : ℤ)⟧), Triangle.mk f p z ∈ distTriang C ∧
      Triangle.mk m₁ m₃ m ∈ distTriang C ∧ S.mor₂ ≫ m₃ = p := by
  obtain ⟨w, hB⟩ := exists_distinguished_triangle_same_mor₂ S hS θ (T.mor₁ ≫ f) comm
  obtain ⟨R, p, z, hR⟩ := distinguished_cocone_triangle f
  let o := Triangulated.someOctahedron (rfl : T.mor₁ ≫ f = T.mor₁ ≫ f) hT hR hB
  exact ⟨R, p, z, o.m₁, o.m₃, _, hR, o.mem, o.comm₃⟩

end TriangleHelpers

section ExtensionClosure

variable {DZ : Type uZ} {D : Type uD} [Category.{vZ} DZ] [Category.{vD} D]
  [HasZeroObject DZ] [HasZeroObject D] [HasShift DZ ℤ] [HasShift D ℤ]
  [Preadditive DZ] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [IsTriangulated DZ] [IsTriangulated D]
  (iStar : D ⥤ DZ) [iStar.CommShift ℤ] [iStar.IsTriangulated]
  (P K : ObjectProperty D)

/-- The liftable class is closed under extensions, if `P` and `K` are, `P ≤ K` and `K` is stable
under `⟦1⟧`.  In the application `K` is an aisle and `P` the intersection of an envelope with this
aisle (`GluingSetup.P`). -/
theorem liftableClass_extensions [P.IsClosedUnderIsomorphisms]
    [K.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    [K.IsTriangulatedClosed₂] (hPK : P ≤ K)
    (hKshift : ∀ {X : D}, K X → K (X⟦(1 : ℤ)⟧)) :
    (liftableClass iStar P K).IsTriangulatedClosed₂ := by
  let := liftableClass_strictFull iStar P K
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro T hT hE₁ hE₂
  refine liftableClass_iff.mpr fun {Y} hY f' ↦ ?_
  obtain ⟨L₁⟩ := liftableClass_iff.mp hE₁ hY (T.mor₁ ≫ f')
  obtain ⟨Y₁, r₁, s₁, hT₁⟩ := distinguished_cocone_triangle L₁.q
  have hY₁ : K Y₁ := K.ext_of_isTriangulatedClosed₂ (Triangle.mk L₁.q r₁ s₁).rotate
    (rot_of_distTriang _ hT₁) hY (hKshift (hPK _ L₁.source_mem))
  obtain ⟨R, p', z', m₁, m₃, m, hTR, hm, (ho : iStar.map r₁ ≫ m₃ = p')⟩ :=
    exists_distTriang_cones_comp_of_iso hT (iStar.map_distinguished _ hT₁) L₁.θ f' L₁.comm
  obtain ⟨L₂⟩ := liftableClass_iff.mp hE₂ hY₁ m₁
  obtain ⟨Y₂, r₂, s₂, hT₂⟩ := distinguished_cocone_triangle L₂.q
  let χ := isoTriangleOfIso₁₂ _ _ (iStar.map_distinguished _ hT₂) hm L₂.θ (Iso.refl _)
    ((Category.comp_id _).trans L₂.comm)
  have hχ : iStar.map r₂ ≫ χ.hom.hom₃ = m₃ := χ.hom.comm₂.trans (Category.id_comp _)
  obtain ⟨E, q, t, hTq⟩ := distinguished_cocone_triangle₁ (r₁ ≫ r₂)
  obtain ⟨u, v, huv⟩ := exists_distTriang_cocones_comp r₁ r₂ L₁.q s₁ L₂.q s₂ q t hT₁ hT₂ hTq
  have hmid : iStar.map (r₁ ≫ r₂) ≫ χ.hom.hom₃ = p' := by
    rw [iStar.map_comp, Category.assoc, hχ, ho]
  obtain ⟨θ, hθ⟩ := exists_iso_obj₁_of_iso (iStar.map_distinguished _ hTq) hTR (Iso.refl _)
    (Triangle.π₃.mapIso χ) (hmid.trans (Category.id_comp _).symm)
  exact ⟨{ source := E
           source_mem := P.ext_of_isTriangulatedClosed₂ _ huv L₁.source_mem L₂.source_mem
           q := q
           θ := θ
           comm := (Category.comp_id _).symm.trans hθ }⟩

end ExtensionClosure

section DirectSummands

variable {C : Type uD} [Category.{vD} C]

section Swindle

variable [HasZeroObject C] [Preadditive C] [HasBinaryBiproducts C]

/-- Forward map in the `ULift ℕ`-indexed Eilenberg swindle. -/
noncomputable def swindleHom (X X' : C)
    [HasCoproduct (fun _ : ULift.{w} ℕ ↦ X ⊞ X')] :
    X ⊞ (∐ fun _ : ULift.{w} ℕ ↦ X ⊞ X') ⟶ (∐ fun _ : ULift.{w} ℕ ↦ X ⊞ X') :=
  biprod.desc
    (biprod.inl ≫ Sigma.ι (fun _ : ULift.{w} ℕ ↦ X ⊞ X') (ULift.up 0))
    (Sigma.desc fun n ↦ biprod.desc
      (biprod.inl ≫ Sigma.ι (fun _ : ULift.{w} ℕ ↦ X ⊞ X') (ULift.up (n.down + 1)))
      (biprod.inr ≫ Sigma.ι (fun _ : ULift.{w} ℕ ↦ X ⊞ X') n))

/-- Inverse map in the `ULift ℕ`-indexed Eilenberg swindle. -/
noncomputable def swindleInv (X X' : C)
    [HasCoproduct (fun _ : ULift.{w} ℕ ↦ X ⊞ X')] :
    (∐ fun _ : ULift.{w} ℕ ↦ X ⊞ X') ⟶ X ⊞ (∐ fun _ : ULift.{w} ℕ ↦ X ⊞ X') :=
  Sigma.desc fun n ↦ biprod.desc
    (Nat.casesOn n.down biprod.inl (fun k ↦
      biprod.inl ≫ Sigma.ι (fun _ : ULift.{w} ℕ ↦ X ⊞ X') (ULift.up k) ≫ biprod.inr))
    (biprod.inr ≫ Sigma.ι (fun _ : ULift.{w} ℕ ↦ X ⊞ X') n ≫ biprod.inr)

omit [HasZeroObject C] in
/-- The forward map `X ⊞ ∐ (X ⊞ X') ⟶ ∐ (X ⊞ X')` of the Eilenberg swindle followed by the map back
is the identity. -/
lemma swindleHom_swindleInv (X X' : C)
    [HasCoproduct (fun _ : ULift.{w} ℕ ↦ X ⊞ X')] :
    swindleHom X X' ≫ swindleInv X X' = 𝟙 _ := by
  apply biprod.hom_ext'
  · simp [swindleHom, swindleInv]
  · apply Sigma.hom_ext
    rintro ⟨n⟩
    apply biprod.hom_ext'
    · cases n with
      | zero => simp [swindleHom, swindleInv]
      | succ n => simp [swindleHom, swindleInv]
    · simp [swindleHom, swindleInv]

omit [HasZeroObject C] in
/-- The map `∐ (X ⊞ X') ⟶ X ⊞ ∐ (X ⊞ X')` of the Eilenberg swindle followed by the forward map is
the identity. -/
lemma swindleInv_swindleHom (X X' : C)
    [HasCoproduct (fun _ : ULift.{w} ℕ ↦ X ⊞ X')] :
    swindleInv X X' ≫ swindleHom X X' = 𝟙 _ := by
  apply Sigma.hom_ext
  rintro ⟨n⟩
  apply biprod.hom_ext'
  · cases n with
    | zero => simp [swindleHom, swindleInv]
    | succ n => simp [swindleHom, swindleInv]
  · simp [swindleHom, swindleInv]

/-- The countable-coproduct form of the Eilenberg swindle for a binary
biproduct `X ⊞ X'`, indexed by `ULift ℕ` in any universe. -/
noncomputable def swindleIso (X X' : C)
    [HasCoproduct (fun _ : ULift.{w} ℕ ↦ X ⊞ X')] :
    X ⊞ (∐ fun _ : ULift.{w} ℕ ↦ X ⊞ X') ≅ (∐ fun _ : ULift.{w} ℕ ↦ X ⊞ X') where
  hom := swindleHom X X'
  inv := swindleInv X X'
  hom_inv_id := swindleHom_swindleInv X X'
  inv_hom_id := swindleInv_swindleHom X X'

end Swindle

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(5)** (`lem:closures5`): every direct summand of an
object of `Coprod(H[a,b])` belongs to `Coprod(H[a,b+1])`.  The swindle is
indexed by `ULift ℕ : Type v`, so it uses exactly the small coproducts in the
definition of `Coprod`.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […]
$\operatorname{smd}(\operatorname{Coprod}(H[a,b])) \subseteq \operatorname{Coprod}(H[a,b+1])$. -/
@[paper LP26 "lem:closures5"]
theorem envelope_le_coprod_shiftInterval_succ [HasCoproducts.{vD} C] (H : C) (a b : ℤ) :
    envelope.{vD} H a b ≤ Coprod.{vD} (shiftInterval H a (b + 1)) := by
  intro X hX
  obtain ⟨Y, hY, ⟨r⟩⟩ := envelope_iff.mp hX
  obtain ⟨X', ⟨e⟩⟩ := r.exists_biprod_iso
  have hY' : Coprod.{vD} (shiftInterval H a b) (X ⊞ X') := .of_isoClosure e hY
  let Z : C := ∐ fun _ : ULift.{vD} ℕ ↦ X ⊞ X'
  have hZ : Coprod.{vD} (shiftInterval H a b) Z :=
    Coprod.of_sigma (fun _ : ULift.{vD} ℕ ↦ X ⊞ X') (fun _ ↦ hY')
  have hZ_target : Coprod.{vD} (shiftInterval H a (b + 1)) Z :=
    Coprod.monotone (shiftInterval_mono H le_rfl (by lia)) Z hZ
  have hZ_shifted₀ : Coprod.{vD} (shiftInterval H (a + 1) (b + 1)) (Z⟦(-1 : ℤ)⟧) := by
    have h := map_shift_coprod (shiftInterval H a b) (-1 : ℤ) hZ
    rw [shiftImage_shiftInterval] at h
    simpa only [sub_neg_eq_add, zero_add] using h
  have hZ_shifted : Coprod.{vD} (shiftInterval H a (b + 1)) (Z⟦(-1 : ℤ)⟧) :=
    Coprod.monotone (shiftInterval_mono H (by lia) (by lia)) _ hZ_shifted₀
  exact Coprod.of_extension _
    (inv_rot_of_distTriang _ (distinguished_of_biprod_iso (swindleIso X X'))) hZ_shifted hZ_target

end DirectSummands

section Inclusion

variable {DZ : Type uZ} {D : Type uD} [Category.{vZ} DZ] [Category.{vD} D]
  [HasZeroObject DZ] [HasZeroObject D] [HasShift DZ ℤ] [HasShift D ℤ]
  [Preadditive DZ] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [IsTriangulated DZ] [IsTriangulated D]
  (iStar : D ⥤ DZ) [iStar.CommShift ℤ] [iStar.IsTriangulated]
  (P K : ObjectProperty D) [P.IsClosedUnderIsomorphisms]
  [K.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
  [K.IsTriangulatedClosed₂]
  [HasCoproducts.{vZ} DZ] [HasCoproducts.{vZ} D]
  [∀ (J : Type vZ), PreservesColimitsOfShape (Discrete J) iStar]
  [∀ (J : Type vZ), P.IsClosedUnderColimitsOfShape (Discrete J)]

/-- The closure of the shifts of `i^*G` in the liftable class.  Let `P ≤ K` be classes closed under
isomorphisms and extensions, `P` under coproducts and `K` under `⟦1⟧`, and let `iStar` preserve
coproducts.  If the class of liftable objects contains `(i^*G)[n]` for `-A-1 ≤ n ≤ A`, it contains
`Coprod((i^*G)[-A,A+1])`. -/
theorem coprod_shiftInterval_le_liftableClass (G : D) (A : ℤ)
    (hPK : P ≤ K) (hKshift : ∀ {X : D}, K X → K (X⟦(1 : ℤ)⟧))
    (hshift : ∀ n : ℤ, -A - 1 ≤ n → n ≤ A →
      liftableClass iStar P K ((iStar.obj G)⟦n⟧)) :
    Coprod.{vZ} (shiftInterval (iStar.obj G) (-A) (A + 1)) ≤ liftableClass iStar P K := by
  let : (liftableClass iStar P K).IsClosedUnderIsomorphisms :=
    liftableClass_strictFull iStar P K
  let : (liftableClass iStar P K).IsTriangulatedClosed₂ :=
    liftableClass_extensions iStar P K hPK hKshift
  let (J : Type vZ) : (liftableClass iStar P K).IsClosedUnderColimitsOfShape (Discrete J) :=
    liftableClass_coproducts iStar P K J
  apply Coprod.le
  intro X hX
  obtain ⟨k, hk_lower, hk_upper, ⟨e⟩⟩ := shiftInterval_iff.mp hX
  rw [(liftableClass iStar P K).prop_iff_of_iso e]
  exact hshift (-k) (by lia) (by lia)

end Inclusion

end
end DCAG.WeakApproximability
