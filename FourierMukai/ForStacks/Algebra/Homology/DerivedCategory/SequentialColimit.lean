/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.ConeHomology
public import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.SequentialUnions
public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.SequentialCone
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedColimits
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Bounded objects as sequential colimits

Let `P` be a property of objects of a Grothendieck abelian category `A`, for example coherence of
modules.  An object of `D(A)` in degrees `[a, b]` whose cohomology objects are unions of sequences
of subobjects in `P` is represented by the colimit of a sequence of complexes in the same degrees
whose cohomology lies in `P` and injects into that of the colimit, provided that the morphisms from
the shifts of the objects of `P` commute with such colimits.

The colimit of a sequence of complexes is the homotopy colimit of the sequence in `D(A)`
([Stacks, Tag 0949], `DerivedCategory.isHomotopyColimitWith_Q_obj_colimit`).

## Main definitions

* `DerivedCategory.IsSequentialColimit`: being represented by such a colimit.
* `DerivedCategory.HomCommutesWithSequentialColimits`: the condition on `P`.

## Main results

* `DerivedCategory.IsSequentialColimit.of_distTriang`: the cone of a morphism from a sequential
  union in degree `0` to a sequential colimit in degrees `≤ -2`.
* `DerivedCategory.isSequentialColimit_of_sequentialUnions`: the statement above.

## References

* [Stacks Project, Tag 0949](https://stacks.math.columbia.edu/tag/0949)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe w

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- An object `E` of the derived category is a **sequential colimit of objects with cohomology in
`P`** in degrees `[a, b]` if it is represented by the colimit of a sequence `L₀ ⟶ L₁ ⟶ ⋯` of
complexes whose cohomology lies in `P` and in degrees `[a, b]` and injects into that of the
colimit. -/
def IsSequentialColimit (P : ObjectProperty A) (a b : ℤ) (E : DerivedCategory A) : Prop :=
  ∃ (L : ℕ ⥤ CochainComplex A ℤ) (c : Cocone L) (_ : IsColimit c), Nonempty (Q.obj c.pt ≅ E) ∧
    ∀ s, (Q.obj (L.obj s)).IsGE a ∧ (Q.obj (L.obj s)).IsLE b ∧
      ∀ k, P ((homologyFunctor A k).obj (Q.obj (L.obj s))) ∧
        Mono ((homologyFunctor A k).map (Q.map (c.ι.app s)))

namespace IsSequentialColimit

variable {P : ObjectProperty A} {a b : ℤ} {E E' : DerivedCategory A}

/-- An object isomorphic to a sequential colimit of objects with cohomology in `P` in degrees
`[a, b]` is such a sequential colimit. -/
theorem of_iso (h : IsSequentialColimit P a b E) (e : E ≅ E') : IsSequentialColimit P a b E' := by
  obtain ⟨L, c, hc, ⟨e'⟩, H⟩ := h
  exact ⟨L, c, hc, ⟨e' ≪≫ e⟩, H⟩

/-- If `P` contains a zero object and is closed under isomorphisms, a zero object is a sequential
colimit of objects with cohomology in `P` in degrees `[a, b]`, for all `a` and `b`. -/
theorem of_isZero [P.ContainsZero] [P.IsClosedUnderIsomorphisms] (h : IsZero E) :
    IsSequentialColimit P a b E := by
  have h₀ : IsZero (Q.obj (0 : CochainComplex A ℤ)) := Q.map_isZero (isZero_zero _)
  refine ⟨(Functor.const ℕ).obj 0, ⟨0, 𝟙 _⟩, ?_, ⟨h₀.iso h⟩, fun s ↦ ⟨?_, ?_, fun k ↦ ⟨?_, ?_⟩⟩⟩
  · exact { desc := fun _ ↦ 0
            fac := fun _ _ ↦ (isZero_zero _).eq_of_src _ _
            uniq := fun _ _ _ ↦ (isZero_zero _).eq_of_src _ _ }
  · exact (isGE_iff _ _).2 fun i _ ↦ Functor.map_isZero _ h₀
  · exact (isLE_iff _ _).2 fun i _ ↦ Functor.map_isZero _ h₀
  · exact P.prop_of_isZero (Functor.map_isZero _ h₀)
  · exact ((homologyFunctor A k).map_isZero h₀).mono _

/-- If `E` is a sequential colimit of objects with cohomology in `P` in degrees `[a, b]`, and `P` is
closed under isomorphisms, then `E⟦m⟧` is one in degrees `[a - m, b - m]`. -/
theorem shift [P.IsClosedUnderIsomorphisms] (h : IsSequentialColimit P a b E) (m a' b' : ℤ)
    (ha : m + a' = a) (hb : m + b' = b) : IsSequentialColimit P a' b' (E⟦m⟧) := by
  obtain ⟨L, c, hc, ⟨e⟩, H⟩ := h
  let S := shiftFunctor (CochainComplex A ℤ) m
  let σ (k : ℤ) : S ⋙ Q ⋙ homologyFunctor A k ≅ Q ⋙ homologyFunctor A (m + k) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Q.commShiftIso m) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Q
        ((homologyFunctor A 0).shiftIso m k (m + k) rfl)
  refine ⟨L ⋙ S, S.mapCocone c, isColimitOfPreserves S hc,
    ⟨(Q.commShiftIso m).app c.pt ≪≫ (shiftFunctor _ m).mapIso e⟩, fun s ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := H s
  have := TStructure.t.isGE_shift (Q.obj (L.obj s)) a m a' ha
  have := TStructure.t.isLE_shift (Q.obj (L.obj s)) b m b' hb
  let e' : (Q.obj (L.obj s))⟦m⟧ ≅ Q.obj (S.obj (L.obj s)) := ((Q.commShiftIso m).app (L.obj s)).symm
  refine ⟨TStructure.t.isGE_of_iso e' a', TStructure.t.isLE_of_iso e' b', fun k ↦
      ⟨P.prop_of_iso ((σ k).app (L.obj s)).symm (h₃ (m + k)).1, ?_⟩⟩
  have := (h₃ (m + k)).2
  have h : (homologyFunctor A k).map (Q.map (S.map (c.ι.app s))) =
      (σ k).hom.app _ ≫ (homologyFunctor A (m + k)).map (Q.map (c.ι.app s)) ≫ (σ k).inv.app _ :=
    (NatIso.naturality_2 (σ k) (c.ι.app s)).symm
  change Mono ((homologyFunctor A k).map (Q.map (S.map (c.ι.app s))))
  rw [h]
  infer_instance

/-- The sequence and its colimit may be replaced by the chosen colimit. -/
theorem exists_colimit [HasColimitsOfShape ℕ A] (h : IsSequentialColimit P a b E) :
    ∃ (L : ℕ ⥤ CochainComplex A ℤ), Nonempty (Q.obj (colimit L) ≅ E) ∧
      ∀ s, (Q.obj (L.obj s)).IsGE a ∧ (Q.obj (L.obj s)).IsLE b ∧
        ∀ k, P ((homologyFunctor A k).obj (Q.obj (L.obj s))) ∧
          Mono ((homologyFunctor A k).map (Q.map (colimit.ι L s))) := by
  obtain ⟨L, c, hc, ⟨e⟩, H⟩ := h
  let i := (colimit.isColimit L).coconePointUniqueUpToIso hc
  refine ⟨L, ⟨Q.mapIso i ≪≫ e⟩, fun s ↦ ⟨(H s).1, (H s).2.1, fun k ↦ ⟨((H s).2.2 k).1, ?_⟩⟩⟩
  have := ((H s).2.2 k).2
  have h : colimit.ι L s ≫ i.hom = c.ι.app s :=
    (colimit.isColimit L).comp_coconePointUniqueUpToIso_hom hc s
  rw [← h, Functor.map_comp, Functor.map_comp] at this
  exact mono_of_mono ((homologyFunctor A k).map (Q.map (colimit.ι L s)))
    ((homologyFunctor A k).map (Q.map i.hom))

end IsSequentialColimit

variable [HasColimitsOfShape ℕ A]

/-- The morphisms from the shifts of the objects of `P` commute with the colimits of sequences of
complexes in a bounded range of degrees with cohomology in `P`: a morphism to the colimit factors
through the sequence, and a morphism to the sequence which vanishes in the colimit vanishes in the
sequence. -/
def HomCommutesWithSequentialColimits (P : ObjectProperty A) : Prop :=
  ∀ (K : ℕ ⥤ CochainComplex A ℤ) (a b : ℤ),
    (∀ r, (Q.obj (K.obj r)).IsGE a ∧ (Q.obj (K.obj r)).IsLE b ∧
      ∀ k, P ((homologyFunctor A k).obj (Q.obj (K.obj r)))) →
    ∀ (M : A), P M → ∀ (n : ℤ) (r : ℕ),
      (∀ z : Q.obj ((CochainComplex.singleFunctor A n).obj M) ⟶ Q.obj (colimit K),
        ∃ (r' : ℕ) (_ : r ≤ r')
          (w : Q.obj ((CochainComplex.singleFunctor A n).obj M) ⟶ Q.obj (K.obj r')),
            w ≫ Q.map (colimit.ι K r') = z) ∧
      ∀ w : Q.obj ((CochainComplex.singleFunctor A n).obj M) ⟶ Q.obj (K.obj r),
        w ≫ Q.map (colimit.ι K r) = 0 →
          ∃ (r' : ℕ) (h : r ≤ r'), w ≫ Q.map (K.map (homOfLE h)) = 0

omit [HasColimitsOfShape ℕ A] in
/-- The cohomology of an object placed in degree `n` lies in `P` if the object does. -/
theorem prop_homologyFunctor_single (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] {M : A} (hM : P M) (n k : ℤ) :
    P ((homologyFunctor A k).obj (Q.obj ((CochainComplex.singleFunctor A n).obj M))) := by
  refine P.prop_of_iso ((homologyFunctor A k).mapIso ((singleFunctorIsoCompQ A n).app M)) ?_
  rcases lt_trichotomy k n with hk | rfl | hk
  · exact P.prop_of_isZero (isZero_of_isGE _ n k hk)
  · exact P.prop_of_iso ((singleFunctorCompHomologyFunctorIso A k).app M).symm hM
  · exact P.prop_of_isZero (isZero_of_isLE _ n k hk)

omit [HasColimitsOfShape ℕ A] in
/-- A monomorphism, placed in degree `0`, is injective on cohomology. -/
theorem mono_homologyFunctor_map_single {M N : A} (f : M ⟶ N) [Mono f] (k : ℤ) :
    Mono ((homologyFunctor A k).map (Q.map ((CochainComplex.singleFunctor A 0).map f))) := by
  suffices Mono ((homologyFunctor A k).map ((singleFunctor A 0).map f)) by
    let σ := singleFunctorIsoCompQ A 0
    have h : Q.map ((CochainComplex.singleFunctor A 0).map f) =
        σ.inv.app M ≫ (singleFunctor A 0).map f ≫ σ.hom.app N := (NatIso.naturality_1 σ f).symm
    rw [h, Functor.map_comp, Functor.map_comp]
    infer_instance
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · exact (isZero_of_isGE _ 0 k hk).mono _
  · let σ := singleFunctorCompHomologyFunctorIso A 0
    have h : (homologyFunctor A 0).map ((singleFunctor A 0).map f) =
        σ.hom.app M ≫ f ≫ σ.inv.app N := (NatIso.naturality_2 σ f).symm
    rw [h]
    infer_instance
  · exact (isZero_of_isLE _ 0 k hk).mono _

/-- The colimit of a sequence of complexes with cohomology in degrees `≥ a` has cohomology in
degrees `≥ a`, if sequential colimits are exact. -/
theorem isGE_Q_obj_colimit [HasExactColimitsOfShape ℕ A] (K : ℕ ⥤ CochainComplex A ℤ) (a : ℤ)
    (h : ∀ r, (Q.obj (K.obj r)).IsGE a) : (Q.obj (colimit K)).IsGE a := by
  refine (isGE_iff _ _).2 fun k hk ↦ IsZero.of_iso ?_ ((homologyFunctorFactors A k).app (colimit K))
  let H := HomologicalComplex.homologyFunctor A (.up ℤ) k
  have := Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := A) (J := ℕ)
    (.up ℤ) k
  have hc := isColimitOfPreserves H (colimit.isColimit K)
  refine (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun r ↦ IsZero.eq_of_src ?_ _ _)
  exact (isZero_of_isGE _ a k hk).of_iso ((homologyFunctorFactors A k).app (K.obj r)).symm

variable [IsGrothendieckAbelian.{w} A] [HasExactColimitsOfShape ℕ A]

omit [HasColimitsOfShape ℕ A] [IsGrothendieckAbelian.{w} A] [HasExactColimitsOfShape ℕ A] in
/-- Let `T ⟶ T'` be a morphism of distinguished triangles whose first objects are in degrees `≥ 0`
and whose second objects are in degrees `≤ -2`, injective on the cohomology of the first two
objects.  If the first two objects of `T` have cohomology in `P` and in degrees `0` and `[a, -2]`,
then the third has cohomology in `P` and in degrees `[a, -1]`, and it injects into that of `T'`. -/
private theorem homology_obj₃_of_hom {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms] {a : ℤ}
    (ha : a ≤ -1) {T T' : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _)
    (hT' : T' ∈ distTriang _) (φ : T ⟶ T') (_ : T.obj₁.IsGE (-2 + 2))
    (_ : T.obj₁.IsLE (-2 + 2)) (_ : T.obj₂.IsGE a) (_ : T.obj₂.IsLE (-2))
    (_ : T'.obj₁.IsGE (-2 + 2)) (_ : T'.obj₂.IsLE (-2))
    (h₁ : ∀ k, P ((homologyFunctor A k).obj T.obj₁))
    (h₂ : ∀ k, P ((homologyFunctor A k).obj T.obj₂))
    (hφ₁ : ∀ k, Mono ((homologyFunctor A k).map φ.hom₁))
    (hφ₂ : ∀ k, Mono ((homologyFunctor A k).map φ.hom₂)) :
    T.obj₃.IsGE a ∧ T.obj₃.IsLE (-1) ∧
      ∀ k, P ((homologyFunctor A k).obj T.obj₃) ∧ Mono ((homologyFunctor A k).map φ.hom₃) :=
  ⟨isGE_obj₃ hT (n := -2) (by lia), isLE_obj₃ hT (n := -2), fun k ↦
    ⟨prop_homologyFunctor_obj₃ hT (n := -2) P h₁ h₂ k,
      mono_homologyFunctor_map_hom₃ hT hT' (n := -2) φ hφ₁ hφ₂ k⟩⟩

/-- The cone of a morphism from a sequential union of objects in `P`, in degree `0`, to a sequential
colimit in degrees `[a, -2]` is a sequential colimit in degrees `[a, -1]`. -/
theorem IsSequentialColimit.of_distTriang {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] (hP : HomCommutesWithSequentialColimits P) {M : A} (hM : P.sequentialUnions M)
    {F E : DerivedCategory A} [F.IsLE (-2)]
    {a : ℤ} (ha : a ≤ -1) (hF : IsSequentialColimit P a (-2) F)
    {θ : (singleFunctor A 0).obj M ⟶ F} {i : F ⟶ E} {δ : E ⟶ ((singleFunctor A 0).obj M)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk θ i δ ∈ distTriang _) : IsSequentialColimit P a (-1) E := by
  obtain ⟨S, ⟨eM⟩, hS⟩ := ObjectProperty.exists_colimit_of_sequentialUnions hM
  obtain ⟨K, ⟨eF⟩, hK⟩ := hF.exists_colimit
  have (s : ℕ) := (hS s).2.2
  let e₁ : Q.obj ((CochainComplex.singleFunctor A 0).obj (colimit S)) ≅ (singleFunctor A 0).obj M :=
    ((singleFunctorIsoCompQ A 0).app _).symm ≪≫ (singleFunctor A 0).mapIso eM
  have hK' (r : ℕ) : (Q.obj (K.obj r)).IsGE a ∧ (Q.obj (K.obj r)).IsLE (-2) ∧
      ∀ k, P ((homologyFunctor A k).obj (Q.obj (K.obj r))) :=
    ⟨(hK r).1, (hK r).2.1, fun k ↦ ((hK r).2.2 k).1⟩
  obtain ⟨r, hr, N, β, i, δ, i', δ', h₁, h₂, h₃, h₄, h₅⟩ := exists_sequence_distTriang_of_colimit
    K S (e₁.hom ≫ θ ≫ eF.inv)
    (fun n _ s r z ↦ (hP K a (-2) hK' _ (hS s).1 n r).1 z)
    (fun s r w ↦ (hP K a (-2) hK' _ (hS s).1 0 r).2 w)
  let e₃ := isoTriangleOfIso₁₂ _ _ h₂ hT e₁ eF (by simp)
  let φ (s : ℕ) : Triangle.mk (β s) (i s) (δ s) ⟶ Triangle.mk (e₁.hom ≫ θ ≫ eF.inv) i' δ' :=
    { hom₁ := Q.map ((CochainComplex.singleFunctor A 0).map (colimit.ι S s))
      hom₂ := Q.map (colimit.ι K (r s))
      hom₃ := Q.map (colimit.ι N s)
      comm₁ := h₃ s
      comm₂ := h₄ s
      comm₃ := h₅ s }
  have hge (X : A) : (Q.obj ((CochainComplex.singleFunctor A 0).obj X)).IsGE (-2 + 2) :=
    TStructure.t.isGE_of_iso ((singleFunctorIsoCompQ A 0).app X) 0
  have hle (X : A) : (Q.obj ((CochainComplex.singleFunctor A 0).obj X)).IsLE (-2 + 2) :=
    TStructure.t.isLE_of_iso ((singleFunctorIsoCompQ A 0).app X) 0
  refine ⟨N, colimit.cocone N, colimit.isColimit N, ⟨Triangle.π₃.mapIso e₃⟩, fun s ↦ ?_⟩
  have := (hS s).2.1
  exact homology_obj₃_of_hom ha (h₁ s) h₂ (φ s) (hge _) (hle _) (hK (r s)).1 (hK (r s)).2.1
    (hge _) (TStructure.t.isLE_of_iso eF.symm _) (prop_homologyFunctor_single P (hS s).1 0)
    (hK' (r s)).2.2 (mono_homologyFunctor_map_single (colimit.ι S s)) fun k ↦ ((hK (r s)).2.2 k).2

omit [HasColimitsOfShape ℕ A] [IsGrothendieckAbelian.{w} A] [HasExactColimitsOfShape ℕ A] in
private theorem sequentialUnions_homology_truncLT_obj {P : ObjectProperty A}
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] (E : DerivedCategory A)
    (hE : ∀ k, P.sequentialUnions ((homologyFunctor A k).obj E)) (k : ℤ) :
    P.sequentialUnions ((homologyFunctor A k).obj ((TStructure.t.truncLT 0).obj E)) := by
  have : ((TStructure.t.truncLT 0).obj E).IsLE (-1) := TStructure.t.isLE_truncLT_obj ..
  rcases lt_or_ge k 0 with hk | hk
  · have := isIso_homologyMap_truncLTι_app 0 k hk E
    exact P.sequentialUnions.prop_of_iso
      (asIso ((homologyFunctor A k).map ((TStructure.t.truncLTι 0).app E))).symm (hE k)
  · exact ObjectProperty.sequentialUnions_of_isZero (isZero_of_isLE _ (-1) k (by lia))

/-- Let `E` be in degrees `≤ 0` with `H⁰(E)` a sequential union of objects in `P`.  If
`(τ^{<0} E)[1]` is a sequential colimit in degrees `[a, -2]`, then `E[1]` is one in degrees
`[a, -1]`. -/
private theorem IsSequentialColimit.of_truncLT {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] (hP : HomCommutesWithSequentialColimits P) {E : DerivedCategory A} [E.IsLE 0]
    {a : ℤ} (ha : a ≤ -1) (hE : P.sequentialUnions ((homologyFunctor A 0).obj E))
    (hF : IsSequentialColimit P a (-2) (((TStructure.t.truncLT 0).obj E)⟦(1 : ℤ)⟧)) :
    IsSequentialColimit P a (-1) (E⟦(1 : ℤ)⟧) := by
  let X := (TStructure.t.truncGE 0).obj E
  have : X.IsLE 0 := inferInstanceAs (((TStructure.t.truncGE 0).obj E).IsLE 0)
  have : X.IsGE 0 := inferInstance
  have : ((TStructure.t.truncLT 0).obj E).IsLE (-1) := TStructure.t.isLE_truncLT_obj ..
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  have hM : P.sequentialUnions M := by
    have := isIso_homologyMap_truncGEπ_app 0 0 le_rfl E
    exact P.sequentialUnions.prop_of_iso
      (asIso ((homologyFunctor A 0).map ((TStructure.t.truncGEπ 0).app E)) ≪≫
        (homologyFunctor A 0).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso A 0).app M) hE
  have := TStructure.t.isLE_shift ((TStructure.t.truncLT 0).obj E) (-1) 1 (-2)
  let e₁ : X⟦(1 : ℤ)⟧ ≅ ((singleFunctor A 0).obj M)⟦(1 : ℤ)⟧ := (shiftFunctor _ (1 : ℤ)).mapIso e
  let π : E⟦(1 : ℤ)⟧ ⟶ X⟦(1 : ℤ)⟧ := -(((TStructure.t.truncGEπ 0).app E)⟦(1 : ℤ)⟧')
  have hT := rot_of_distTriang _ (rot_of_distTriang _
    (TStructure.t.triangleLTGE_distinguished 0 E))
  exact IsSequentialColimit.of_distTriang hP hM (E := E⟦(1 : ℤ)⟧) ha hF
    (θ := e.inv ≫ (TStructure.t.truncGEδLT 0).app E)
    (i := -(((TStructure.t.truncLTι 0).app E)⟦(1 : ℤ)⟧'))
    (δ := π ≫ e₁.hom)
    (isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.assoc _ _ _).trans ((congrArg (π ≫ ·) e₁.hom_inv_id).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))))

/-- **Bounded objects as sequential colimits.**  Let `P` be a property of objects of a Grothendieck
abelian category such that the morphisms from the shifts of its objects commute with sequential
colimits.  An object with cohomology in degrees `[a, b]`, each a sequential union of objects in `P`,
is a sequential colimit of objects with cohomology in `P` in degrees `[a, b]`. -/
theorem isSequentialColimit_of_sequentialUnions {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] (hP : HomCommutesWithSequentialColimits P) (E : DerivedCategory A) (a b : ℤ)
    [E.IsGE a] [E.IsLE b] (hE : ∀ k, P.sequentialUnions ((homologyFunctor A k).obj E)) :
    IsSequentialColimit P a b E := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b + 1 - a ≤ n := ⟨(b + 1 - a).toNat, Int.self_le_toNat _⟩
  induction n generalizing E a b with
  | zero =>
    exact .of_isZero (TStructure.t.isZero E b a (by lia))
  | succ n ih =>
    rcases lt_or_ge b a with hab | hab
    · exact .of_isZero (TStructure.t.isZero E b a hab)
    -- shift the top degree to `0`
    let E' := E⟦b⟧
    have : E'.IsGE (a - b) := TStructure.t.isGE_shift E a b (a - b)
    have : E'.IsLE 0 := TStructure.t.isLE_shift E b b 0
    have hE' (k : ℤ) : P.sequentialUnions ((homologyFunctor A k).obj E') :=
      P.sequentialUnions.prop_of_iso
        (((homologyFunctor A 0).shiftIso b k (b + k) rfl).app E).symm (hE (b + k))
    let F := (TStructure.t.truncLT 0).obj E'
    have : F.IsLE (-1) := TStructure.t.isLE_truncLT_obj ..
    have : F.IsGE (a - b) := inferInstanceAs (((TStructure.t.truncLT 0).obj E').IsGE (a - b))
    have hF : IsSequentialColimit P (a - b - 1) (-2) (F⟦(1 : ℤ)⟧) :=
      (ih F (a - b) (-1) (sequentialUnions_homology_truncLT_obj E' hE') (by lia)).shift 1 _ _
        (by lia) (by lia)
    have h := IsSequentialColimit.of_truncLT hP (by lia) (hE' 0) hF
    refine (h.shift (-1 - b) a b (by lia) (by lia)).of_iso ?_
    exact (shiftFunctor _ (-1 - b)).mapIso
      ((shiftFunctorAdd' (DerivedCategory A) b 1 (b + 1) rfl).symm.app E) ≪≫
        (shiftFunctorCompIsoId (DerivedCategory A) (b + 1) (-1 - b) (by lia)).app E

/-- The derived category of a Grothendieck abelian category has countable direct sums. -/
theorem hasCountableCoproducts : HasCountableCoproducts (DerivedCategory A) :=
  have h : HasCountableCoproducts A := inferInstance
  have : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteProducts
  have := CountableAB4.of_countableAB5 A
  derivedCategory_hasCountableCoproducts A ⟨h, fun _ _ ↦ ⟨inferInstance, inferInstance⟩⟩

omit [IsGrothendieckAbelian.{w} A] in
/-- A sequential colimit of objects with cohomology in `P` is the homotopy colimit of a sequence of
such objects, whose cohomology injects into its cohomology ([Stacks, Tag 0949]). -/
theorem IsSequentialColimit.exists_isHomotopyColimitWith
    [HasColimitsOfShape (Discrete ℕ) (DerivedCategory A)] {P : ObjectProperty A} {a b : ℤ}
    {E : DerivedCategory A} (h : IsSequentialColimit P a b E) :
    ∃ (L : ℕ ⥤ CochainComplex A ℤ) (c : ∀ s, Q.obj (L.obj s) ⟶ E),
      IsHomotopyColimitWith (L ⋙ Q) E c ∧
        ∀ s, (Q.obj (L.obj s)).IsGE a ∧ (Q.obj (L.obj s)).IsLE b ∧
          ∀ k, P ((homologyFunctor A k).obj (Q.obj (L.obj s))) ∧
            Mono ((homologyFunctor A k).map (c s)) := by
  obtain ⟨L, ⟨e⟩, H⟩ := h.exists_colimit
  refine ⟨L, fun s ↦ Q.map (colimit.ι L s) ≫ e.hom,
    (isHomotopyColimitWith_Q_obj_colimit L).of_iso e,
    fun s ↦ ⟨(H s).1, (H s).2.1, fun k ↦ ⟨((H s).2.2 k).1, ?_⟩⟩⟩
  have := ((H s).2.2 k).2
  rw [Functor.map_comp]
  infer_instance

end DerivedCategory
