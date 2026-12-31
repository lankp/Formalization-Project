/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/OperationsOnFullSubcategories.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.ZeroRetract

/-!
# Operations on full subcategories of a triangulated category

A full subcategory is a property of objects. For properties `P` and `Q` of the objects of a
triangulated category, `P ⋆ Q` consists of the objects `X` with a distinguished triangle
`A ⟶ X ⟶ B ⟶ A⟦1⟧` with `A` in `P` and `B` in `Q`. The closure of `P` under finite direct sums is
`add(P)`, and `smd(P)` is the closure under direct summands.

## Main definitions

* `smd`, `add`, `starOp`: the three operations for sets of objects.

## Main results

* `retractClosure_extensionProductIter_isClosedUnderBinaryProducts_and_add`, in the namespace
  `CategoryTheory.ObjectProperty`: the subcategories `smd(P^{⋆ n})` are strictly full, closed under
  direct sums and direct summands, and additive in `n`.
* `DerivedCategory.prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X`: an
  object of the derived category with cohomology in `smd(add(E))` in the degrees `[a, b]` and zero
  elsewhere lies in `smd(add(E[a, b])^{⋆ (b - a + 1)})`, and so does a complex with such terms.
* `CategoryTheory.Functor.isZero_obj_shift_of_retractClosure_extensionProductIter`: if the values of
  a homological functor on `E` are zero outside the degrees `[a, b]`, then its values on
  `smd(add(E[c, d])^{⋆ n})` are zero outside `[a + c, b + d]`.

## Implementation notes

For properties of objects, `smd`, `add`, `⋆` and `P^{⋆ (n + 1)}` are `retractClosure`,
`binaryProductsClosure`, `extensionProduct` and `extensionProductIter n` in the namespace
`CategoryTheory.ObjectProperty`. Direct sums are binary products. A zero object is not demanded,
since `P` can be empty.

The bound `[a + c, b + d]` does not depend on `n`. The bound `[-m + na, m + nb]` of [Stacks, Tag
0FX8] contains it only for `a ≤ 0 ≤ b`; for `a > 0` that bound is not correct.

## References

* [Stacks Project, Tag 0FX0](https://stacks.math.columbia.edu/tag/0FX0)
* [Stacks Project, Tag 0FX3](https://stacks.math.columbia.edu/tag/0FX3)
* [Stacks Project, Tag 0FX4](https://stacks.math.columbia.edu/tag/0FX4)
* [Stacks Project, Tag 0FX7](https://stacks.math.columbia.edu/tag/0FX7)
* [Stacks Project, Tag 0FX8](https://stacks.math.columbia.edu/tag/0FX8)
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

section

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The product of a family of two objects is their binary product. -/
private noncomputable def _root_.CategoryTheory.Limits.piWalkingPairIsoProd
    (f : WalkingPair → C) : ∏ᶜ f ≅ f .left ⨯ f .right :=
  HasLimit.isoOfNatIso (diagramIsoPair (Discrete.functor f))

/-- A property of objects is closed under binary products if it is closed under isomorphisms and
holds for `X ⨯ Y` whenever it holds for `X` and `Y`. -/
lemma isClosedUnderBinaryProducts_of_prop_prod (Q : ObjectProperty C)
    [Q.IsClosedUnderIsomorphisms] (h : ∀ ⦃X Y : C⦄, Q X → Q Y → Q (X ⨯ Y)) :
    Q.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact Q.prop_of_iso (IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
      (h (p.prop_diag_obj ⟨WalkingPair.left⟩) (p.prop_diag_obj ⟨WalkingPair.right⟩))

/-- If `A` is a retract of `A'` and `B` a retract of `B'`, then `A ⨯ B` is a retract of
`A' ⨯ B'`. -/
private noncomputable def _root_.CategoryTheory.Retract.prod {A A' B B' : C}
    (r : Retract A A') (r' : Retract B B') : Retract (A ⨯ B) (A' ⨯ B') where
  i := Limits.prod.map r.i r'.i
  r := Limits.prod.map r.r r'.r
  retract := by rw [Limits.prod.map_map, r.retract, r'.retract, Limits.prod.map_id_id]

/-- If `Q` is closed under direct sums, then so is `smd(Q)`. This implies part (2) of [Stacks, Tag
0FX3]. -/
lemma isClosedUnderBinaryProducts_retractClosure (Q : ObjectProperty C)
    [Q.IsClosedUnderBinaryProducts] : Q.retractClosure.IsClosedUnderBinaryProducts := by
  refine isClosedUnderBinaryProducts_of_prop_prod _ ?_
  rintro X Y ⟨X', hX', ⟨rX⟩⟩ ⟨Y', hY', ⟨rY⟩⟩
  exact ⟨X' ⨯ Y', Q.prop_prod _ _ hX' hY', ⟨rX.prod rY⟩⟩

/-- If `P` and `Q` are closed under direct sums, then so is `P ⋆ Q`. This implies part (1) of
[Stacks, Tag 0FX3]. -/
lemma isClosedUnderBinaryProducts_extensionProduct (P Q : ObjectProperty C)
    [P.IsClosedUnderBinaryProducts] [Q.IsClosedUnderBinaryProducts] :
    (extensionProduct P Q).IsClosedUnderBinaryProducts := by
  refine isClosedUnderBinaryProducts_of_prop_prod _ ?_
  rintro X Y ⟨A, B, f, g, h, hT, hA, hB⟩ ⟨A', B', f', g', h', hT', hA', hB'⟩
  let F : WalkingPair → Triangle C :=
    fun j ↦ j.casesOn (Triangle.mk f g h) (Triangle.mk f' g' h')
  refine (extensionProduct P Q).prop_of_iso (piWalkingPairIsoProd (fun j ↦ (F j).obj₂))
    ⟨_, _, (productTriangle F).mor₁, (productTriangle F).mor₂, (productTriangle F).mor₃,
      productTriangle_distinguished F ?_, P.prop_pi _ ?_, Q.prop_pi _ ?_⟩ <;>
  rintro (_ | _) <;> assumption

/-- If `P` is closed under direct sums, then so are its iterated extension products. -/
private lemma isClosedUnderBinaryProducts_extensionProductIter (P : ObjectProperty C)
    [P.IsClosedUnderBinaryProducts] (n : ℕ) :
    (P.extensionProductIter n).IsClosedUnderBinaryProducts := by
  induction n with
  | zero => rw [extensionProductIter_zero]; infer_instance
  | succ n hn =>
    rw [extensionProductIter_succ]
    exact isClosedUnderBinaryProducts_extensionProduct P _

/-- Let `P` be a full subcategory of a triangulated category that is closed under direct sums, and
let `Cₙ = smd(P^{⋆ (n + 1)})`. Then `Cₙ` is strictly full and closed under direct sums and direct
summands, and `C_{n + m + 1} = smd(Cₙ ⋆ C_m)`. For `P = add(A)` this is the result of the source. -/
@[stacks 0FX4]
theorem retractClosure_extensionProductIter_isClosedUnderBinaryProducts_and_add
    (P : ObjectProperty C) [P.IsClosedUnderBinaryProducts] [IsTriangulated C] (n m : ℕ) :
    (P.extensionProductIter n).retractClosure.IsClosedUnderIsomorphisms ∧
      (P.extensionProductIter n).retractClosure.IsClosedUnderBinaryProducts ∧
      (P.extensionProductIter n).retractClosure.IsStableUnderRetracts ∧
      (P.extensionProductIter (n + m + 1)).retractClosure =
        (extensionProduct (P.extensionProductIter n).retractClosure
          (P.extensionProductIter m).retractClosure).retractClosure := by
  have := isClosedUnderBinaryProducts_extensionProductIter P n
  refine ⟨inferInstance, isClosedUnderBinaryProducts_retractClosure _, inferInstance, ?_⟩
  rw [add_right_comm n m 1, P.extensionProductIter_add (n := n + 1) (m := m) (n' := n) rfl]
  exact (retractClosure_extensionProduct_retractClosure_retractClosure _ _).symm

end

/-- A functor that preserves binary products maps `smd(add(E))` to `smd(add(L(E)))`. -/
private lemma retractClosure_binaryProductsClosure_map {C D : Type*} [Category C] [Category D]
    (L : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) L] (E : ObjectProperty C) {Y : C}
    (hY : E.binaryProductsClosure.retractClosure Y) :
    ((E.map L).binaryProductsClosure).retractClosure (L.obj Y) := by
  obtain ⟨Z, hZ, ⟨r⟩⟩ := hY
  exact ⟨L.obj Z, limitsClosure_le (Q := (E.map L).binaryProductsClosure.inverseImage L)
    (fun X hX ↦ le_limitsClosure _ _ _ ⟨X, hX, ⟨Iso.refl _⟩⟩) Z hZ, ⟨r.map _⟩⟩

end CategoryTheory.ObjectProperty

namespace CategoryTheory.ShortComplex

open Limits

variable {A : Type*} [Category A] [Abelian A] (S : ShortComplex A)

/-- A short complex `0 ⟶ X₂ ⟶ X₃` with an isomorphism `X₂ ⟶ X₃` is short exact. -/
lemma shortExact_of_isZero_X₁_of_isIso_g (h₁ : IsZero S.X₁) (hg : IsIso S.g) :
    S.ShortExact where
  exact := by rw [S.exact_iff_mono (h₁.eq_of_src _ _)]; infer_instance
  mono_f := ⟨fun _ _ _ ↦ h₁.eq_of_tgt _ _⟩
  epi_g := inferInstance

/-- A short complex `X₁ ⟶ X₂ ⟶ 0` with an isomorphism `X₁ ⟶ X₂` is short exact. -/
lemma shortExact_of_isIso_f_of_isZero_X₃ (hf : IsIso S.f) (h₃ : IsZero S.X₃) :
    S.ShortExact where
  exact := by rw [S.exact_iff_epi (h₃.eq_of_tgt _ _)]; infer_instance
  mono_f := inferInstance
  epi_g := ⟨fun _ _ _ ↦ h₃.eq_of_src _ _⟩

end CategoryTheory.ShortComplex

namespace CategoryTheory.Pretriangulated

open Limits

variable {A : Type*} [Category A] [HasZeroObject A] [HasShift A ℤ] [Preadditive A]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]

/-- A distinguished triangle stays distinguished if its first object is replaced by an isomorphic
one. -/
lemma mk_mem_distTriang_of_iso (T : Triangle A) (hT : T ∈ distTriang A) {Y : A}
    (e : Y ≅ T.obj₁) :
    Triangle.mk (e.hom ≫ T.mor₁) T.mor₂ (T.mor₃ ≫ (shiftFunctor A (1 : ℤ)).map e.inv)
      ∈ distTriang A :=
  isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) (by simp)
    (by simp) (by simp [← Functor.map_comp]))

end CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

open CategoryTheory Limits Pretriangulated ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Let `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` be a distinguished triangle with `X₁` in `smd(G^{⋆ (p + 1)})` and
`X₃` in `smd(G^{⋆ (q + 1)})`. Then `X₂` lies in `smd(G^{⋆ (p + q + 2)})`. -/
private lemma retractClosure_extensionProductIter_of_distTriang
    (G : ObjectProperty (DerivedCategory C)) [G.IsClosedUnderBinaryProducts] {p q m : ℕ}
    (hm : p + q + 1 = m) (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _)
    (h₁ : (G.extensionProductIter p).retractClosure T.obj₁)
    (h₃ : (G.extensionProductIter q).retractClosure T.obj₃) :
    (G.extensionProductIter m).retractClosure T.obj₂ := by
  subst hm
  rw [(retractClosure_extensionProductIter_isClosedUnderBinaryProducts_and_add G p q).2.2.2]
  exact le_retractClosure _ _ ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, h₁, h₃⟩

/-- An object of the derived category with cohomology only in degree `a` lies in `smd(G)` if this
cohomology lies in `F` and `smd(G)` contains the objects of `F` placed in degree `a`. -/
private lemma retractClosure_of_isGE_of_isLE (F : ObjectProperty C)
    [F.IsClosedUnderIsomorphisms] (G : ObjectProperty (DerivedCategory C)) (a : ℤ)
    (hG : ∀ Y : C, F Y → G.retractClosure ((singleFunctor C a).obj Y))
    (X : DerivedCategory C) [X.IsGE a] [X.IsLE a]
    (hX : F ((homologyFunctor C a).obj X)) :
    G.retractClosure X := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X a
  refine G.retractClosure.prop_of_iso e.symm (hG Y (F.prop_of_iso ?_ hX))
  exact (homologyFunctor C a).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C a).app Y

/-- An object of the derived category with cohomology only in the degrees `[a, a + n]` lies in
`smd(G^{⋆ (n + 1)})` if its cohomology lies in `F` and `smd(G)` contains the objects of `F` placed
in these degrees. -/
private lemma retractClosure_extensionProductIter_of_isGE_of_isLE (F : ObjectProperty C)
    [F.IsClosedUnderIsomorphisms] (G : ObjectProperty (DerivedCategory C))
    [G.IsClosedUnderBinaryProducts] (a : ℤ) (n : ℕ)
    (hG : ∀ i : ℤ, a ≤ i → i ≤ a + n → ∀ Y : C, F Y →
      G.retractClosure ((singleFunctor C i).obj Y)) :
    ∀ (b : ℤ), a + n = b → ∀ (K : DerivedCategory C) [K.IsGE a] [K.IsLE b],
      (∀ i : ℤ, a ≤ i → i ≤ b → F ((homologyFunctor C i).obj K)) →
      (G.extensionProductIter n).retractClosure K := by
  induction n with
  | zero =>
    intro b hb K hge hle hK
    obtain rfl : a = b := by lia
    exact retractClosure_of_isGE_of_isLE F G a (fun Y hY ↦ hG a le_rfl (by lia) Y hY) K
      (hK a le_rfl le_rfl)
  | succ n ih =>
    intro b hb K hge hle hK
    have h₁ : (G.extensionProductIter n).retractClosure ((TStructure.t.truncLT b).obj K) := by
      refine ih (fun i hi hi' Y hY ↦ hG i hi (by lia) Y hY) (b - 1) (by lia) _
        (fun i hi hi' ↦ ?_)
      have := isIso_homologyMap_truncLTι_app b i (by lia) K
      exact F.prop_of_iso
        (asIso ((homologyFunctor C i).map ((TStructure.t.truncLTι b).app K))).symm
        (hK i hi (by lia))
    have h₃ : (G.extensionProductIter 0).retractClosure ((TStructure.t.truncGE b).obj K) := by
      have := isIso_homologyMap_truncGEπ_app b b le_rfl K
      rw [extensionProductIter_zero]
      exact retractClosure_of_isGE_of_isLE F G b (fun Y hY ↦ hG b (by lia) (by lia) Y hY) _
        (F.prop_of_iso (asIso ((homologyFunctor C b).map ((TStructure.t.truncGEπ b).app K)))
          (hK b (by lia) le_rfl))
    exact retractClosure_extensionProductIter_of_distTriang G (p := n) (q := 0) (by lia)
      ((TStructure.t.triangleLTGE b).obj K) (TStructure.t.triangleLTGE_distinguished b K) h₁ h₃

section StupidTrunc

open ComplexShape HomologicalComplex

/-- For `i ≤ m`, the embedding of the degrees `≤ m` into `ℤ` maps `m - i` to `i`. -/
lemma embeddingUpIntLE_f_toNat (m i : ℤ) (hi : i ≤ m) :
    (embeddingUpIntLE m).f (m - i).toNat = i := by
  change m - ((m - i).toNat : ℤ) = i; lia

omit [HasDerivedCategory.{w} C] in
/-- The stupid truncation of `L` in the degrees `≤ m` is zero in the degrees `> m`. -/
lemma isZero_stupidTrunc_X_of_lt (L : CochainComplex C ℤ) {m i : ℤ} (hi : m < i) :
    IsZero ((L.stupidTrunc (embeddingUpIntLE m)).X i) :=
  L.isZero_stupidTrunc_X _ i ((notMem_range_embeddingUpIntLE_iff _ i).2 (by lia))

omit [HasDerivedCategory.{w} C] in
/-- Let `L` be a cochain complex that is zero in the degrees `> b`. There is a morphism from `L^b`,
placed in degree `b`, to `L` that is an isomorphism in degree `b`. -/
lemma exists_hom_from_single_isIso_f (L : CochainComplex C ℤ) (b : ℤ)
    [L.IsStrictlyLE b] :
    ∃ ι : (single C (ComplexShape.up ℤ) b).obj (L.X b) ⟶ L, IsIso (ι.f b) := by
  refine ⟨mkHomFromSingle (𝟙 (L.X b)) (fun k hk ↦ ?_), ?_⟩
  · simp only [ComplexShape.up_Rel] at hk
    exact (L.isZero_of_isStrictlyLE b k (by lia)).eq_of_tgt _ _
  · rw [mkHomFromSingle_f, Category.comp_id]
    infer_instance

omit [HasDerivedCategory.{w} C] in
/-- Let `L` be a cochain complex that is zero in the degrees `> b`. There is a morphism from `L` to
its stupid truncation in the degrees `≤ b - 1` that is an isomorphism in all degrees except `b`. -/
lemma exists_hom_to_stupidTrunc_isIso_f (L : CochainComplex C ℤ) (b : ℤ)
    [L.IsStrictlyLE b] :
    ∃ π : L ⟶ L.stupidTrunc (embeddingUpIntLE (b - 1)), ∀ i : ℤ, i ≠ b → IsIso (π.f i) := by
  have hlift : (embeddingUpIntLE (b - 1)).HasLift
      (𝟙 (L.restriction (embeddingUpIntLE (b - 1)))) :=
    fun _ hj _ _ ↦ (hj.false_of_isTruncLE).elim
  refine ⟨(embeddingUpIntLE (b - 1)).liftExtend _ hlift, fun i hi ↦ ?_⟩
  by_cases hib : i ≤ b - 1
  · refine ((embeddingUpIntLE (b - 1)).isIso_liftExtend_f_iff _ hlift
      (embeddingUpIntLE_f_toNat (b - 1) i hib)).2 ?_
    rw [HomologicalComplex.id_f]
    infer_instance
  · exact (L.isZero_of_isStrictlyLE b i (by lia)).isIso (isZero_stupidTrunc_X_of_lt L
      (show b - 1 < i by lia)) _

/-- Let `L` be a cochain complex that is zero in the degrees `> b`. In the derived category there is
a distinguished triangle `L^b[-b] ⟶ L ⟶ σ_{≤ b - 1} L ⟶ L^b[-b + 1]` with the stupid truncation of
`L` in the degrees `≤ b - 1`. -/
lemma exists_distTriang_singleFunctor_obj_X_stupidTrunc (L : CochainComplex C ℤ) (b : ℤ)
    [L.IsStrictlyLE b] :
    ∃ (f : (singleFunctor C b).obj (L.X b) ⟶ Q.obj L)
      (g : Q.obj L ⟶ Q.obj (L.stupidTrunc (embeddingUpIntLE (b - 1))))
      (h : Q.obj (L.stupidTrunc (embeddingUpIntLE (b - 1))) ⟶
        ((singleFunctor C b).obj (L.X b))⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory C) := by
  obtain ⟨ι, hιb⟩ := exists_hom_from_single_isIso_f L b
  obtain ⟨π, hπ⟩ := exists_hom_to_stupidTrunc_isIso_f L b
  have hMb : IsZero ((L.stupidTrunc (embeddingUpIntLE (b - 1))).X b) :=
    isZero_stupidTrunc_X_of_lt L (by lia)
  have hcomp : ι ≫ π = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
    by_cases hi : i = b
    · subst hi; exact hMb.eq_of_tgt _ _
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) b (L.X b) i hi).eq_of_src _ _
  have hSE : (ShortComplex.mk ι π hcomp).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ by
      by_cases hi : i = b
      · subst hi
        exact ShortComplex.shortExact_of_isIso_f_of_isZero_X₃ _ hιb hMb
      · exact ShortComplex.shortExact_of_isZero_X₁_of_isIso_g _
          (isZero_single_obj_X (ComplexShape.up ℤ) b (L.X b) i hi) (hπ i hi)
  exact ⟨_, _, _, mk_mem_distTriang_of_iso _ (triangleOfSES_distinguished hSE)
    ((singleFunctorIsoCompQ C b).app (L.X b))⟩

/-- A cochain complex that is zero outside the degrees `[a, a + n]` lies in `smd(G^{⋆ (n + 1)})` if
its terms lie in `F` and `smd(G)` contains the objects of `F` placed in these degrees. -/
private lemma retractClosure_extensionProductIter_of_isStrictlyGE_of_isStrictlyLE
    (F : ObjectProperty C) [F.IsClosedUnderIsomorphisms] (G : ObjectProperty (DerivedCategory C))
    [G.IsClosedUnderBinaryProducts] (a : ℤ) (n : ℕ)
    (hG : ∀ i : ℤ, a ≤ i → i ≤ a + n → ∀ Y : C, F Y →
      G.retractClosure ((singleFunctor C i).obj Y)) :
    ∀ (b : ℤ), a + n = b → ∀ (L : CochainComplex C ℤ) [L.IsStrictlyGE a] [L.IsStrictlyLE b],
      (∀ i : ℤ, a ≤ i → i ≤ b → F (L.X i)) →
      (G.extensionProductIter n).retractClosure (Q.obj L) := by
  induction n with
  | zero =>
    intro b hb L hge hle hL
    obtain rfl : a = b := by lia
    obtain ⟨Y, ⟨e⟩⟩ := CochainComplex.exists_iso_single L a
    rw [extensionProductIter_zero]
    refine G.retractClosure.prop_of_iso
      (((singleFunctorIsoCompQ C a).app Y).symm ≪≫ (Q.mapIso e).symm)
      (hG a le_rfl (by lia) Y (F.prop_of_iso ?_ (hL a le_rfl le_rfl)))
    exact (HomologicalComplex.eval C _ a).mapIso e ≪≫
      HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a Y
  | succ n ih =>
    intro b hb L hge hle hL
    obtain ⟨f, g, h, hT⟩ := exists_distTriang_singleFunctor_obj_X_stupidTrunc L b
    refine retractClosure_extensionProductIter_of_distTriang G (p := 0) (q := n) (by lia) _
      hT ?_ ?_
    · rw [extensionProductIter_zero]
      exact hG b (by lia) (by lia) _ (hL b (by lia) le_rfl)
    · exact ih (fun i hi hi' Y hY ↦ hG i hi (by lia) Y hY) (b - 1) (by lia) _
        (fun i hi hi' ↦ F.prop_of_iso
          (L.stupidTruncXIso _ (embeddingUpIntLE_f_toNat (b - 1) i hi')).symm
          (hL i hi (by lia)))

end StupidTrunc

/-- Let `E` be a class of objects of an abelian category, let `a ≤ b`, and let `E[a, b]` be the
class of the objects of `E` placed in a degree of `[a, b]`. (1) If `K` is an object of the derived
category with `Hⁱ(K) = 0` for `i ∉ [a, b]` and with `Hⁱ(K)` in `smd(add(E))` for `i ∈ [a, b]`, then
`K` lies in `smd(add(E[a, b])^{⋆ (b - a + 1)})`. (2) The same holds for a cochain complex `L` with
`Lⁱ = 0` for `i ∉ [a, b]` and with `Lⁱ` in `smd(add(E))` for `i ∈ [a, b]`. These are parts (2) and
(4) of the source, and they imply parts (1) and (3). -/
@[stacks 0FX7]
theorem prop_retractClosure_extensionProductIter_of_prop_homology_and_of_prop_X
    (E : ObjectProperty C) {a b : ℤ} (hab : a ≤ b) :
    (∀ (K : DerivedCategory C) [K.IsGE a] [K.IsLE b],
        (∀ i ∈ Set.Icc a b,
          E.binaryProductsClosure.retractClosure ((homologyFunctor C i).obj K)) →
        ((⨆ i ∈ Set.Icc a b,
            E.map (singleFunctor C i)).binaryProductsClosure.extensionProductIter
          (b - a).toNat).retractClosure K) ∧
    (∀ (L : CochainComplex C ℤ) [L.IsStrictlyGE a] [L.IsStrictlyLE b],
        (∀ i ∈ Set.Icc a b, E.binaryProductsClosure.retractClosure (L.X i)) →
        ((⨆ i ∈ Set.Icc a b,
            E.map (singleFunctor C i)).binaryProductsClosure.extensionProductIter
          (b - a).toNat).retractClosure (Q.obj L)) := by
  have key : ∀ i : ℤ, a ≤ i → i ≤ a + ((b - a).toNat : ℤ) → ∀ Y : C,
      E.binaryProductsClosure.retractClosure Y →
      (⨆ i ∈ Set.Icc a b,
        E.map (singleFunctor C i)).binaryProductsClosure.retractClosure
          ((singleFunctor C i).obj Y) := by
    intro i hi hi' Y hY
    refine monotone_retractClosure ?_ _ (retractClosure_binaryProductsClosure_map _ E hY)
    exact limitsClosure_monotone _ (le_iSup₂ (f := fun (i : ℤ) (_ : i ∈ Set.Icc a b) ↦
      E.map (singleFunctor C i)) i (Set.mem_Icc.2 ⟨hi, by lia⟩))
  refine ⟨fun K _ _ hK ↦ ?_, fun L _ _ hL ↦ ?_⟩
  · exact retractClosure_extensionProductIter_of_isGE_of_isLE _ _ a (b - a).toNat key b
      (by lia) K (fun i hi hi' ↦ hK i (Set.mem_Icc.2 ⟨hi, hi'⟩))
  · exact retractClosure_extensionProductIter_of_isStrictlyGE_of_isStrictlyLE _ _ a
      (b - a).toNat key b (by lia) L (fun i hi hi' ↦ hL i (Set.mem_Icc.2 ⟨hi, hi'⟩))

end DerivedCategory

namespace CategoryTheory.Functor

open Limits Pretriangulated ObjectProperty

section Window

variable {C : Type*} [Category C] [HasShift C ℤ] {A : Type*} [Category A] (H : C ⥤ A)

/-- The objects `X` with `H(X⟦i⟧) = 0` for `i ∉ [u, v]`. -/
private def concentratedIn (u v : ℤ) : ObjectProperty C :=
  fun X ↦ ∀ i ∉ Set.Icc u v, IsZero (H.obj (X⟦i⟧))

/-- A larger interval gives a weaker condition. -/
private lemma concentratedIn_le_concentratedIn {u v u' v' : ℤ} (hu : u' ≤ u) (hv : v ≤ v') :
    concentratedIn H u v ≤ concentratedIn H u' v' :=
  fun _ hX i hi ↦ hX i fun hi' ↦ hi (Set.Icc_subset_Icc hu hv hi')

/-- For `j + i = k`, the object `H(X⟦j⟧⟦i⟧)` is zero if and only if `H(X⟦k⟧)` is. -/
lemma isZero_obj_shift_shift_iff (X : C) {i j k : ℤ} (h : j + i = k) :
    IsZero (H.obj ((X⟦j⟧)⟦i⟧)) ↔ IsZero (H.obj (X⟦k⟧)) :=
  (Iso.isZero_iff (H.mapIso ((shiftFunctorAdd' C j i k h).app X))).symm

/-- The shift by `j` translates the interval by `j`. -/
private lemma concentratedIn_shift (u v j : ℤ) :
    (concentratedIn H u v).shift j = concentratedIn H (u + j) (v + j) := by
  ext X
  exact ⟨fun hX i hi ↦ (isZero_obj_shift_shift_iff H X (i := i - j) (by lia)).1
      (hX _ (by simp only [Set.mem_Icc] at hi ⊢; lia)),
    fun hX i hi ↦ (isZero_obj_shift_shift_iff H X (k := j + i) rfl).2
      (hX _ (by simp only [Set.mem_Icc] at hi ⊢; lia))⟩

private instance isClosedUnderIsomorphisms_concentratedIn (u v : ℤ) :
    (concentratedIn H u v).IsClosedUnderIsomorphisms where
  of_iso e hX i hi := (hX i hi).of_iso ((CategoryTheory.shiftFunctor C i ⋙ H).mapIso e.symm)

private instance isStableUnderRetracts_concentratedIn (u v : ℤ) :
    (concentratedIn H u v).IsStableUnderRetracts where
  of_retract r hY i hi := (hY i hi).of_retract (r.map (CategoryTheory.shiftFunctor C i ⋙ H))

private instance isClosedUnderLimitsOfShape_concentratedIn [HasZeroMorphisms A] (u v : ℤ)
    (J : Type*) [Category J]
    [∀ i : ℤ, PreservesLimitsOfShape J (CategoryTheory.shiftFunctor C i ⋙ H)] :
    (concentratedIn H u v).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le X := by
    rintro ⟨h⟩ i hi
    rw [IsZero.iff_id_eq_zero]
    exact (isLimitOfPreserves (CategoryTheory.shiftFunctor C i ⋙ H) h.isLimit).hom_ext
      fun j ↦ (h.prop_diag_obj j i hi).eq_of_tgt _ _

/-- If `H` is zero on `E` outside the degrees `[a, b]`, then it is zero on the shifts of `E` by `-j`
for `j ∈ [c, d]` outside the degrees `[a + c, b + d]`. -/
private lemma iSup_shift_le_concentratedIn {E : ObjectProperty C} {a b : ℤ}
    (hE : E ≤ concentratedIn H a b) (c d : ℤ) :
    ⨆ j ∈ Set.Icc c d, E.shift j ≤ concentratedIn H (a + c) (b + d) := by
  refine iSup₂_le fun j hj ↦ ?_
  rw [Set.mem_Icc] at hj
  calc E.shift j ≤ (concentratedIn H a b).shift j := fun _ hX ↦ hE _ hX
    _ = concentratedIn H (a + j) (b + j) := concentratedIn_shift H a b j
    _ ≤ concentratedIn H (a + c) (b + d) :=
        concentratedIn_le_concentratedIn H (by lia) (by lia)

end Window

section Pretriangulated

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type*} [Category A] [Abelian A]

/-- For a homological functor, the objects `X` with `H(X⟦i⟧) = 0` for `i ∉ [u, v]` are closed under
extensions. -/
private instance isTriangulatedClosed₂_concentratedIn (H : C ⥤ A) [H.IsHomological] (u v : ℤ) :
    (concentratedIn H u v).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ i hi ↦
    (H.map_distinguished_exact _ (Triangle.shift_distinguished T hT i)).isZero_of_both_zeros
      ((h₁ i hi).eq_of_src _ _) ((h₃ i hi).eq_of_tgt _ _)

/-- Let `H` be a homological functor from a pretriangulated to an abelian category with
`H(Y⟦i⟧) = 0` for `Y ∈ E` and `i ∉ [a, b]`. Let `E[c, d]` be the class of the objects `Y⟦-j⟧` with
`Y ∈ E` and `j ∈ [c, d]`. If `X` lies in `smd(add(E[c, d])^{⋆ (n + 1)})`, then `H(X⟦i⟧) = 0` for
`i ∉ [a + c, b + d]`. For `a ≤ 0 ≤ b` and `[c, d] = [-m, m]`, this implies the result of the source,
where the interval is `[-m + na, m + nb]`. -/
@[stacks 0FX8]
theorem isZero_obj_shift_of_retractClosure_extensionProductIter
    (H : C ⥤ A) [H.IsHomological] (E : ObjectProperty C) {a b : ℤ}
    (hE : ∀ ⦃Y : C⦄, E Y → ∀ i ∉ Set.Icc a b, IsZero (H.obj (Y⟦i⟧)))
    (c d : ℤ) (n : ℕ) {X : C}
    (hX : ((⨆ j ∈ Set.Icc c d,
      E.isoClosure.shift j).binaryProductsClosure.extensionProductIter n).retractClosure X)
    {i : ℤ} (hi : i ∉ Set.Icc (a + c) (b + d)) :
    IsZero (H.obj (X⟦i⟧)) :=
  (retractClosure_le_iff _ _).2 (extensionProductIter_le_of_isTriangulatedClosed₂ _
    (limitsClosure_le (iSup_shift_le_concentratedIn H
      ((isoClosure_le_iff _ _).2 fun _ hY ↦ hE hY) c d)) n) X hX i hi

end Pretriangulated

end CategoryTheory.Functor

open CategoryTheory CategoryTheory.Pretriangulated
  Limits

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasFiniteBiproducts C]

/-- The set of the direct summands of the objects of `𝒜`: the objects `X` with `A ≅ X ⊞ Y` for some
`A ∈ 𝒜` and some `Y`. -/
def smd (𝒜 : Set C) : Set C :=
  {X | ∃ (A : C) (Y : C), A ∈ 𝒜 ∧ Nonempty (A ≅ X ⊞ Y)}

/-- The set of the finite direct sums of objects of `𝒜`, up to isomorphism. The empty direct sum is
the zero object. -/
def add (𝒜 : Set C) : Set C :=
  {X | ∃ (n : ℕ) (f : Fin n → C), (∀ i, f i ∈ 𝒜) ∧ Nonempty (X ≅ ⨁ f)}

/-- The set of the objects `X` with a distinguished triangle `A ⟶ X ⟶ B ⟶ A⟦1⟧` with `A ∈ 𝒜` and
`B ∈ ℬ`. -/
def starOp (𝒜 ℬ : Set C) : Set C :=
  {X | ∃ T : Triangle C, T ∈ distinguishedTriangles ∧ T.obj₁ ∈ 𝒜 ∧ T.obj₃ ∈ ℬ ∧
        Nonempty (T.obj₂ ≅ X)}

/-- The direct sum of the families `f` and `g` together is the direct sum of `⨁ f` and `⨁ g`. -/
noncomputable def biproductSumIso (n m : ℕ) (f : Fin n → C) (g : Fin m → C) :
    ⨁ (Sum.elim f g) ≅ (⨁ f) ⊞ (⨁ g) where
  hom := biproduct.desc (fun ij ↦ (match ij with
    | Sum.inl i => biproduct.ι f i ≫ biprod.inl
    | Sum.inr j => biproduct.ι g j ≫ biprod.inr :
      Sum.elim f g ij ⟶ (⨁ f) ⊞ (⨁ g)))
  inv := biprod.desc
    (biproduct.desc (fun i ↦ biproduct.ι (Sum.elim f g) (Sum.inl i)))
    (biproduct.desc (fun j ↦ biproduct.ι (Sum.elim f g) (Sum.inr j)))
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ ?_
    rintro (i | j)
    · refine (biproduct.ι_desc_assoc _ (Sum.inl i) _).trans ((Category.assoc (biproduct.ι f i)
        biprod.inl _).trans ?_)
      rw [biprod.inl_desc, Category.comp_id]
      exact biproduct.ι_desc (f := f) _ i
    · refine (biproduct.ι_desc_assoc _ (Sum.inr j) _).trans ((Category.assoc (biproduct.ι g j)
        biprod.inr _).trans ?_)
      rw [biprod.inr_desc, Category.comp_id]
      exact biproduct.ι_desc (f := g) _ j
  inv_hom_id := by
    refine biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun i ↦ ?_)
      (biproduct.hom_ext' _ _ fun j ↦ ?_)
    · rw [biprod.inl_desc_assoc, Category.comp_id]
      exact (biproduct.ι_desc_assoc (f := f) _ i _).trans
        (biproduct.ι_desc (f := Sum.elim f g) _ (Sum.inl i))
    · rw [biprod.inr_desc_assoc, Category.comp_id]
      exact (biproduct.ι_desc_assoc (f := g) _ j _).trans
        (biproduct.ι_desc (f := Sum.elim f g) _ (Sum.inr j))
