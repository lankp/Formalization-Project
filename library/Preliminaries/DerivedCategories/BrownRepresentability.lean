/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/BrownRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Preliminaries.DerivedCategories.WeakBrownRepresentability
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Brown representability

Let `D` be a compactly generated triangulated category.

## Main results

* `CategoryTheory.Pretriangulated.exists_iso_preadditiveYoneda_of_compactlyGenerated`: a
  cohomological functor on `D` that maps coproducts to products is representable.
* `CategoryTheory.Pretriangulated.exists_isTriangulated_rightAdjoint_of_compactlyGenerated`: an
  exact functor on `D` that preserves coproducts has an exact right adjoint.
* `CategoryTheory.Pretriangulated.exists_isTriangulated_rightAdjoint_of_isLeftAdjoint`: an exact
  functor that is a left adjoint has an exact right adjoint.

## References

* [Stacks Project, Tag 0A8D](https://stacks.math.columbia.edu/tag/0A8D)
* [Stacks Project, Tag 0A8F](https://stacks.math.columbia.edu/tag/0A8F)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Stacks Project, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
* [Stacks Project, Tag 0GYH](https://stacks.math.columbia.edu/tag/0GYH)
* [Amnon Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
  representability*, Theorems 3.1 and 4.1][Neeman-Grothendieck]
-/

@[expose] public section

universe w w' v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated.Opposite Opposite

namespace CategoryTheory.Pretriangulated

/-! ### Compactness as a finite decomposition of morphisms into a direct sum -/

/-- A subgroup of a colimit of abelian groups that contains the images of all terms is the whole
group. -/
lemma mem_of_isColimit {J : Type w} [Category.{u} J] {F : J ⥤ AddCommGrpCat.{v}}
    {c : Cocone F} (hc : IsColimit c) (S : AddSubgroup c.pt)
    (hS : ∀ (j : J) (x : F.obj j), ConcreteCategory.hom (c.ι.app j) x ∈ S) (a : c.pt) : a ∈ S := by
  have h : AddCommGrpCat.ofHom (QuotientAddGroup.mk' S) = 0 := by
    refine hc.hom_ext fun j ↦ ?_
    ext x
    simpa using (QuotientAddGroup.eq_zero_iff _).2 (hS j x)
  simpa [QuotientAddGroup.eq_zero_iff] using ConcreteCategory.congr_hom h a

section

variable {C : Type u} [Category.{v} C] [Preadditive C] {J : Type w} {K : C} {X : J → C}
  [HasCoproduct X]

/-- A morphism from a compact object to a coproduct is a finite sum of morphisms to the summands. -/
private lemma exists_sum_comp_sigmaι (K : C) (X : J → C) [HasCoproduct X]
    [PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op K))] (α : K ⟶ ∐ X) :
    ∃ (S : Finset J) (β : ∀ j, K ⟶ X j), α = ∑ j ∈ S, β j ≫ Sigma.ι X j := by
  classical
  obtain ⟨b, rfl⟩ := mem_of_isColimit
    (isColimitOfPreserves (preadditiveCoyoneda.obj (op K)) (coproductIsCoproduct X))
    (DirectSum.toAddMonoid fun j ↦ Preadditive.rightComp K (Sigma.ι X j)).range
    (fun j f ↦ ⟨DirectSum.of _ j.as f, DirectSum.toAddMonoid_of _ _ _⟩) α
  refine ⟨b.support, fun j ↦ b j, ?_⟩
  conv_lhs => rw [← DirectSum.sum_support_of b]
  simp [Preadditive.rightComp]

end

/-! ### Compactness of the shifts -/

section

variable {C : Type u} {C' : Type u'} [Category.{v} C] [Category.{v} C'] [Preadditive C]
  [Preadditive C'] {J : Type w} [Category.{w'} J]

/-- Let `F ⊣ G` be an adjunction such that `F` is additive and `G` preserves colimits of shape `J`.
If `Hom(K, -)` preserves colimits of shape `J`, then so does `Hom(F(K), -)`. -/
private lemma preservesColimitsOfShape_preadditiveCoyoneda_obj_op_of_adjunction
    {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G) [F.Additive] (K : C)
    [PreservesColimitsOfShape J (preadditiveCoyoneda.obj (op K))]
    [PreservesColimitsOfShape J G] :
    PreservesColimitsOfShape J (preadditiveCoyoneda.obj (op (F.obj K))) :=
  preservesColimitsOfShape_of_natIso (F := G ⋙ preadditiveCoyoneda.obj (op K))
    (NatIso.ofComponents (fun Y ↦ (adj.homAddEquiv K Y).toAddCommGrpIso)
      (fun {Y Y'} g ↦ by
        ext f
        exact adj.homEquiv_naturality_right f g)).symm

end

section

variable {D : Type u} [Category.{v} D] [Preadditive D] {A : Type*} [AddGroup A] [HasShift D A]

/-- If `Hom(K, -)` preserves coproducts, then so does `Hom(K⟦n⟧, -)`. -/
private lemma preservesColimitsOfShape_shift (K : D) (n : A) [(shiftFunctor D n).Additive]
    (J : Type w) [PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op K))] :
    PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (K⟦n⟧))) :=
  have adj : shiftFunctor D n ⊣ shiftFunctor D (-n) := (shiftEquiv D n).toAdjunction
  preservesColimitsOfShape_preadditiveCoyoneda_obj_op_of_adjunction adj K

end

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- If `Hom(K, -)` preserves coproducts with index set `ULift ℕ`, then it preserves those with index
set `ℕ`. -/
private lemma preservesColimitsOfShape_nat (K : C)
    [PreservesColimitsOfShape (Discrete (ULift.{v} ℕ)) (preadditiveCoyoneda.obj (op K))] :
    PreservesColimitsOfShape (Discrete ℕ) (preadditiveCoyoneda.obj (op K)) :=
  preservesColimitsOfShape_of_equiv (Discrete.equivalence (Equiv.ulift : ULift.{v} ℕ ≃ ℕ))
    (preadditiveCoyoneda.obj (op K))

end

/-! ### The two conditions of weak Brown representability -/

section

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type*} [AddGroup A] [HasShift C A]
  {ι : Type w} (E : ι → C)

/-- An object `Y` is right orthogonal to all shifts of the objects `E i` if and only if every
morphism `(E i)⟦a⟧ ⟶ Y` is zero. -/
lemma rightOrthogonal_shiftClosure_ofObj_iff (Y : C) :
    ((ofObj E).shiftClosure A).rightOrthogonal Y ↔
      ∀ (i : ι) (a : A) (f : (E i)⟦a⟧ ⟶ Y), f = 0 := by
  refine ⟨fun h i a f ↦ h f ⟨E i, a, Iso.refl _, ofObj_apply E i⟩, ?_⟩
  rintro h Z f ⟨W, a, e, ⟨i⟩⟩
  rw [← cancel_epi e.inv, comp_zero]
  exact h i a _

end

section

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ] {ι : Type v} (E : ι → D)

/-- If only zero objects are right orthogonal to all shifts of the `E i`, then every nonzero object
has a nonzero morphism from a shift of some `E i`. -/
private lemma exists_ne_zero_of_not_isZero
    (hE : ∀ Y : D, ((ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y)
    (X : D) (hX : ¬ IsZero X) :
    ∃ (p : ι × ULift.{v} ℤ) (f : (E p.1)⟦p.2.down⟧ ⟶ X), f ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_ne_iff] at hc
  exact hX <| hE X <| (rightOrthogonal_shiftClosure_ofObj_iff E X).2
    fun i a f ↦ hc (i, ULift.up a) f

end

section

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasCoproducts.{v} D] {ι : Type v} (E : ι → D)

/-- A morphism from a shift of a compact object `E i` to a countable coproduct factors through a
coproduct of morphisms from shifts of the `E i`. -/
private lemma exists_factorsThroughSigma
    [∀ (i : ι) (α : Type v),
      PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op (E i)))]
    (X : ℕ → D) (p : ι × ULift.{v} ℤ) (α : (E p.1)⟦p.2.down⟧ ⟶ ∐ X) :
    ∃ (q : ℕ → ι × ULift.{v} ℤ) (β : ∀ m, (E (q m).1)⟦(q m).2.down⟧ ⟶ X m)
      (γ : (E p.1)⟦p.2.down⟧ ⟶ ∐ fun m ↦ (E (q m).1)⟦(q m).2.down⟧),
      α = γ ≫ Limits.Sigma.map β := by
  have := preservesColimitsOfShape_nat (E p.1)
  have := preservesColimitsOfShape_shift (E p.1) p.2.down ℕ
  obtain ⟨S, β, hβ⟩ := exists_sum_comp_sigmaι ((E p.1)⟦p.2.down⟧) X α
  refine ⟨fun _ ↦ p, β, ∑ m ∈ S, Sigma.ι (fun _ : ℕ ↦ (E p.1)⟦p.2.down⟧) m, ?_⟩
  simp [hβ, Preadditive.sum_comp, Sigma.ι_map]

end

/-! ### Brown representability -/

section

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{v} D]

/-- (Brown representability) Let `D` be a triangulated category with coproducts, and let `E i` be
compact objects such that only zero objects are right orthogonal to all their shifts. Then every
cohomological functor `Dᵒᵖ ⥤ Ab` that maps coproducts to products is representable. -/
@[stacks 0A8F]
theorem exists_iso_preadditiveYoneda_of_compactlyGenerated
    {ι : Type v} (E : ι → D)
    [∀ (i : ι) (α : Type v),
      PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op (E i)))]
    (hE : ∀ Y : D, ((ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y)
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) [H.IsHomological]
    [∀ α : Type v, PreservesLimitsOfShape (Discrete α) H] :
    ∃ X : D, Nonempty (H ≅ preadditiveYoneda.obj X) := by
  obtain ⟨X, ⟨e⟩⟩ :=
    exists_iso_preadditiveYoneda_of_generating_of_factorsThroughSigma
      (fun p : ι × ULift.{v} ℤ ↦ (E p.1)⟦p.2.down⟧)
      (exists_ne_zero_of_not_isZero E hE) (exists_factorsThroughSigma E) H
  exact ⟨X, ⟨e.symm⟩⟩

end

/-! ### Existence of an exact right adjoint -/

section Yoneda

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D] [Preadditive D]

/-- The functor `Hom(-, Y)` maps colimits to limits. -/
@[sga "2 IV 1.2" "Forward implication"]
private lemma preservesLimitsOfSize_preadditiveYoneda_obj (Y : D) :
    PreservesLimitsOfSize.{w', w} (preadditiveYoneda.obj Y) where
  preservesLimitsOfShape {J _} :=
    have : PreservesLimitsOfShape J (preadditiveYoneda.obj Y ⋙ forget AddCommGrpCat) :=
      (inferInstance : PreservesLimitsOfShape J (yoneda.obj Y))
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget AddCommGrpCat)

/-- If `F` preserves coproducts with index set `α`, then `W ↦ Hom(F(W), Y)` maps them to
products. -/
private lemma preservesLimitsOfShape_discrete_op_comp_preadditiveYoneda_obj (F : C ⥤ D) (Y : D)
    (α : Type w') [PreservesColimitsOfShape (Discrete α) F] :
    PreservesLimitsOfShape (Discrete α) (F.op ⋙ preadditiveYoneda.obj Y) :=
  have := preservesLimitsOfShape_op (Discrete α) F
  have := preservesLimitsOfSize_preadditiveYoneda_obj.{w', w'} Y
  inferInstance

/-- If the functor `W ↦ Hom(F(W), Y)` is representable, then the right adjoint of `F` is defined at
`Y`. -/
private lemma rightAdjointObjIsDefined_of_iso_preadditiveYoneda [Preadditive C]
    {F : C ⥤ D} {Y : D} {X : C}
    (e : preadditiveYoneda.obj X ≅ F.op ⋙ preadditiveYoneda.obj Y) :
    F.rightAdjointObjIsDefined Y :=
  Functor.IsRepresentable.mk' (X := X)
    (show yoneda.obj X ≅ F.op ⋙ yoneda.obj Y from
      Functor.isoWhiskerRight e (forget AddCommGrpCat))

end Yoneda

section RightAdjoint

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- An exact functor that is a left adjoint has an exact right adjoint. -/
@[stacks 0A8D, sga "4 XVII 2.2.13.1" "Triangulated case", sga "4½ Etat_0 2.6.7" "more general"]
theorem exists_isTriangulated_rightAdjoint_of_isLeftAdjoint (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] [F.IsLeftAdjoint] :
    ∃ (G : D ⥤ C) (adj : F ⊣ G) (_ : G.CommShift ℤ), adj.IsTriangulated := by
  let adj : F ⊣ F.rightAdjoint := Adjunction.ofIsLeftAdjoint F
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  exact ⟨F.rightAdjoint, adj, inferInstance, Adjunction.IsTriangulated.mk' adj⟩

end RightAdjoint

section Adjoint

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v} D']
  [HasZeroObject D] [HasZeroObject D'] [Preadditive D] [Preadditive D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']

variable [IsTriangulated D] [HasCoproducts.{v} D]

/-- Let `D` be compactly generated and let the exact functor `F` preserve coproducts. Then the right
adjoint of `F` is defined at every object. -/
private lemma rightAdjointObjIsDefined_of_compactlyGenerated
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated]
    [∀ α : Type v, PreservesColimitsOfShape (Discrete α) F]
    {ι : Type v} (E : ι → D)
    [∀ (i : ι) (α : Type v),
      PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op (E i)))]
    (hE : ∀ Y : D, ((ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y) (Y : D') :
    F.rightAdjointObjIsDefined Y := by
  have : ∀ α : Type v,
      PreservesLimitsOfShape (Discrete α) (F.op ⋙ preadditiveYoneda.obj Y) := fun α ↦
    preservesLimitsOfShape_discrete_op_comp_preadditiveYoneda_obj F Y α
  obtain ⟨X, ⟨e⟩⟩ := exists_iso_preadditiveYoneda_of_compactlyGenerated
    E hE (F.op ⋙ preadditiveYoneda.obj Y)
  exact rightAdjointObjIsDefined_of_iso_preadditiveYoneda e.symm

/-- Let `D` be a triangulated category with coproducts, and let `E i` be compact objects such that
only zero objects are right orthogonal to all their shifts. Then every exact functor `F : D ⥤ D'`
that preserves coproducts has an exact right adjoint. -/
@[stacks 0A8G, sga "4 XVII 2.2.13.1" "Triangulated case"]
theorem exists_isTriangulated_rightAdjoint_of_compactlyGenerated
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated]
    [∀ α : Type v, PreservesColimitsOfShape (Discrete α) F]
    {ι : Type v} (E : ι → D)
    [∀ (i : ι) (α : Type v),
      PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op (E i)))]
    (hE : ∀ Y : D, ((ofObj E).shiftClosure ℤ).rightOrthogonal Y → IsZero Y) :
    ∃ (G : D' ⥤ D) (adj : F ⊣ G) (_ : G.CommShift ℤ), adj.IsTriangulated :=
  have : F.IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top (eq_top_iff.2 fun Y _ ↦
      rightAdjointObjIsDefined_of_compactlyGenerated F E hE Y)
  exists_isTriangulated_rightAdjoint_of_isLeftAdjoint F

end Adjoint

section BrownRepresentability

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v} D']
  [HasZeroObject D] [HasZeroObject D'] [Preadditive D] [Preadditive D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D'] [IsTriangulated D] [HasCoproducts.{max w v} D]

/-- Under the hypotheses of
`exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma` the right adjoint of `F`
is defined at every object. -/
private lemma rightAdjointObjIsDefined_of_generating_of_factorsThroughSigma
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated]
    [∀ α : Type (max w v), PreservesColimitsOfShape (Discrete α) F]
    {ι : Type w} (E : ι → D)
    (hE : ∀ X : D, ¬ IsZero X → ∃ (i : ι) (f : E i ⟶ X), f ≠ 0)
    (hE' : ∀ (X : ℕ → D) (i : ι) (α : E i ⟶ ∐ X), ∃ (j : ℕ → ι) (β : ∀ n, E (j n) ⟶ X n)
      (γ : E i ⟶ ∐ fun n ↦ E (j n)), α = γ ≫ Limits.Sigma.map β) (Y : D') :
    F.rightAdjointObjIsDefined Y := by
  have : ∀ J : Type (max w v),
      PreservesLimitsOfShape (Discrete J) (F.op ⋙ preadditiveYoneda.obj Y) := fun J ↦
    preservesLimitsOfShape_discrete_op_comp_preadditiveYoneda_obj F Y J
  obtain ⟨X, ⟨e⟩⟩ := exists_iso_preadditiveYoneda_of_generating_of_factorsThroughSigma
    E hE hE' (F.op ⋙ preadditiveYoneda.obj Y)
  exact rightAdjointObjIsDefined_of_iso_preadditiveYoneda e

/-- Let `D` be a triangulated category with coproducts, and let `E i` be objects such that every
nonzero object has a nonzero morphism from some `E i`, and every morphism from some `E i` to a
countable coproduct `∐ X n` factors through a coproduct of morphisms `E (j n) ⟶ X n`. Then every
exact functor `F : D ⥤ D'` that preserves coproducts has an exact right adjoint. -/
@[stacks 0GYH, sga "4 XVII 2.2.13.1" "Triangulated case"]
theorem exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma
    (F : D ⥤ D') [F.CommShift ℤ] [F.IsTriangulated]
    [∀ α : Type (max w v), PreservesColimitsOfShape (Discrete α) F]
    {ι : Type w} (E : ι → D)
    (hE : ∀ X : D, ¬ IsZero X → ∃ (i : ι) (f : E i ⟶ X), f ≠ 0)
    (hE' : ∀ (X : ℕ → D) (i : ι) (α : E i ⟶ ∐ X), ∃ (j : ℕ → ι) (β : ∀ n, E (j n) ⟶ X n)
      (γ : E i ⟶ ∐ fun n ↦ E (j n)), α = γ ≫ Limits.Sigma.map β) :
    ∃ (G : D' ⥤ D) (adj : F ⊣ G) (_ : G.CommShift ℤ), adj.IsTriangulated :=
  have : F.IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top (eq_top_iff.2 fun Y _ ↦
      rightAdjointObjIsDefined_of_generating_of_factorsThroughSigma F E hE hE' Y)
  exists_isTriangulated_rightAdjoint_of_isLeftAdjoint F

end BrownRepresentability

end CategoryTheory.Pretriangulated
