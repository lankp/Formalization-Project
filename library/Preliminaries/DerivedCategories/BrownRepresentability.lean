/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/BrownRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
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
  cohomological functor on `D` that takes direct sums to products is representable.
* `CategoryTheory.Pretriangulated.exists_isTriangulated_rightAdjoint_of_compactlyGenerated`: an
  exact functor on `D` that preserves direct sums has an exact right adjoint.
* `CategoryTheory.Pretriangulated.exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma`:
  the same for a triangulated category with a set of objects `E i` that detect zero objects, such
  that every map from some `E i` to a countable direct sum `⨁ X n` factors through a direct sum of
  maps `E (j n) ⟶ X n`.

## References

* [Stacks Project, Tag 0A8D](https://stacks.math.columbia.edu/tag/0A8D)
* [Stacks Project, Tag 0A8F](https://stacks.math.columbia.edu/tag/0A8F)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Stacks Project, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
* [Stacks Project, Tag 0GYH](https://stacks.math.columbia.edu/tag/0GYH)
* [Amnon Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
  representability*, Theorems 3.1 and 4.1][Neeman-Grothendieck]
-/

section

@[expose] public section

universe w w' v u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated.Opposite Opposite

namespace CategoryTheory.Pretriangulated

/-! ### Compactness as a finite decomposition of morphisms into a direct sum -/

/-- A colimit of abelian groups is exhausted by any subgroup of its vertex which contains the
images of the legs of the cocone: the quotient by such a subgroup receives the zero map from the
colimit, since it does from every `F.obj j`. -/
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

/-- A morphism from a compact object into a direct sum is a finite sum of morphisms through the
summands: the surjectivity half of the bijectivity which defines compactness in
[Stacks, Tag 07LS]. Indeed the morphisms of that form are the range of the canonical map
`DirectSum.toAddMonoid fun j ↦ Preadditive.rightComp K (Sigma.ι X j)` of that tag, a subgroup of
`K ⟶ ∐ X` which contains every `f ≫ Sigma.ι X j`, and `Hom(K, -)` carries the direct sum to a
colimit of abelian groups, which no proper such subgroup exhausts. -/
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

/-- A left adjoint carries a compact object to a compact object: if `F ⊣ G` with `F` additive and
`G` preserving colimits of shape `J`, and if `Hom(K, -)` preserves colimits of shape `J`, then so
does `Hom(F K, -)`, along the isomorphism `Hom(F K, -) ≅ G ⋙ Hom(K, -)` given by the additive
hom-set bijection of the adjunction. -/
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

/-- A shift of a compact object is compact, the shift functors being equivalences. -/
private lemma preservesColimitsOfShape_shift (K : D) (n : A) [(shiftFunctor D n).Additive]
    (J : Type w) [PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op K))] :
    PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op (K⟦n⟧))) :=
  have adj : shiftFunctor D n ⊣ shiftFunctor D (-n) := (shiftEquiv D n).toAdjunction
  preservesColimitsOfShape_preadditiveCoyoneda_obj_op_of_adjunction adj K

end

section

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Compactness against the index type `ULift ℕ` in the universe of the morphisms gives
compactness against `ℕ`, by transport along `Discrete (ULift ℕ) ≌ Discrete ℕ`. -/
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

/-- An object is right orthogonal to the shift closure of a family of objects exactly when every
morphism to it from every shift of every member of the family vanishes. -/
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

/-- The generation hypothesis says that every nonzero object receives a nonzero morphism from some
shift of some member of the family: condition (1) of [Stacks, Tag 0GYG]. -/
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

/-- A morphism from a shift of a member of the family into a countable direct sum factors through
a direct sum of shifts of members of the family: condition (2) of [Stacks, Tag 0GYG]. It even
factors through the direct sum of the constant family, by the sum of the coprojections indexed by
the finite set carrying the decomposition of the morphism. -/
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

/-- **Brown representability**: let `D` be a triangulated category with arbitrary direct sums
which is compactly generated, i.e. there is a family `E : ι → D` of compact objects (each
`preadditiveCoyoneda.obj (op (E i))` preserves direct sums) whose direct sum generates `D` (the
only objects right orthogonal to all shifts of the `E i` are the zero objects). Then every
contravariant cohomological functor `H : Dᵒᵖ ⥤ AddCommGrpCat` which transforms direct sums into
products is representable: `H ≅ Hom(-, X)` for some `X : D`. -/
@[stacks 0A8F]
public theorem exists_iso_preadditiveYoneda_of_compactlyGenerated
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

/-- If `F : C ⥤ D` transforms direct sums indexed by `α` into direct sums, then the contravariant
functor `W ↦ Hom_D(F W, Y)` transforms them into products. -/
private lemma preservesLimitsOfShape_discrete_op_comp_preadditiveYoneda_obj (F : C ⥤ D) (Y : D)
    (α : Type v) [PreservesColimitsOfShape (Discrete α) F] :
    PreservesLimitsOfShape (Discrete α) (F.op ⋙ preadditiveYoneda.obj Y) :=
  have := preservesLimitsOfShape_op (Discrete α) F
  inferInstance

/-- An isomorphism `Hom_C(-, X) ≅ Hom_D(F -, Y)` of `AddCommGrpCat`-valued functors puts `Y` in
the domain of definition of the partial right adjoint of `F`, which is phrased with the
`Type`-valued Yoneda embedding: `Hom_C(-, X) ⋙ forget AddCommGrpCat` *is* `yoneda.obj X`. -/
private lemma rightAdjointObjIsDefined_of_iso_preadditiveYoneda [Preadditive C]
    {F : C ⥤ D} {Y : D} {X : C}
    (e : preadditiveYoneda.obj X ≅ F.op ⋙ preadditiveYoneda.obj Y) :
    F.rightAdjointObjIsDefined Y :=
  Functor.IsRepresentable.mk' (X := X)
    (show yoneda.obj X ≅ F.op ⋙ yoneda.obj Y from
      Functor.isoWhiskerRight e (forget AddCommGrpCat))

end Yoneda

section Adjoint

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v} D']
  [HasZeroObject D] [HasZeroObject D'] [Preadditive D] [Preadditive D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']

/-- An exact functor of pretriangulated categories which has a right adjoint has an exact one:
the right adjoint carries a unique shift structure compatible with the adjunction, and for it
the adjunction is triangulated. This is [Stacks, Tag 0A8D]. -/
@[sga "4 XVII 2.2.13.1" "special case", sga "4½ Etat_0 2.6.7" "partial"]
private lemma exists_isTriangulated_rightAdjoint_of_isLeftAdjoint (F : D ⥤ D') [F.CommShift ℤ]
    [F.IsTriangulated] [F.IsLeftAdjoint] :
    ∃ (G : D' ⥤ D) (adj : F ⊣ G) (_ : G.CommShift ℤ), adj.IsTriangulated := by
  let adj : F ⊣ F.rightAdjoint := Adjunction.ofIsLeftAdjoint F
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  exact ⟨F.rightAdjoint, adj, inferInstance, Adjunction.IsTriangulated.mk' adj⟩

variable [IsTriangulated D] [HasCoproducts.{v} D]

/-- Under the hypotheses of [Stacks, Tag 0A8G], the partial right adjoint of `F` is defined at
every object `Y` of `D'`: the cohomological functor `W ↦ Hom_{D'}(F W, Y)` transforms direct sums
into products, hence is represented by an object of `D` by Brown representability
[Stacks, Tag 0A8F], and being represented is exactly what being in the domain of definition of the
partial right adjoint means. -/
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

/-- Let `D` be a triangulated category with arbitrary direct sums which is compactly generated,
i.e. there is a family `E : ι → D` of compact objects (each `preadditiveCoyoneda.obj (op (E i))`
preserves direct sums) whose direct sum generates `D` (the only objects right orthogonal to all
shifts of the `E i` are the zero objects). Let `F : D ⥤ D'` be an exact functor of triangulated
categories which transforms direct sums into direct sums. Then `F` has a right adjoint `G`,
which is again exact: the adjunction `F ⊣ G` is a triangulated adjunction for a (unique)
`Functor.CommShift ℤ` structure on `G`. -/
@[stacks 0A8G, sga "4 XVII 2.2.13.1" "Triangulated case"]
public theorem exists_isTriangulated_rightAdjoint_of_compactlyGenerated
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

end CategoryTheory.Pretriangulated

end

end

section

@[expose] public section

universe w w' v u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated.Opposite

namespace CategoryTheory.Pretriangulated

section Yoneda

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v} D']

/-- The functor `Hom(-, Y) : Dᵒᵖ ⥤ AddCommGrpCat` transforms limits of any size into limits: it
does so after applying the forgetful functor to types, where it is `yoneda.obj Y`, and the
forgetful functor of `AddCommGrpCat` reflects limits of every shape. -/
@[sga "2 IV 1.2" "Forward implication"]
private lemma preservesLimitsOfSize_preadditiveYoneda_obj [Preadditive D] (Y : D) :
    PreservesLimitsOfSize.{w', w} (preadditiveYoneda.obj Y) where
  preservesLimitsOfShape {J _} :=
    have : PreservesLimitsOfShape J (preadditiveYoneda.obj Y ⋙ forget AddCommGrpCat) :=
      (inferInstance : PreservesLimitsOfShape J (yoneda.obj Y))
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget AddCommGrpCat)

/-- If `F` transforms `α`-indexed direct sums into direct sums, then the contravariant functor
`W ↦ Hom_{D'}(F W, Y)` transforms them into products: an `α`-indexed direct sum in `D` is a
`Discrete α`-indexed product in `Dᵒᵖ`, which `F.op` transforms into a product because `Discrete α`
is its own opposite, and `Hom_{D'}(-, Y)` transforms products of any size into products. -/
private lemma preservesLimitsOfShape_discrete_op_comp_preadditiveYoneda_obj' [Preadditive D']
    (F : D ⥤ D') (Y : D') (α : Type w') [PreservesColimitsOfShape (Discrete α) F] :
    PreservesLimitsOfShape (Discrete α) (F.op ⋙ preadditiveYoneda.obj Y) :=
  have := preservesLimitsOfShape_op (Discrete α) F
  have := preservesLimitsOfSize_preadditiveYoneda_obj.{w', w'} Y
  inferInstance

end Yoneda

section Adjunction

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v} D']
  [HasZeroObject D] [HasZeroObject D'] [Preadditive D] [Preadditive D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']

/-- An exact functor of pretriangulated categories which has a right adjoint has an exact one:
the right adjoint carries a unique shift structure compatible with the adjunction, and for it
the adjunction is triangulated. This is [Stacks, Tag 0A8D]. -/
@[sga "4 XVII 2.2.13.1" "special case", sga "4½ Etat_0 2.6.7" "partial"]
private alias exists_isTriangulated_rightAdjoint_of_isLeftAdjoint' :=
  exists_isTriangulated_rightAdjoint_of_isLeftAdjoint

end Adjunction

section BrownRepresentability

variable {D : Type u} {D' : Type u'} [Category.{v} D] [Category.{v} D']
  [HasZeroObject D] [HasZeroObject D'] [Preadditive D] [Preadditive D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D'] [IsTriangulated D] [HasCoproducts.{max w v} D]

/-- Under the hypotheses of [Stacks, Tag 0GYH], the partial right adjoint of `F` is defined at
every object `Y` of `D'`: the cohomological functor `W ↦ Hom_{D'}(F W, Y)` transforms direct sums
into products, hence is represented by an object of `D` by weak Brown representability
[Stacks, Tag 0GYG], and being represented is exactly what being in the domain of definition of the
partial right adjoint means. -/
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
    preservesLimitsOfShape_discrete_op_comp_preadditiveYoneda_obj' F Y J
  obtain ⟨X, ⟨e⟩⟩ := exists_iso_preadditiveYoneda_of_generating_of_factorsThroughSigma
    E hE hE' (F.op ⋙ preadditiveYoneda.obj Y)
  exact rightAdjointObjIsDefined_of_iso_preadditiveYoneda e

/-- Let `D` be a triangulated category with direct sums and let `E : ι → D` be a family of
objects satisfying conditions (1) and (2) of weak Brown representability
[Stacks, Tag 0GYG]: every nonzero object of `D` receives a nonzero morphism from some `E i`, and
every morphism from some `E i` to a countable direct sum `∐ X`, `X : ℕ → D`, factors through a
direct sum `∐ fun n ↦ E (j n)` of members of the family via a direct sum of morphisms
`E (j n) ⟶ X n`. Let `F : D ⥤ D'` be an exact functor of triangulated categories which transforms
direct sums into direct sums. Then `F` has a right adjoint `G`, which is again exact: the
adjunction `F ⊣ G` is a triangulated adjunction for a (unique) `Functor.CommShift ℤ` structure
on `G`. -/
@[stacks 0GYH, sga "4 XVII 2.2.13.1" "Triangulated case"]
public theorem exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma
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
  exists_isTriangulated_rightAdjoint_of_isLeftAdjoint' F

end BrownRepresentability

end CategoryTheory.Pretriangulated

end

end
