/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction.Data
public import Preliminaries.MoreOnAlgebra.HomComplex.HomologyMap
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle
public import Preliminaries.Tags.StacksAttribute
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
import Preliminaries.DerivedCategories.DerivedCategory.HomToInjectiveSingle
import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveHomotopy
import Preliminaries.MoreOnAlgebra.HomComplex.TensorHomComparison
import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorToComplex

/-!
# Derived Hom of modules

Let `R` be a commutative ring.  The derived tensor product of `D(R)` has an internal Hom: if `P` is
a K-flat complex and `I` a K-injective one, then `Hom^•(P, I)` represents the maps `X ⊗ᴸ P ⟶ I`.
All naturalities and comparisons follow from this universal property.

## Main definitions

* `DCAG.DerivedHom.derivedHomAdjunction`: the tensor–Hom adjunction of `D(R)`, with its comparisons
  with complexes, for modules in the universe of `R`.
* `DCAG.DerivedHom.derivedHomAdjunctionULift`: the same for modules in a larger universe, over
  `ULift R`.
* `DCAG.DerivedHom.derivedHomCurrying`: the isomorphism `RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M)`.

## Main results

* `DCAG.DerivedHom.derivedHomAdjunction_tensorAssoc_comparison`: the associator is that of
  complexes.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A65](https://stacks.math.columbia.edu/tag/0A65)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor MonoidalCategory CochainComplex DerivedCategory
open DCAG.TorAmplitudeTriangle (DerivedCat)
open CochainComplex.DerivedTensor
open DCAG.HomComplex.TensorHomMap (precomp postcomp Phi)
open DCAG.HomComplex.MonoidalClosed (tensorHomEquiv tensorHomEquiv_eq evaluation
  whiskerRight_postcomp_evaluation whiskerRight_precomp_evaluation_assoc)

universe u v w

namespace DCAG.DerivedHom

/-! ### An internal Hom from evaluation maps -/

section OfEvaluation

variable {D : Type*} [Category* D] {T : D × D ⥤ D} {H : D → D → D}
  (ev : ∀ L M, T.obj (H L M, L) ⟶ M)
  (hev : ∀ X L M, Function.Bijective fun f : X ⟶ H L M ↦
    T.map ((f, 𝟙 L) : (X, L) ⟶ (H L M, L)) ≫ ev L M)

/-- The transpose of a map `X ⊗ L ⟶ M`. -/
private def transpose {X L M : D} : (X ⟶ H L M) ≃ (T.obj (X, L) ⟶ M) :=
  Equiv.ofBijective _ (hev X L M)

private lemma transpose_apply {X L M : D} (f : X ⟶ H L M) :
    transpose ev hev f = T.map ((f, 𝟙 L) : (X, L) ⟶ (H L M, L)) ≫ ev L M := rfl

private lemma pair_map_comp {X Y Z X' Y' Z' : D} (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y')
    (g' : Y' ⟶ Z') :
    T.map ((f ≫ g, f' ≫ g') : (X, X') ⟶ (Z, Z')) =
      T.map ((f, f') : (X, X') ⟶ (Y, Y')) ≫ T.map ((g, g') : (Y, Y') ⟶ (Z, Z')) :=
  T.map_comp ((f, f') : (X, X') ⟶ (Y, Y')) ((g, g') : (Y, Y') ⟶ (Z, Z'))

private lemma transpose_comp {X X' L M : D} (g : X' ⟶ X) (f : X ⟶ H L M) :
    transpose ev hev (g ≫ f) =
      T.map ((g, 𝟙 L) : (X', L) ⟶ (X, L)) ≫ transpose ev hev f := by
  rw [transpose_apply, transpose_apply, ← Category.assoc, ← pair_map_comp, Category.comp_id]

/-- The map `H(L, M) ⟶ H(L', M')` of maps `L' ⟶ L` and `M ⟶ M'`. -/
private def homMap {L L' M M' : D} (f : L' ⟶ L) (g : M ⟶ M') : H L M ⟶ H L' M' :=
  (transpose ev hev).symm (T.map ((𝟙 _, f) : (H L M, L') ⟶ (H L M, L)) ≫ ev L M ≫ g)

private lemma transpose_comp_homMap {X L L' M M' : D} (a : X ⟶ H L M) (f : L' ⟶ L) (g : M ⟶ M') :
    transpose ev hev (a ≫ homMap ev hev f g) =
      T.map ((𝟙 X, f) : (X, L') ⟶ (X, L)) ≫ transpose ev hev a ≫ g := by
  rw [transpose_comp, homMap, Equiv.apply_symm_apply, transpose_apply, Category.assoc,
    ← Category.assoc, ← Category.assoc (T.map _), ← pair_map_comp, ← pair_map_comp]
  simp

private lemma homMap_comp {L L' L'' M M' M'' : D} (f : L' ⟶ L) (f' : L'' ⟶ L') (g : M ⟶ M')
    (g' : M' ⟶ M'') :
    homMap ev hev (f' ≫ f) (g ≫ g') = homMap ev hev f g ≫ homMap ev hev f' g' := by
  apply (transpose ev hev).injective
  rw [transpose_comp_homMap, homMap, homMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Category.assoc, Category.assoc, ← Category.assoc (T.map _) (T.map _), ← pair_map_comp,
    Category.comp_id]

/-- The internal Hom, as a functor. -/
private def homFunctor : Dᵒᵖ × D ⥤ D where
  obj X := H X.1.unop X.2
  map f := homMap ev hev f.1.unop f.2
  map_id X := (transpose ev hev).injective <| by
    rw [← Category.id_comp (homMap ..), transpose_comp_homMap]
    exact (congrArg (· ≫ _) (T.map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  map_comp f g := homMap_comp ev hev f.1.unop g.1.unop f.2 g.2

end OfEvaluation

/-- Every object of the derived category of a category with enough injectives and exact countable
products is represented by a K-injective complex. -/
lemma exists_kInjective_model {C : Type u} [Category.{v} C] [Abelian C]
    [EnoughInjectives C] [Limits.HasProductsOfShape ℕ C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasDerivedCategory.{w} C] (X : DerivedCategory C) :
    ∃ I : CochainComplex C ℤ, I.IsKInjective ∧ Nonempty (DerivedCategory.Q.obj I ≅ X) := by
  obtain ⟨I, f, hf, hI⟩ := exists_quasiIso_isKInjective (Q.objPreimage X)
  exact ⟨I, hI, ⟨(asIso (Q.map f)).symm ≪≫ Q.objObjPreimageIso X⟩⟩

/-! ### Derived Hom on complexes -/

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The evaluation `Hom^•(L, M) ⊗ᴸ L ⟶ M` in the derived category. -/
private def derivedEvaluation (L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedTensorPair R).obj (Q.obj (HomComplexR R L M), Q.obj L) ⟶ Q.obj M :=
  toTensorComplex _ L ≫ Q.map (evaluation L M)

private lemma map_derivedEvaluation {X L M : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : X ⟶ HomComplexR R L M) :
    (derivedTensorPair R).map ((Q.map f, 𝟙 _) :
        (Q.obj X, Q.obj L) ⟶ (Q.obj (HomComplexR R L M), Q.obj L)) ≫ derivedEvaluation L M =
      toTensorComplex X L ≫ Q.map (tensorHomEquiv X L M f) := by
  rw [derivedEvaluation, ← Q.map_id, toTensorComplex_naturality_assoc, ← Q.map_comp,
    tensorHomEquiv_eq, tensorHom_id]

private lemma derivedEvaluation_bijective_obj {L I : CochainComplex (ModuleCat.{u} R) ℤ}
    (hL : L.KFlat) [I.IsKInjective] (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    Function.Bijective fun f : Q.obj K ⟶ Q.obj (HomComplexR R L I) ↦
      (derivedTensorPair R).map ((f, 𝟙 _) : (Q.obj K, Q.obj L) ⟶ (Q.obj _, Q.obj L)) ≫
        derivedEvaluation L I := by
  have := homComplex_isKInjective_of_kFlat L I hL
  have := isIso_toTensorComplex K hL
  refine ⟨fun f f' h ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := Q_map_surjective_of_isKInjective _ _ f
    obtain ⟨f', rfl⟩ := Q_map_surjective_of_isKInjective _ _ f'
    dsimp only at h
    rw [map_derivedEvaluation, map_derivedEvaluation, cancel_epi] at h
    obtain ⟨h⟩ := nonempty_homotopy_homMap (HomComplex.Currying.curryIso K L I).inv
      (homotopyOfQMapEq h)
    have e := (tensorHomEquiv K L I).symm_apply_apply
    exact DerivedCategory.Q_map_eq_of_homotopy _ (e f ▸ e f' ▸ h)
  · obtain ⟨h, hh⟩ := Q_map_surjective_of_isKInjective _ _ (inv (toTensorComplex K L) ≫ g)
    refine ⟨Q.map ((tensorHomEquiv K L I).symm h), ?_⟩
    dsimp only
    rw [map_derivedEvaluation, Equiv.apply_symm_apply, hh, IsIso.hom_inv_id_assoc]

/-- If `L` is K-flat and `I` is K-injective, then `Hom^•(L, I)` represents the maps out of
`X ⊗ᴸ L`. -/
private lemma derivedEvaluation_bijective {L I : CochainComplex (ModuleCat.{u} R) ℤ}
    (hL : L.KFlat) [I.IsKInjective] (X : DerivedCat R) :
    Function.Bijective fun f : X ⟶ Q.obj (HomComplexR R L I) ↦
      (derivedTensorPair R).map ((f, 𝟙 _) : (X, Q.obj L) ⟶ (Q.obj _, Q.obj L)) ≫
        derivedEvaluation L I := by
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (Q.obj K ≅ X) := ⟨_, ⟨Q.objObjPreimageIso X⟩⟩
  have h := (((derivedTensorPair R).mapIso (e.prod (Iso.refl (Q.obj L)))).homFromEquiv
    (Z := Q.obj I)).bijective.comp ((derivedEvaluation_bijective_obj hL K (I := I)).comp
      (e.symm.homFromEquiv (Z := Q.obj (HomComplexR R L I))).bijective)
  refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mp h
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (derivedTensorPair_map_comp _ _ _ _).trans ?_
  simp

/-- Any two objects of `D(R)` have an internal Hom. -/
private lemma exists_evaluation (L M : DerivedCat R) :
    ∃ (H : DerivedCat R) (ev : (derivedTensorPair R).obj (H, L) ⟶ M), ∀ X, Function.Bijective
      fun f : X ⟶ H ↦ (derivedTensorPair R).map ((f, 𝟙 L) : (X, L) ⟶ (H, L)) ≫ ev := by
  obtain ⟨P, f, hP, _, hf, _⟩ := KFlat.exists_kFlat_resolution.{u, u} (Q.objPreimage L)
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_kInjective_model M
  let a : Q.obj P ≅ L := asIso (Q.map f) ≪≫ Q.objObjPreimageIso L
  refine ⟨Q.obj (HomComplexR R P I), (derivedTensorPair R).map ((𝟙 _, a.inv) :
    (_, L) ⟶ (_, Q.obj P)) ≫ derivedEvaluation P I ≫ e.hom, fun X ↦ ?_⟩
  have h := (e.homToEquiv (Z := (derivedTensorPair R).obj (X, L))).bijective.comp
    ((((derivedTensorPair R).mapIso ((Iso.refl X).prod a)).homFromEquiv
      (Z := Q.obj I)).bijective.comp (derivedEvaluation_bijective hP X (I := I)))
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mp h
  simp

/-- The internal Hom of `D(R)`. -/
private def derivedHomObj (L M : DerivedCat R) : DerivedCat R := (exists_evaluation L M).choose

/-- The evaluation of `derivedHomObj`. -/
private def derivedHomEv (L M : DerivedCat R) :
    (derivedTensorPair R).obj (derivedHomObj L M, L) ⟶ M :=
  (exists_evaluation L M).choose_spec.choose

private lemma derivedHomEv_bijective (X L M : DerivedCat R) :
    Function.Bijective fun f : X ⟶ derivedHomObj L M ↦ (derivedTensorPair R).map
      ((f, 𝟙 L) : (X, L) ⟶ (derivedHomObj L M, L)) ≫ derivedHomEv L M :=
  (exists_evaluation L M).choose_spec.choose_spec X

/-- The bijection `Hom(K, RHom(L, M)) ≅ Hom(K ⊗ᴸ L, M)`. -/
private def derivedHomEquiv (K L M : DerivedCat R) :
    (K ⟶ derivedHomObj L M) ≃+ ((derivedTensorPair R).obj (K, L) ⟶ M) :=
  { transpose derivedHomEv derivedHomEv_bijective with
    map_add' := fun a b ↦ (congrArg (· ≫ _) (derivedTensorPair_map_add_left a b L)).trans
      (Preadditive.add_comp _ _ _ _ _ _) }

variable (R) in
/-- The tensor–Hom adjunction of `D(R)`. -/
private def adjunction : DerivedHomAdjunction R where
  tensor := derivedTensorPair R
  tensorAssoc := derivedTensorPairAssoc
  tensorSwap K L := ((derivedTensorProductKoszulBraiding R).iso.app K).app L
  tensorAssoc_naturality := derivedTensorPairAssoc_naturality
  tensorSwap_naturality := derivedTensorPair_braiding_naturality
  hom := homFunctor derivedHomEv derivedHomEv_bijective
  homEquiv := derivedHomEquiv
  homEquiv_naturality_left f a :=
    transpose_comp derivedHomEv derivedHomEv_bijective f a
  homEquiv_dinaturality {_ _ _ M} g a :=
    (transpose_comp_homMap derivedHomEv derivedHomEv_bijective a g (𝟙 M)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
  homEquiv_naturality_right {K L _ _} g a :=
    (transpose_comp_homMap derivedHomEv derivedHomEv_bijective a (𝟙 L) g).trans
      ((congrArg (· ≫ _) (derivedTensorPair_map_id K L)).trans (Category.id_comp _))

/-- The map `Hom^•(L, I) ⟶ RHom(L, I)`. -/
private def toDerivedHom (L I : CochainComplex (ModuleCat.{u} R) ℤ) :
    Q.obj (HomComplexR R L I) ⟶ (adjunction R).hom.obj (Opposite.op (Q.obj L), Q.obj I) :=
  ((adjunction R).homEquiv _ _ _).symm (derivedEvaluation L I)

private lemma homEquiv_toDerivedHom (L I : CochainComplex (ModuleCat.{u} R) ℤ) :
    (adjunction R).homEquiv _ _ _ (toDerivedHom L I) = derivedEvaluation L I :=
  AddEquiv.apply_symm_apply _ _

private lemma toDerivedHom_naturality {L L' I I' : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : L' ⟶ L) (g : I ⟶ I') :
    Q.map (precomp R L' L I f ≫ postcomp R L' I I' g) ≫ toDerivedHom L' I' =
      toDerivedHom L I ≫ (adjunction R).hom.map ((Q.map f).op, Q.map g) := by
  apply ((adjunction R).homEquiv _ _ _).injective
  rw [(adjunction R).homEquiv_naturality_left, homEquiv_toDerivedHom]
  have h := (adjunction R).homEquiv_comp_hom_map (𝟙 _) (Q.map f) (Q.map g) (toDerivedHom L I)
  rw [Category.id_comp, homEquiv_toDerivedHom] at h
  refine (map_derivedEvaluation _).trans (Eq.trans ?_ h.symm)
  have h' := toTensorComplex_naturality (𝟙 (HomComplexR R L I)) f
  rw [Q.map_id] at h'
  refine Eq.trans ?_ (congrArg (· ≫ Q.map (evaluation L I) ≫ Q.map g) h'.symm |>.trans (by
    rw [derivedEvaluation, Category.assoc]
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))
  rw [Category.assoc, ← Q.map_comp, ← Q.map_comp, tensorHomEquiv_eq, comp_whiskerRight,
    Category.assoc, whiskerRight_postcomp_evaluation, whiskerRight_precomp_evaluation_assoc,
    id_tensorHom]

private lemma isIso_toDerivedHom (L I : CochainComplex (ModuleCat.{u} R) ℤ) [I.IsKInjective] :
    IsIso (toDerivedHom L I) := by
  have H {P : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat) : IsIso (toDerivedHom P I) := by
    refine isIso_iff_yoneda_map_bijective _ |>.2 fun X ↦ ?_
    refine (Function.Bijective.of_comp_iff' ((adjunction R).homEquiv X _ _).bijective _).1 ?_
    refine (congrArg _ (funext fun f ↦ ?_)).mp (derivedEvaluation_bijective hP X (I := I))
    exact ((congrArg (_ ≫ ·) (homEquiv_toDerivedHom P I)).symm.trans
      ((adjunction R).homEquiv_naturality_left f _).symm)
  obtain ⟨P, f, hP, _, hf, _⟩ := KFlat.exists_kFlat_resolution.{u, u} L
  have := H hP
  have := Construction.precomp_quasiIso_of_isKInjective (I := I) f
  have h := toDerivedHom_naturality f (𝟙 I)
  have : IsIso (Q.map f) := inferInstance
  have : IsIso ((adjunction R).hom.map (((Q.map f).op, Q.map (𝟙 I)) :
      (Opposite.op (Q.obj L), Q.obj I) ⟶ (Opposite.op (Q.obj P), Q.obj I))) :=
    ((adjunction R).hom.mapIso ((asIso (Q.map f)).op.prod (Q.mapIso (Iso.refl I)))).isIso_hom
  have : IsIso (Q.map (precomp R P L I f ≫ postcomp R P I I (𝟙 I))) := by
    rw [HomComplex.TensorHomMap.postcomp_id, Category.comp_id]
    infer_instance
  exact IsIso.of_isIso_fac_right h.symm

/-! ### The comparisons with complexes -/

/-- `K ⊗ᴸ L ≅ K ⊗ L` for K-flat `L`. -/
private def tensorComparison : Model.tensorSource R ⋙ (adjunction R).tensor ≅
    Model.tensorToDerived R :=
  NatIso.ofComponents
    (fun X ↦ @asIso _ _ _ _ (toTensorComplex X.1 X.2.1) (isIso_toTensorComplex X.1 X.2.2))
    fun f ↦ toTensorComplex_naturality f.1 f.2.hom

/-- `RHom(L, I) ≅ Hom^•(L, I)` for K-injective `I`. -/
private def homComparison : Model.homSource R ⋙ (adjunction R).hom ≅ Model.homToDerived R :=
  (NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ (toDerivedHom X.1.unop X.2.1)
      (@isIso_toDerivedHom R _ _ X.1.unop X.2.1 X.2.2))
    fun f ↦ toDerivedHom_naturality f.1.unop f.2.hom :
      Model.homToDerived R ≅ Model.homSource R ⋙ (adjunction R).hom).symm

private lemma assoc_derivedEvaluation (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedTensorPairAssoc (Q.obj (HomComplexR R L M)) (Q.obj K) (Q.obj (HomComplexR R K L))).hom ≫
      (derivedTensorPair R).map ((𝟙 _,
        (((derivedTensorProductKoszulBraiding R).iso.app _).app _).hom ≫ derivedEvaluation K L) :
          (_, (derivedTensorPair R).obj (Q.obj K, _)) ⟶ (_, Q.obj L)) ≫
        derivedEvaluation L M =
      (derivedTensorPair R).map ((toTensorComplex (HomComplexR R L M) K, 𝟙 _) :
          (_, Q.obj (HomComplexR R K L)) ⟶ (_, _)) ≫
        toTensorComplex _ (HomComplexR R K L) ≫
          Q.map (tensorHomEquiv _ _ M (DCAG.HomComplex.chainEvaluation K L M)) := by
  let := Koszul.koszulSymmetric R
  have h : (((derivedTensorProductKoszulBraiding R).iso.app _).app _).hom ≫ derivedEvaluation K L =
      toTensorComplex K (HomComplexR R K L) ≫
        Q.map ((β_ K (HomComplexR R K L)).hom ≫ evaluation K L) := by
    rw [derivedEvaluation, braiding_toTensorComplex_assoc, Q.map_comp]
  have h' := toTensorComplex_naturality (𝟙 (HomComplexR R L M))
    ((β_ K (HomComplexR R K L)).hom ≫ evaluation K L)
  rw [Q.map_id] at h'
  rw [h, derivedTensorPair_map_id_comp, derivedEvaluation, Category.assoc, reassoc_of% h',
    derivedAssociatorIso_toTensorComplex_assoc, ← Q.map_comp, ← Q.map_comp,
    DCAG.HomComplex.chainEvaluation, Equiv.apply_symm_apply, id_tensorHom]

private lemma map_internalCurryMor (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (adjunction R).tensor.map (show (_, Q.obj K) ⟶ ((adjunction R).hom.obj (_, _), Q.obj K) from
        (toDerivedHom L M, 𝟙 _)) ≫
        (adjunction R).internalCurryMor (Q.obj K) (Q.obj L) (Q.obj M) ≫
          (adjunction R).hom.map (show (Opposite.op ((adjunction R).hom.obj (_, _)), Q.obj M) ⟶
            (_, Q.obj M) from ((toDerivedHom K L).op, 𝟙 _)) =
      toTensorComplex (HomComplexR R L M) K ≫ Q.map (DCAG.HomComplex.chainEvaluation K L M) ≫
        toDerivedHom (HomComplexR R K L) M := by
  apply ((adjunction R).homEquiv _ _ _).injective
  refine ((adjunction R).homEquiv_internalCurryMor _ _).trans ?_
  rw [homEquiv_toDerivedHom, homEquiv_toDerivedHom]
  refine (assoc_derivedEvaluation K L M).trans (Eq.trans ?_
    ((adjunction R).homEquiv_naturality_left _ _).symm)
  exact congrArg (_ ≫ ·) ((map_derivedEvaluation _).symm.trans ((congrArg (_ ≫ ·)
    (homEquiv_toDerivedHom _ M)).symm.trans ((adjunction R).homEquiv_naturality_left _ _).symm))

private lemma internalCurryMor_eq (d : DerivedHomAdjunction R) {K L M A B : DerivedCat R}
    (a : d.hom.obj (Opposite.op L, M) ≅ A) (b : d.hom.obj (Opposite.op K, L) ≅ B)
    {f : d.tensor.obj (A, K) ⟶ d.hom.obj (Opposite.op B, M)}
    (h : d.tensor.map (show (A, K) ⟶ (d.hom.obj (Opposite.op L, M), K) from (a.inv, 𝟙 K)) ≫
      d.internalCurryMor K L M ≫ d.hom.map (show (Opposite.op (d.hom.obj (Opposite.op K, L)), M) ⟶
        (Opposite.op B, M) from (b.inv.op, 𝟙 M)) = f) :
    d.internalCurryMor K L M =
      d.tensor.map (show (d.hom.obj (Opposite.op L, M), K) ⟶ (A, K) from (a.hom, 𝟙 K)) ≫ f ≫
        d.hom.map (show (Opposite.op B, M) ⟶ (Opposite.op (d.hom.obj (Opposite.op K, L)), M) from
          (b.hom.op, 𝟙 M)) := by
  rw [← h]
  simp only [Category.assoc, d.tensor_map_comp_assoc, d.hom_map_comp_hom_map, Iso.hom_inv_id,
    Category.comp_id, d.tensor_map_id, Category.id_comp]
  exact ((congrArg (_ ≫ ·) (d.hom.map_id _)).trans (Category.comp_id _)).symm

/-- The tensor–Hom adjunction of `D(R)`, with its comparisons with complexes. -/
@[stacks 0A63, no_expose]
def derivedHomAdjunction : DerivedHomData R where
  toDerivedHomAdjunction := adjunction R
  tensorComparison := tensorComparison
  homComparison := homComparison
  tensorSwap_comparison K L _ _ := braiding_toTensorComplex K L
  homEquiv_symm_map_eq K L I hL _ h := by
    apply ((adjunction R).homEquiv _ _ _).injective
    refine (AddEquiv.apply_symm_apply _ _).trans (Eq.trans ?_
      ((adjunction R).homEquiv_naturality_left _ (toDerivedHom L I)).symm)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (homEquiv_toDerivedHom L I)).trans
      (map_derivedEvaluation _)).symm
    rw [HomComplex.MonoidalClosed.tensorHomEquiv_naturality_right,
      HomComplex.MonoidalClosed.tensorHomEquiv_Phi, Category.id_comp]
    rfl
  internalCurryMor_comparison K L M hK _ _ := by
    refine (internalCurryMor_eq (adjunction R)
      (homComparison.app (Opposite.op L, ⟨M, inferInstance⟩))
      (homComparison.app (Opposite.op K, ⟨L, inferInstance⟩))
      (map_internalCurryMor K L M)).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- The associator of the derived tensor product is that of complexes on K-flat complexes. -/
theorem derivedHomAdjunction_tensorAssoc_comparison {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (P K T : CochainComplex (ModuleCat.{u} R) ℤ)
    (_ : P.KFlat) (hK : K.KFlat) (hT : T.KFlat) (hKT : (K ⊗ T).KFlat) :
    let d := derivedHomAdjunction (R := R)
    (d.tensorAssoc (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj K)
      (DerivedCategory.Q.obj T)).hom ≫
      d.tensor.map (𝟙 (DerivedCategory.Q.obj P), (d.tensorIso K T hT).hom) ≫
      (d.tensorIso P (K ⊗ T) hKT).hom =
    d.tensor.map ((d.tensorIso P K hK).hom, 𝟙 (DerivedCategory.Q.obj T)) ≫
      (d.tensorIso (P ⊗ K) T hT).hom ≫ DerivedCategory.Q.map (α_ P K T).hom := by
  exact derivedAssociatorIso_toTensorComplex P K T

/-- `derivedHomAdjunction` for `R`-modules in a larger universe, as modules over `ULift R`.  An
abbreviation, so that the lemmas on `derivedHomAdjunction` apply. -/
abbrev derivedHomAdjunctionULift {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} (ULift.{v} R))] :
    DerivedHomData (ULift.{v} R) :=
  derivedHomAdjunction

/-! ### Currying -/

/-- An isomorphism `RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M)` that is natural and agrees with that of
complexes and with the tensor–Hom adjunction. -/
structure DerivedHomCurrying {R : Type u} [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (d : DerivedHomData R) where
  /-- The isomorphism. -/
  iso (K L M : DerivedCategory (ModuleCat R)) :
    d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M)) ≅
      d.hom.obj (Opposite.op (d.tensor.obj (K, L)), M)
  /-- It is natural in `K`. -/
  naturality_left {K K' L M : DerivedCategory (ModuleCat R)} (f : K' ⟶ K) :
    d.hom.map (f.op, 𝟙 (d.hom.obj (Opposite.op L, M))) ≫ (iso K' L M).hom =
      (iso K L M).hom ≫
        d.hom.map ((d.tensor.map (f, 𝟙 L)).op, 𝟙 M)
  /-- It is natural in `L`. -/
  naturality_middle {K L L' M : DerivedCategory (ModuleCat R)} (f : L' ⟶ L) :
    d.hom.map
          (𝟙 (Opposite.op K), d.hom.map (f.op, 𝟙 M)) ≫
        (iso K L' M).hom =
      (iso K L M).hom ≫
        d.hom.map ((d.tensor.map (𝟙 K, f)).op, 𝟙 M)
  /-- It is natural in `M`. -/
  naturality_right {K L M M' : DerivedCategory (ModuleCat R)} (f : M ⟶ M') :
    d.hom.map
          (𝟙 (Opposite.op K), d.hom.map (𝟙 (Opposite.op L), f)) ≫
        (iso K L M').hom =
      (iso K L M).hom ≫
        d.hom.map (𝟙 (Opposite.op (d.tensor.obj (K, L))), f)
  /-- For K-flat `L` and K-injective `M`, it is that of Hom complexes. -/
  representative_comparison (K L I : CochainComplex (ModuleCat R) ℤ) (hL : L.KFlat)
      [I.IsKInjective] :
    letI := homComplex_isKInjective_of_kFlat L I hL
    (iso (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
        (DerivedCategory.Q.obj I)).hom ≫
      d.hom.map ((d.tensorIso K L hL).inv.op, 𝟙 (DerivedCategory.Q.obj I)) ≫
      (d.homIso (HomologicalComplex.tensorObj K L) I).hom =
    d.hom.map (𝟙 (Opposite.op (DerivedCategory.Q.obj K)), (d.homIso L I).hom) ≫
      (d.homIso K (CochainComplex.HomComplexR R L I)).hom ≫
      DerivedCategory.Q.map (DCAG.HomComplex.Currying.curryIso K L I).hom
  /-- On maps from `R` it is the tensor–Hom adjunction. -/
  comparison (K L M : DerivedCategory (ModuleCat R))
      (a : K ⟶ d.hom.obj (Opposite.op L, M)) :
    let U := DerivedCategory.Q.obj (𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (d.tensorUnitLeft (d.tensor.obj (K, L))).inv ≫
      d.homEquiv U (d.tensor.obj (K, L)) M
        ((d.homEquiv U K (d.hom.obj (Opposite.op L, M))).symm
            ((d.tensorUnitLeft K).hom ≫ a) ≫ (iso K L M).hom) =
      d.homEquiv K L M a

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
private lemma kFlat_tensorObj {P P' : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat)
    (hP' : P'.KFlat) : (P ⊗ P').KFlat :=
  fun A hA ↦ HomologicalComplex.Acyclic.of_iso (α_ A P P') (hP' _ (hP _ hA))

private lemma assoc_tensorUnitLeft_obj (d : DerivedHomData R)
    (P P' : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) (hP' : P'.KFlat)
    (hPP : (P ⊗ P').KFlat)
    (h : (d.tensorAssoc (Q.obj (𝟙_ _)) (Q.obj P) (Q.obj P')).hom ≫
        d.tensor.map (𝟙 (Q.obj (𝟙_ _)), (d.tensorIso P P' hP').hom) ≫
          (d.tensorIso (𝟙_ _) (P ⊗ P') hPP).hom =
      d.tensor.map ((d.tensorIso (𝟙_ _) P hP).hom, 𝟙 (Q.obj P')) ≫
        (d.tensorIso (𝟙_ _ ⊗ P) P' hP').hom ≫ Q.map (α_ (𝟙_ _) P P').hom) :
    (d.tensorAssoc (Q.obj (𝟙_ _)) (Q.obj P) (Q.obj P')).hom ≫
        (d.tensorUnitLeft (d.tensor.obj (Q.obj P, Q.obj P'))).hom =
      d.tensor.map (show (d.tensor.obj (Q.obj (𝟙_ _), Q.obj P), Q.obj P') ⟶ (Q.obj P, Q.obj P') from
        ((d.tensorUnitLeft (Q.obj P)).hom, 𝟙 _)) := by
  have h₁ := d.tensorIso_naturality (λ_ P).hom (𝟙 P') hP' hP'
  have h₂ := d.tensor_map_comp (d.tensorIso (𝟙_ _) P hP).hom (𝟙 (Q.obj P')) (Q.map (λ_ P).hom) (𝟙 _)
  rw [Q.map_id] at h₁
  rw [Category.comp_id, d.tensorUnitLeft_comparison] at h₂
  rw [← cancel_mono (d.tensorIso P P' hP').hom, Category.assoc, ← d.tensorUnitLeft_naturality,
    ← d.tensorUnitLeft_comparison _ hPP, reassoc_of% h, ← Q.map_comp, ← h₂, Category.assoc]
  refine congrArg (_ ≫ ·) (Eq.trans (congrArg (_ ≫ Q.map ·) ?_) h₁.symm)
  rw [tensorHom_id, leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

/-- The left unitor of `K ⊗ᴸ L` is that of `K`, tensored with `L`. -/
private lemma assoc_tensorUnitLeft (d : DerivedHomData R) {K L K' L' : DerivedCat R} (e : K' ≅ K)
    (e' : L' ≅ L)
    (h : (d.tensorAssoc (Q.obj (𝟙_ _)) K' L').hom ≫ (d.tensorUnitLeft (d.tensor.obj (K', L'))).hom =
      d.tensor.map (show (d.tensor.obj (Q.obj (𝟙_ _), K'), L') ⟶ (K', L') from
        ((d.tensorUnitLeft K').hom, 𝟙 L'))) :
    (d.tensorAssoc (Q.obj (𝟙_ _)) K L).hom ≫ (d.tensorUnitLeft (d.tensor.obj (K, L))).hom =
      d.tensor.map (show (d.tensor.obj (Q.obj (𝟙_ _), K), L) ⟶ (K, L) from
        ((d.tensorUnitLeft K).hom, 𝟙 L)) := by
  have h₁ := d.tensorAssoc_naturality (𝟙 (Q.obj (𝟙_ _))) e.hom e'.hom
  refine (cancel_epi (d.tensor.mapIso
    ((d.tensor.mapIso ((Iso.refl (Q.obj (𝟙_ _))).prod e)).prod e')).hom).1 ?_
  change d.tensor.map (show (d.tensor.obj (Q.obj (𝟙_ _), K'), L') ⟶ (d.tensor.obj (_, K), L) from
    (d.tensor.map (show (Q.obj (𝟙_ _), K') ⟶ (_, K) from (𝟙 _, e.hom)), e'.hom)) ≫ _ =
      d.tensor.map (show (d.tensor.obj (Q.obj (𝟙_ _), K'), L') ⟶ (d.tensor.obj (_, K), L) from
        (d.tensor.map (show (Q.obj (𝟙_ _), K') ⟶ (_, K) from (𝟙 _, e.hom)), e'.hom)) ≫ _
  rw [reassoc_of% h₁, d.tensorUnitLeft_naturality, reassoc_of% h, d.tensor_map_comp,
    d.tensor_map_comp, d.tensorUnitLeft_naturality, Category.comp_id, Category.id_comp]

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
private lemma tensorHomEquiv_curryIso_hom (K L I : CochainComplex (ModuleCat.{u} R) ℤ) :
    (α_ _ K L).hom ≫ tensorHomEquiv _ (K ⊗ L) I (HomComplex.Currying.curryIso K L I).hom =
      evaluation K (HomComplexR R L I) ▷ L ≫ evaluation L I := by
  have h := DCAG.HomComplex.TensorHomComparison.tensorHomEquiv_curryIso
    (𝟙 (HomComplexR R K (HomComplexR R L I)))
  rw [Category.id_comp, tensorHomEquiv_eq (𝟙 _), id_whiskerRight, Category.id_comp] at h
  rw [h, tensorHomEquiv_eq]

private lemma derivedEvaluation_comp (K L I : CochainComplex (ModuleCat.{u} R) ℤ) :
    (derivedTensorPair R).map ((derivedEvaluation K (HomComplexR R L I), 𝟙 (Q.obj L)) :
        ((derivedTensorPair R).obj (_, _), _) ⟶ (_, _)) ≫ derivedEvaluation L I =
      (derivedTensorPairAssoc _ (Q.obj K) (Q.obj L)).hom ≫
        (derivedTensorPair R).map ((𝟙 _, toTensorComplex K L) :
          (_, (derivedTensorPair R).obj (_, _)) ⟶ (_, _)) ≫ toTensorComplex _ (K ⊗ L) ≫
            Q.map (tensorHomEquiv _ (K ⊗ L) I (HomComplex.Currying.curryIso K L I).hom) := by
  have h := toTensorComplex_naturality (evaluation K (HomComplexR R L I)) (𝟙 L)
  rw [Q.map_id] at h
  rw [derivedAssociatorIso_toTensorComplex_assoc, ← Q.map_comp, tensorHomEquiv_curryIso_hom,
    derivedEvaluation, derivedTensorPair_map_comp_id, derivedEvaluation, Category.assoc,
    reassoc_of% h, Q.map_comp, tensorHom_id]

private lemma toDerivedHom_curryIso (K L I : CochainComplex (ModuleCat.{u} R) ℤ) :
    toDerivedHom K (HomComplexR R L I) ≫
        (adjunction R).hom.map (show (Opposite.op (Q.obj K), _) ⟶ (Opposite.op (Q.obj K),
          (adjunction R).hom.obj (_, _)) from (𝟙 _, toDerivedHom L I)) ≫
        ((adjunction R).curryIso _ _ _).hom =
      Q.map (HomComplex.Currying.curryIso K L I).hom ≫ toDerivedHom (K ⊗ L) I ≫
        (adjunction R).hom.map (show (_, Q.obj I) ⟶
          (Opposite.op ((adjunction R).tensor.obj (Q.obj K, Q.obj L)), Q.obj I) from
            ((toTensorComplex K L).op, 𝟙 _)) := by
  apply ((adjunction R).homEquiv _ _ _).injective
  rw [(adjunction R).homEquiv_comp_hom_map_comp_curryIso, homEquiv_toDerivedHom,
    homEquiv_toDerivedHom, Iso.inv_comp_eq]
  refine (derivedEvaluation_comp K L I).trans (congrArg (_ ≫ ·) ?_)
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (((congrArg _ (Category.assoc _ _ _).symm).trans
    ((adjunction R).homEquiv_dinaturality _ _)).symm)
  exact (map_derivedEvaluation _).symm.trans ((congrArg (_ ≫ ·)
    (homEquiv_toDerivedHom _ I)).symm.trans ((adjunction R).homEquiv_naturality_left _ _).symm)

private lemma comp_hom_map_eq (d : DerivedHomAdjunction R) {K L M H A B T : DerivedCat R}
    (a : d.hom.obj (Opposite.op K, H) ≅ A) (b : d.hom.obj (Opposite.op L, M) ≅ H)
    (c : d.hom.obj (Opposite.op T, M) ≅ B) (t : d.tensor.obj (K, L) ≅ T) {f : A ⟶ B}
    {g : d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M)) ⟶
      d.hom.obj (Opposite.op (d.tensor.obj (K, L)), M)}
    (h : a.inv ≫ d.hom.map (show (Opposite.op K, H) ⟶ (Opposite.op K, d.hom.obj (Opposite.op L, M))
        from (𝟙 _, b.inv)) ≫ g =
      f ≫ c.inv ≫ d.hom.map (show (Opposite.op T, M) ⟶ (Opposite.op (d.tensor.obj (K, L)), M) from
        (t.hom.op, 𝟙 M))) :
    g ≫ d.hom.map (show (Opposite.op (d.tensor.obj (K, L)), M) ⟶ (Opposite.op T, M) from
        (t.inv.op, 𝟙 M)) ≫ c.hom =
      d.hom.map (show (Opposite.op K, d.hom.obj (Opposite.op L, M)) ⟶ (Opposite.op K, H) from
        (𝟙 _, b.hom)) ≫ a.hom ≫ f := by
  let β := d.hom.mapIso ((Iso.refl (Opposite.op K)).prod b)
  let τ := d.hom.mapIso (t.op.prod (Iso.refl M))
  change a.inv ≫ β.inv ≫ g = f ≫ c.inv ≫ τ.hom at h
  change g ≫ τ.inv ≫ c.hom = β.hom ≫ a.hom ≫ f
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq] at h
  simp [h]

/-- **Stacks 0A65**.  The isomorphism `RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M)`. -/
@[stacks 0A65, no_expose, sga "6 I 7.4" "affine case, 1st iso", sga "7 VIII 1.1" "(1.1.2) in D(R)"]
def derivedHomCurrying {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedHomCurrying (derivedHomAdjunction (R := R)) where
  iso := derivedHomAdjunction.curryIso
  naturality_left {K K' L M} f := by
    have h := derivedHomAdjunction.curryIso_naturality f (𝟙 L) (𝟙 M)
    rwa [show derivedHomAdjunction.hom.map (show (Opposite.op L, M) ⟶ (Opposite.op L, M) from
      ((𝟙 L).op, 𝟙 M)) = 𝟙 _ from derivedHomAdjunction.hom.map_id _] at h
  naturality_middle f := derivedHomAdjunction.curryIso_naturality (𝟙 _) f (𝟙 _)
  naturality_right {K L M M'} f := by
    have h := derivedHomAdjunction.curryIso_naturality (𝟙 K) (𝟙 L) f
    rwa [derivedHomAdjunction.tensor_map_id] at h
  representative_comparison K L I hL _ := by
    have := homComplex_isKInjective_of_kFlat L I hL
    exact comp_hom_map_eq _ (derivedHomAdjunction.homIso K _) (derivedHomAdjunction.homIso L I)
      (derivedHomAdjunction.homIso (K ⊗ L) I) (derivedHomAdjunction.tensorIso K L hL)
      (toDerivedHom_curryIso K L I)
  comparison K L M a := by
    obtain ⟨P, hP, ⟨e⟩⟩ := KFlat.exists_kFlat_representative.{u, u} K
    obtain ⟨P', hP', ⟨e'⟩⟩ := KFlat.exists_kFlat_representative.{u, u} L
    have h := assoc_tensorUnitLeft _ e e' (assoc_tensorUnitLeft_obj derivedHomAdjunction P P' hP hP'
      (kFlat_tensorObj hP hP') (derivedHomAdjunction_tensorAssoc_comparison _ P P'
        DerivedHomData.unit_kFlat hP hP' _))
    dsimp only
    rw [DerivedHomAdjunction.homEquiv_comp_curryIso, AddEquiv.apply_symm_apply,
      derivedHomAdjunction.homEquiv_naturality_left, ← h, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]

end DCAG.DerivedHom

end
