/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/PushedForwardTwistedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.Categories.Adjunction.PushedForwardBaseChange
public import Preliminaries.ModulesOnSites.Localization.LocalizedRepresentableSquare

/-!
# The base change map of right adjoints of the direct image

Let `Lf, Lg, Lf', Lg'` be the functors of a commutative square with right adjoints
`Rf, Rg, Rf', Rg'`, and let `Rf ⊣ a` and `Rf' ⊣ a'`. The comparison `σ : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg` has a
mate `ξ : a' ⋙ Rg' ⟶ Rg ⋙ a`. If `ξ` is an isomorphism, then the base change map
`β : a ⋙ Lg' ⟶ Lg ⋙ a'` is the mate of its inverse. The map `Rg'(β_K)` followed by `ξ` is given by
the map `B(a K, Lf J) ⟶ a(A(K, J))` for `J = Rg 𝟙'`.

## Main definitions

* `DCAG.CategoryTheory.BaseChange.composedPushforwardSquare`: the map `σ`
* `DCAG.CategoryTheory.BaseChange.rightAdjointSquare`: the map `ξ`
* `DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange`: the base change map `β`
* `DCAG.CategoryTheory.BaseChange.rightAdjointTensorComparison`: the map `B(a K, Lf H) ⟶ a(A(K, H))`

## Main results

* `DCAG.CategoryTheory.BaseChange.map_rightAdjointBaseChange_comp_counit`: the transpose of `β`
  under `Rf' ⊣ a'`
* `DCAG.CategoryTheory.BaseChange.isIso_rightAdjointSquare`: `ξ` is an isomorphism if the base
  change map of the direct image is
* `DCAG.CategoryTheory.BaseChange.unitProjection_comp_map_rightAdjointBaseChange_comp`: the formula
  for `Rg'(β_K)`
* `DCAG.CategoryTheory.BaseChange.isIso_map_rightAdjointBaseChange`: `Rg'(β_K)` is an isomorphism if
  the map `B(a K, Lf J) ⟶ a(A(K, J))` is

## References

* [Stacks Project, Tag 0AA8](https://stacks.math.columbia.edu/tag/0AA8)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace DCAG.CategoryTheory.BaseChange

open DCAG.AffineProjectionFormula

variable {S : Type*} {T : Type*} {S' : Type*} {T' : Type*}
  [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Rg : S' ⥤ S} {Lg' : T ⥤ T'} {Rg' : T' ⥤ T} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (adjg : Lg ⊣ Rg) (adjg' : Lg' ⊣ Rg')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  {a : S ⥤ T} {a' : S' ⥤ T'} (adja : Rf ⊣ a) (adja' : Rf' ⊣ a')

/-- The natural transformation `σ : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg`: the conjugate of the isomorphism
`Lg ⋙ Lf' ⟶ Lf ⋙ Lg'`. -/
def composedPushforwardSquare : TwoSquare Rg' Rf' Rf Rg :=
  conjugateEquiv (adjf.comp adjg') (adjg.comp adjf') (squareCompositeIso eg ef).hom

/-- The comparison `σ` of the composite pushforwards is an isomorphism. -/
instance : IsIso (composedPushforwardSquare adjf adjf' adjg adjg' eg ef) := by
  unfold composedPushforwardSquare; infer_instance

/-- `σ` is the inverse of the comparison `ψ = pushforwardSquare`. -/
theorem pushforwardSquare_comp_composedPushforwardSquare :
    pushforwardSquare adjf adjf' adjg adjg' eg ef ≫
      (composedPushforwardSquare adjf adjf' adjg adjg' eg ef) = 𝟙 _ :=
  conjugateEquiv_comm _ _ (Iso.hom_inv_id _)

/-- The base change map of pushforward along pullback is the inverse mate of `σ`. -/
theorem mateEquiv_symm_composedPushforwardSquare :
    (mateEquiv adjg' adjg).symm (composedPushforwardSquare adjf adjf' adjg adjg' eg ef) =
      twoSquare adjf adjf' eg ef :=
  (Equiv.symm_apply_eq _).2 (iterated_mateEquiv_conjugateEquiv adjf adjf' adjg adjg' _).symm

/-- The mate `ξ : a' ⋙ Rg' ⟶ Rg ⋙ a` of `σ` under `Rf' ⊣ a'` and `Rf ⊣ a`. -/
def rightAdjointSquare : TwoSquare a' Rg Rg' a :=
  mateEquiv adja' adja (composedPushforwardSquare adjf adjf' adjg adjg' eg ef)

/-- `σ` is the mate of the base change map of pushforward along pullback. -/
theorem composedPushforwardSquare_eq_mateEquiv :
    composedPushforwardSquare adjf adjf' adjg adjg' eg ef =
      mateEquiv adjg' adjg (twoSquare adjf adjf' eg ef) := by
  rw [← mateEquiv_symm_composedPushforwardSquare, Equiv.apply_symm_apply]

/-- The natural transformation `ξ` is the conjugate of the base change map of the direct image under
the composite adjunctions `Lg' ⋙ Rf' ⊣ a' ⋙ Rg'` and `Rf ⋙ Lg ⊣ Rg ⋙ a`. -/
theorem rightAdjointSquare_natTrans_eq :
    (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja') =
      conjugateEquiv (adjg'.comp adja') (adja.comp adjg) (twoSquare adjf adjf' eg ef) := by
  rw [rightAdjointSquare, composedPushforwardSquare_eq_mateEquiv,
    ← iterated_mateEquiv_conjugateEquiv]

/-- If the base change map of the direct image is an isomorphism, then so is `ξ`. -/
instance isIso_rightAdjointSquare [IsIso (twoSquare adjf adjf' eg ef)] :
    IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja') := by
  rw [rightAdjointSquare_natTrans_eq]; infer_instance

variable [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')]

/-- The base change map `β : a ⋙ Lg' ⟶ Lg ⋙ a'` of the right adjoints: the inverse mate of `ξ⁻¹`
under `Lg ⊣ Rg` and `Lg' ⊣ Rg'`. -/
def rightAdjointBaseChange : TwoSquare a Lg Lg' a' :=
  (mateEquiv adjg adjg').symm
    (TwoSquare.mk _ _ _ _
      (inv (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')))

/-- The base change map `β` is the mate of the inverse of the base change map of the direct image
under `Rf ⊣ a` and `Rf' ⊣ a'`. -/
theorem rightAdjointBaseChange_eq [IsIso (twoSquare adjf adjf' eg ef)] :
    rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja' =
      mateEquiv adja adja' (TwoSquare.mk _ _ _ _ (inv (twoSquare adjf adjf' eg ef))) := by
  apply (mateEquiv adjg adjg').injective
  rw [rightAdjointBaseChange, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (iterated_mateEquiv_conjugateEquiv adja adja' adjg' adjg _).symm
  change inv (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja') =
    conjugateEquiv (adja.comp adjg) (adjg'.comp adja') (inv (twoSquare adjf adjf' eg ef))
  rw [← cancel_epi (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja'),
    IsIso.hom_inv_id, rightAdjointSquare_natTrans_eq]
  exact (conjugateEquiv_comm _ _ (IsIso.inv_hom_id _)).symm

/-- The transpose of `β_K` under `Rf' ⊣ a'` is the inverse of the base change map of the direct
image at `a K` followed by `Lg` of the counit of `Rf ⊣ a`. -/
theorem map_rightAdjointBaseChange_comp_counit [IsIso (twoSquare adjf adjf' eg ef)]
    (K : S) :
    Rf'.map ((rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K) ≫
        adja'.counit.app (Lg.obj K) =
      (inv (twoSquare adjf adjf' eg ef)).app (a.obj K) ≫ Lg.map (adja.counit.app K) := by
  rw [rightAdjointBaseChange_eq, mateEquiv_counit]

section Tensor

variable (A : S × S ⥤ S) (A' : S' × S' ⥤ S') (B : T × T ⥤ T) (B' : T' × T' ⥤ T')
  (αf : A ⋙ Lf ⟶ Lf.prod Lf ⋙ B) (αf' : A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ B')
  (αg : A ⋙ Lg ⟶ Lg.prod Lg ⋙ A') (αg' : B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ B')
  (o' : S') (ρ' : Functor.prod' (𝟭 S') ((Functor.const S').obj o') ⋙ A' ⟶ 𝟭 S')
  (o'' : T') (ρ'' : Functor.prod' (𝟭 T') ((Functor.const T').obj o'') ⋙ B' ⟶ 𝟭 T')
  (u : Lf'.obj o' ⟶ o'')

/-- The map `B(a K, Lf H) ⟶ a(A(K, H))`: the transpose under `Rf ⊣ a` of the inverse of the
projection formula map followed by the counit in the first factor. -/
def rightAdjointTensorComparison (K H : S)
    [IsIso (adjunctionTensorMap adjf A B αf (a.obj K) H)] :
    B.obj (a.obj K, Lf.obj H) ⟶ a.obj (A.obj (K, H)) :=
  adja.homEquiv _ _ (inv (adjunctionTensorMap adjf A B αf (a.obj K) H) ≫
    A.map (adja.counit.app K ×ₘ 𝟙 H))

omit [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')] in
/-- `Rf` of the two-variable comparison followed by the counit is the inverse projection-formula map
followed by the counit in the first factor. -/
private theorem map_rightAdjointTensorComparison_comp_counit (K H : S)
    [IsIso (adjunctionTensorMap adjf A B αf (a.obj K) H)] :
    Rf.map (rightAdjointTensorComparison adjf adja A B αf K H) ≫
      adja.counit.app (A.obj (K, H)) =
      inv (adjunctionTensorMap adjf A B αf (a.obj K) H) ≫
        A.map (adja.counit.app K ×ₘ 𝟙 H) := by
  rw [rightAdjointTensorComparison]
  exact (adja.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

omit [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')] in
/-- `Rf` of `Φ'` through `Φ` and the base change map of pushforward along pullback. -/
private theorem map_unitProjection_eq (K : S)
    [IsIso (adjunctionTensorMap adjf A B αf (a.obj K) (Rg.obj o'))]
    [IsIso (transposedUnitBaseChange adjg adjg' eg ef o' o'' u)]
    (hsq : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' (Rf.obj (a.obj K))
      (Rg.obj o'))
    (hunit : ∀ X : S', αf'.app (X, o') ≫ B'.map (𝟙 (Lf'.obj X) ×ₘ u) ≫ ρ''.app (Lf'.obj X) =
      Lf'.map (ρ'.app X)) :
    Rf.map (unitProjection adjg' B' B αg' o'' ρ'' (a.obj K)) =
      Rf.map (B.map (𝟙 (a.obj K) ×ₘ inv (transposedUnitBaseChange adjg adjg' eg ef o' o'' u))) ≫
        inv (adjunctionTensorMap adjf A B αf (a.obj K) (Rg.obj o')) ≫
        unitProjection adjg A' A αg o' ρ' (Rf.obj (a.obj K)) ≫
        Rg.map (map adjf adjf' eg ef (a.obj K)) ≫
        (pushforwardSquare adjf adjf' adjg adjg' eg ef).app (Lg'.obj (a.obj K)) := by
  have hIB := unitProjection_comp_map_comp_pushforwardSquare adjf adjf' adjg adjg' eg ef A A' B B'
    αf αf' αg αg' o' ρ' o'' ρ'' u (a.obj K) hsq hunit
  have hτ : B.map (𝟙 (a.obj K) ×ₘ inv (transposedUnitBaseChange adjg adjg' eg ef o' o'' u)) ≫
      B.map (𝟙 (a.obj K) ×ₘ transposedUnitBaseChange adjg adjg' eg ef o' o'' u) = 𝟙 _ := by
    rw [← B.map_comp, prod_comp, Category.id_comp, IsIso.inv_hom_id, ← CategoryTheory.prod_id,
      B.map_id]
  rw [hIB, IsIso.inv_hom_id_assoc, CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp_assoc, hτ, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- The transpose of a morphism followed by the base change map of the right adjoints and the
comparison of these adjoints. -/
private theorem map_comp_map_comp_rightAdjointSquare_comp_counit (K : S)
    [IsIso (twoSquare adjf adjf' eg ef)] {X : T} (f : X ⟶ Rg'.obj (Lg'.obj (a.obj K))) :
    Rf.map (f ≫ Rg'.map ((rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K) ≫
        (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja').app (Lg.obj K)) ≫
        adja.counit.app (Rg.obj (Lg.obj K)) =
      Rf.map f ≫ (composedPushforwardSquare adjf adjf' adjg adjg' eg ef).app (Lg'.obj (a.obj K)) ≫
        Rg.map ((inv (twoSquare adjf adjf' eg ef)).app (a.obj K) ≫
          Lg.map (adja.counit.app K)) := by
  have hξ := mateEquiv_counit adja' adja (composedPushforwardSquare adjf adjf' adjg adjg' eg ef)
    (Lg.obj K)
  have hσ := (composedPushforwardSquare adjf adjf' adjg adjg' eg ef).naturality
    ((rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K)
  rw [← map_rightAdjointBaseChange_comp_counit adjf adjf' adjg adjg' eg ef adja adja' K,
    Rg.map_comp]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_map] at hξ hσ ⊢
  rw [← reassoc_of% hσ]
  exact congrArg (fun g ↦ Rf.map f ≫ Rf.map (Rg'.map _) ≫ g) hξ

omit [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')] in
/-- The composite of `Φ'`, of `Rg'(β_K)` and of `ξ` is the composite of `τ⁻¹` in the second factor,
of the map `B(a K, Lf J) ⟶ a(A(K, J))` and of `a(Φ)`. -/
theorem unitProjection_comp_map_rightAdjointBaseChange_comp (K : S)
    [IsIso (twoSquare adjf adjf' eg ef)]
    [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')]
    [IsIso (adjunctionTensorMap adjf A B αf (a.obj K) (Rg.obj o'))]
    [IsIso (transposedUnitBaseChange adjg adjg' eg ef o' o'' u)]
    (hsq : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' (Rf.obj (a.obj K))
      (Rg.obj o'))
    (hunit : ∀ X : S', αf'.app (X, o') ≫ B'.map (𝟙 (Lf'.obj X) ×ₘ u) ≫ ρ''.app (Lf'.obj X) =
      Lf'.map (ρ'.app X)) :
    unitProjection adjg' B' B αg' o'' ρ'' (a.obj K) ≫
        Rg'.map ((rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K) ≫
          (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja').app (Lg.obj K) =
      B.map (𝟙 (a.obj K) ×ₘ inv (transposedUnitBaseChange adjg adjg' eg ef o' o'' u)) ≫
        rightAdjointTensorComparison adjf adja A B αf K (Rg.obj o') ≫
          a.map (unitProjection adjg A' A αg o' ρ' K) := by
  apply (adja.homEquiv _ _).symm.injective
  have hψσ := congrArg (fun t ↦ t.app (Lg'.obj (a.obj K)))
    (pushforwardSquare_comp_composedPushforwardSquare adjf adjf' adjg adjg' eg ef)
  simp only [NatTrans.comp_app, NatTrans.id_app] at hψσ
  have hΦ : A.map (adja.counit.app K ×ₘ 𝟙 (Rg.obj o')) ≫ unitProjection adjg A' A αg o' ρ' K =
      unitProjection adjg A' A αg o' ρ' (Rf.obj (a.obj K)) ≫ Rg.map (Lg.map (adja.counit.app K)) :=
    unitProjection_naturality adjg A' A αg o' ρ' (adja.counit.app K)
  have hC := map_rightAdjointTensorComparison_comp_counit adjf adja A B αf K (Rg.obj o')
  have key := map_unitProjection_eq adjf adjf' adjg adjg' eg ef A A' B B' αf αf' αg αg' o' ρ' o''
    ρ'' u K hsq hunit
  have hbc : map adjf adjf' eg ef (a.obj K) ≫
      (inv (twoSquare adjf adjf' eg ef)).app (a.obj K) = 𝟙 _ := by
    rw [NatIso.isIso_inv_app]
    exact IsIso.hom_inv_id ((twoSquare adjf adjf' eg ef).app _)
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  rw [map_comp_map_comp_rightAdjointSquare_comp_counit adjf adjf' adjg adjg' eg ef adja adja', key]
  simp only [Category.assoc, Functor.comp_obj]
  rw [reassoc_of% hψσ, Functor.map_comp, ← Rg.map_comp_assoc, hbc, Rg.map_id,
    Category.id_comp, ← hΦ, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, ← Functor.comp_map a Rf, adja.counit.naturality, Functor.id_map,
    reassoc_of% hC]

omit [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')] in
/-- If `Φ'` at `a K`, `Φ` at `K`, the map `B(a K, Lf J) ⟶ a(A(K, J))` and `τ` are isomorphisms, then
so is `Rg'(β_K)`. -/
theorem isIso_map_rightAdjointBaseChange (K : S)
    [IsIso (twoSquare adjf adjf' eg ef)]
    [IsIso (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja')]
    [IsIso (adjunctionTensorMap adjf A B αf (a.obj K) (Rg.obj o'))]
    [IsIso (transposedUnitBaseChange adjg adjg' eg ef o' o'' u)]
    [IsIso (unitProjection adjg' B' B αg' o'' ρ'' (a.obj K))]
    [IsIso (unitProjection adjg A' A αg o' ρ' K)]
    [IsIso (rightAdjointTensorComparison adjf adja A B αf K (Rg.obj o'))]
    (hsq : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' (Rf.obj (a.obj K))
      (Rg.obj o'))
    (hunit : ∀ X : S', αf'.app (X, o') ≫ B'.map (𝟙 (Lf'.obj X) ×ₘ u) ≫ ρ''.app (Lf'.obj X) =
      Lf'.map (ρ'.app X)) :
    IsIso (Rg'.map ((rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K)) := by
  have h := unitProjection_comp_map_rightAdjointBaseChange_comp adjf adjf' adjg adjg' eg ef adja
    adja' A A' B B' αf αf' αg αg' o' ρ' o'' ρ'' u K hsq hunit
  have : IsIso (B.map (𝟙 (a.obj K) ×ₘ inv (transposedUnitBaseChange adjg adjg' eg ef o' o'' u))) :=
    have : IsIso (𝟙 (a.obj K) ×ₘ inv (transposedUnitBaseChange adjg adjg' eg ef o' o'' u)) :=
      (isIso_prod_iff (C := T) (D := T)).2 ⟨inferInstance, inferInstance⟩
    inferInstance
  have h1 : IsIso (unitProjection adjg' B' B αg' o'' ρ'' (a.obj K) ≫
      Rg'.map ((rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K) ≫
        (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja').app (Lg.obj K)) := by
    rw [h]; infer_instance
  have h2 : IsIso (Rg'.map ((rightAdjointBaseChange adjf adjf' adjg adjg' eg ef adja adja').app K) ≫
      (rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja').app (Lg.obj K)) :=
    IsIso.of_isIso_comp_left (unitProjection adjg' B' B αg' o'' ρ'' (a.obj K)) _
  exact IsIso.of_isIso_comp_right _
    ((rightAdjointSquare adjf adjf' adjg adjg' eg ef adja adja').app (Lg.obj K))

end Tensor

end DCAG.CategoryTheory.BaseChange
