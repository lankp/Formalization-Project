/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Biduality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedEvaluation

/-!
# Biduality for a derived tensor-Hom adjunction

The biduality `K ⟶ RHom(RHom(K, ω), ω)` is an isomorphism if the homothety `1 ⟶ RHom(ω, ω)` and the
evaluation `RHom(ω, ω) ⊗ K ⟶ RHom(RHom(K, ω), ω)` are. Over a ring `A` with modules in a larger
universe this is read off over `ULift A`.

That the homothety is an isomorphism for a dualizing complex is in
`Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.Homothety`.

## Main results

* `DCAG.DerivedHom.DerivedHomAdjunction.isIso_of_naturality_of_iso`: a natural family of evaluations
  is an isomorphism on isomorphic objects at the same time
* `DCAG.DerivedHom.isIso_internalCurryMor_of_truncLE_pseudoCoherent`: a criterion for the evaluation
  to be an isomorphism
* `DCAG.DerivedHom.DerivedHomAdjunction.evaluation_transport`, `Dualizing.bidualityMor_transport`:
  the evaluation and the biduality under an equivalence of derived categories
* `Dualizing.isIso_bidualityMor`: the statement above
* `Dualizing.isIso_derivedHomothety_of_quasiIso`: the homothety is an isomorphism if a morphism of
  complexes is a quasi-isomorphism
* `Dualizing.isIso_dualizingBidualityMor_of_truncLE_pseudoCoherent`: the biduality over `A`

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A69](https://stacks.math.columbia.edu/tag/0A69)
* [Stacks Project, Tag 0A67](https://stacks.math.columbia.edu/tag/0A67)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A62](https://stacks.math.columbia.edu/tag/0A62)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.DerivedHom

namespace DerivedHomAdjunction

section Naturality

universe u v w

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {d : DerivedHomAdjunction R}

/-- The functor `RHom` takes two isomorphisms to an isomorphism. -/
theorem isIso_hom_map {X X' : (DerivedCategory (ModuleCat.{v} R))ᵒᵖ}
    {Y Y' : DerivedCategory (ModuleCat.{v} R)} (f : X ⟶ X') (g : Y ⟶ Y')
    [IsIso f] [IsIso g] :
    IsIso (d.hom.map (X := (X, Y)) (Y := (X', Y')) (f, g)) := by
  have : IsIso (show (X, Y) ⟶ (X', Y') from (f, g)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  infer_instance

/-- Let `ev : RHom(L, M) ⊗ K ⟶ RHom(RHom(K, L), M)` be a family of morphisms that is natural in the
three objects. If `ev` is an isomorphism on `K`, `L`, `M`, then it is one on isomorphic objects. -/
theorem isIso_of_naturality_of_iso
    (ev : ∀ K L M : DerivedCategory (ModuleCat.{v} R),
      d.tensor.obj (d.hom.obj (Opposite.op L, M), K) ⟶
        d.hom.obj (Opposite.op (d.hom.obj (Opposite.op K, L)), M))
    (hleft : ∀ {K K' L M : DerivedCategory (ModuleCat.{v} R)} (f : K ⟶ K'),
      d.tensor.map (𝟙 (d.hom.obj (Opposite.op L, M)), f) ≫ ev K' L M =
        ev K L M ≫ d.hom.map ((d.hom.map (f.op, 𝟙 L)).op, 𝟙 M))
    (hmiddle : ∀ {K L L' M : DerivedCategory (ModuleCat.{v} R)} (f : L ⟶ L'),
      d.tensor.map (d.hom.map (f.op, 𝟙 M), 𝟙 K) ≫ ev K L M =
        ev K L' M ≫ d.hom.map ((d.hom.map (𝟙 (Opposite.op K), f)).op, 𝟙 M))
    (hright : ∀ {K L M M' : DerivedCategory (ModuleCat.{v} R)} (f : M ⟶ M'),
      d.tensor.map (d.hom.map (𝟙 (Opposite.op L), f), 𝟙 K) ≫ ev K L M' =
        ev K L M ≫ d.hom.map (𝟙 (Opposite.op (d.hom.obj (Opposite.op K, L))), f))
    {K K' L L' M M' : DerivedCategory (ModuleCat.{v} R)}
    (iK : K ≅ K') (iL : L ≅ L') (iM : M ≅ M') (h : IsIso (ev K L M)) :
    IsIso (ev K' L' M') := by
  have : ∀ {X X' : (DerivedCategory (ModuleCat.{v} R))ᵒᵖ} {Y Y' : DerivedCategory (ModuleCat.{v} R)}
      (f : X ⟶ X') (g : Y ⟶ Y') [IsIso f] [IsIso g],
      IsIso (d.hom.map (X := (X, Y)) (Y := (X', Y')) (f, g)) := fun f g _ _ ↦ isIso_hom_map f g
  have key : ∀ {A B C D : DerivedCategory (ModuleCat.{v} R)} {a : A ⟶ B} {x : B ⟶ C}
      {y : A ⟶ D} {b : D ⟶ C}, IsIso a → IsIso b → a ≫ x = y ≫ b → (IsIso x ↔ IsIso y) := by
    intro A B C D a x y b _ _ hab
    rw [← isIso_comp_left_iff a, hab, isIso_comp_right_iff]
  have hK : IsIso (ev K' L M) :=
    (key (isIso_tensor_map _ _) (isIso_hom_map _ _) (hleft iK.hom)).2 h
  have hL : IsIso (ev K' L' M) :=
    (key (isIso_tensor_map _ _) (isIso_hom_map _ _) (hmiddle iL.hom)).1 hK
  exact (key (isIso_tensor_map _ _) (isIso_hom_map _ _) (hright iM.hom)).2 hL

/-- If the evaluation `RHom(L, M) ⊗ K ⟶ RHom(RHom(K, L), M)` is an isomorphism, then it is one on
isomorphic objects. -/
theorem isIso_internalCurryMor_of_iso
    {K K' L L' M M' : DerivedCategory (ModuleCat.{v} R)}
    (iK : K ≅ K') (iL : L ≅ L') (iM : M ≅ M')
    (h : IsIso (d.internalCurryMor K L M)) :
    IsIso (d.internalCurryMor K' L' M') :=
  isIso_of_naturality_of_iso d.internalCurryMor
    (fun f ↦ d.internalCurryMor_naturality_left f)
    (fun f ↦ d.internalCurryMor_naturality_middle f)
    (fun f ↦ d.internalCurryMor_naturality_right f) iK iL iM h

end Naturality

end DerivedHomAdjunction

section Deexistentialize

universe u

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

/-- On a K-flat complex and two K-injective complexes, the evaluation map that
`exists_evaluationToIteratedDerivedHom` gives is `internalCurryMor`. -/
private theorem evaluationChoice_eq_internalCurryMor
    (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
    [L.IsKInjective] [M.IsKInjective] :
    Classical.choose (exists_evaluationToIteratedDerivedHom (R := R))
        (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj M) =
      (derivedHomAdjunction (R := R)).toDerivedHomAdjunction.internalCurryMor
        (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj M) :=
  ((Classical.choose_spec
      (exists_evaluationToIteratedDerivedHom (R := R))).2.2.2 K L M hK).symm.trans
    ((derivedHomAdjunction (R := R)).internalCurryMor_comparison K L M hK).symm

/-- If the evaluation map that `exists_evaluationToIteratedDerivedHom` gives is an isomorphism, then
so is `internalCurryMor`. -/
theorem isIso_internalCurryMor_of_isIso_evaluation
    (K L M : DerivedCategory (ModuleCat.{u} R))
    (h : IsIso (Classical.choose (exists_evaluationToIteratedDerivedHom (R := R)) K L M)) :
    IsIso ((derivedHomAdjunction (R := R)).toDerivedHomAdjunction.internalCurryMor K L M) := by
  obtain ⟨P, hP, ⟨iP⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative.{u, u} K
  obtain ⟨J, hJ, ⟨iJ⟩⟩ := exists_kInjective_model L
  obtain ⟨I, hI, ⟨iI⟩⟩ := exists_kInjective_model M
  have := hJ
  have := hI
  have hmodel : IsIso (Classical.choose (exists_evaluationToIteratedDerivedHom (R := R))
      (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj J) (DerivedCategory.Q.obj I)) :=
    DerivedHomAdjunction.isIso_of_naturality_of_iso
      (d := (derivedHomAdjunction (R := R)).toDerivedHomAdjunction)
      (Classical.choose (exists_evaluationToIteratedDerivedHom (R := R)))
      (Classical.choose_spec (exists_evaluationToIteratedDerivedHom (R := R))).1
      (Classical.choose_spec (exists_evaluationToIteratedDerivedHom (R := R))).2.1
      (Classical.choose_spec (exists_evaluationToIteratedDerivedHom (R := R))).2.2.1
      iP.symm iJ.symm iI.symm h
  rw [evaluationChoice_eq_internalCurryMor P J I hP] at hmodel
  exact DerivedHomAdjunction.isIso_internalCurryMor_of_iso iP iJ iI hmodel

/-- The evaluation `RHom_R(L, M) ⊗ K ⟶ RHom_R(RHom_R(K, L), M)` is an isomorphism if `L` and `M`
have finite injective dimension, `RHom_R(L, M)` has finite Tor dimension and the truncations
`τ_{≤ n} K` are pseudo-coherent ([Stacks, Tag 0A69]). -/
theorem isIso_internalCurryMor_of_truncLE_pseudoCoherent
    (K L M : DerivedCategory (ModuleCat.{u} R))
    (hL : DCAG.InjectiveDimension.HasFiniteInjectiveDimension L)
    (hM : DCAG.InjectiveDimension.HasFiniteInjectiveDimension M)
    (hTor :
      let D := derivedHomAdjunction (R := R)
      ∃ a b : ℤ, ∀ (N : ModuleCat R) (i : ℤ), i ∉ Set.Icc a b →
        Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj
          (D.tensor.obj
            (D.hom.obj (Opposite.op L, M),
              (DerivedCategory.singleFunctor (ModuleCat R) 0).obj N))))
    (hK : ∀ n : ℤ, DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.TStructure.t.truncLE n).obj K)) :
    IsIso ((derivedHomAdjunction (R := R)).toDerivedHomAdjunction.internalCurryMor K L M) :=
  isIso_internalCurryMor_of_isIso_evaluation K L M
    (evaluationToIteratedDerivedHom_isIso_of_truncLE_pseudoCoherent K L M hL hM hTor hK)

end Deexistentialize

section UnitObject

universe u₃ v₃ u₄ v₄

/-- The isomorphism `e⁻¹(e(X)) ≅ X` of an equivalence `e`. -/
def equivalenceUnitObjIso {C : Type u₃} {D : Type u₄} [Category.{v₃} C] [Category.{v₄} D]
    (e : C ≌ D) (X : C) : e.inverse.obj (e.functor.obj X) ≅ X := (e.unitIso.app X).symm

end UnitObject

namespace DerivedHomAdjunction

section Transport

universe u₁ v₁ w₁ u₂ v₂ w₂

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
    {S : Type u₂} [CommRing S] [HasDerivedCategory.{w₂} (ModuleCat.{v₂} S)]
    (d : DerivedHomAdjunction R)
    (e : DerivedCategory (ModuleCat.{v₁} R) ≌ DerivedCategory (ModuleCat.{v₂} S))
    [e.functor.Additive]

omit [e.functor.Additive] in
/-- The triangle identity of an equivalence. -/
private theorem counitInv_comp_map_unitObjIso (X : DerivedCategory (ModuleCat.{v₁} R)) :
    e.counitInv.app (e.functor.obj X) ≫ e.functor.map (equivalenceUnitObjIso e X).hom =
      𝟙 (e.functor.obj X) := by
  change e.counitInv.app (e.functor.obj X) ≫ e.functor.map (e.unitIso.inv.app X) = _
  rw [Equivalence.counitInv_app_functor, ← e.functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id]
  rfl

/-- The statement of `transportHomEquiv_symm_map` for the isomorphism from which the transported
adjunction is built. -/
private theorem transportHomEquiv_symm_map' (K L M : DerivedCategory (ModuleCat.{v₂} S))
    (g : d.tensor.obj (e.inverse.obj K, e.inverse.obj L) ⟶ e.inverse.obj M) :
    (d.transportHomEquiv e K L M).symm (e.functor.map g ≫ e.counitIso.hom.app M) =
      e.counitInv.app K ≫ e.functor.map
        ((d.homEquiv (e.inverse.obj K) (e.inverse.obj L) (e.inverse.obj M)).symm g) := by
  dsimp only [transportHomEquiv]
  rw [AddEquiv.symm_trans_apply, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    AddEquiv.symm_symm]
  simp only [Adjunction.homAddEquiv_apply, Adjunction.homEquiv_unit,
    Equivalence.toAdjunction_unit, Equivalence.symm_functor, Equivalence.symm_inverse,
    Equivalence.symm_unit]
  rw [Equivalence.unit_comp_inverse_map_counit e]

/-- Let an adjunction be transported along an equivalence. The transpose of the image of a morphism
`g` is the image of the transpose of `g`, up to the counit. -/
theorem transportHomEquiv_symm_map (K L M : DerivedCategory (ModuleCat.{v₂} S))
    (g : d.tensor.obj (e.inverse.obj K, e.inverse.obj L) ⟶ e.inverse.obj M) :
    ((d.transport e).homEquiv K L M).symm (e.functor.map g ≫ e.counitIso.hom.app M) =
      e.counitInv.app K ≫ e.functor.map
        ((d.homEquiv (e.inverse.obj K) (e.inverse.obj L) (e.inverse.obj M)).symm g) :=
  transportHomEquiv_symm_map' d e K L M g

/-- The transpose of `u ⊗ L`, followed by the evaluation, is `u`. -/
private theorem homEquiv_symm_tensorMap_evaluation
    {X L M : DerivedCategory (ModuleCat.{v₁} R)} (u : X ⟶ d.hom.obj (Opposite.op L, M)) :
    (d.homEquiv X L M).symm (d.tensor.map (X := (X, L))
        (Y := (d.hom.obj (Opposite.op L, M), L)) (u, 𝟙 L) ≫ d.evaluation L M) = u := by
  apply (d.homEquiv X L M).injective
  rw [AddEquiv.apply_symm_apply, DerivedHomAdjunction.evaluation,
    ← d.homEquiv_naturality_left, Category.comp_id]

/-- Let an adjunction be transported along an equivalence. The evaluation is the image of the
evaluation on the preimages, up to the unit and the counit. -/
theorem evaluation_transport (L M : DerivedCategory (ModuleCat.{v₂} S)) :
    (d.transport e).evaluation L M =
      e.functor.map (d.tensor.map
            (X := (e.inverse.obj (e.functor.obj
                (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M))),
              e.inverse.obj L))
            (Y := (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M),
              e.inverse.obj L))
            ((equivalenceUnitObjIso e
                (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M))).hom,
              𝟙 (e.inverse.obj L)) ≫
          d.evaluation (e.inverse.obj L) (e.inverse.obj M)) ≫
        e.counitIso.hom.app M := by
  have hid : ((d.transport e).homEquiv
        (e.functor.obj (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M))) L M).symm
        (e.functor.map (d.tensor.map
              (X := (e.inverse.obj (e.functor.obj
                  (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M))),
                e.inverse.obj L))
              (Y := (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M),
                e.inverse.obj L))
              ((equivalenceUnitObjIso e
                  (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M))).hom,
                𝟙 (e.inverse.obj L)) ≫
            d.evaluation (e.inverse.obj L) (e.inverse.obj M)) ≫
          e.counitIso.hom.app M) =
      𝟙 (e.functor.obj (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M))) := by
    rw [transportHomEquiv_symm_map, homEquiv_symm_tensorMap_evaluation]
    exact counitInv_comp_map_unitObjIso e _
  exact (congrArg (fun x ↦ (d.transport e).homEquiv
      (e.functor.obj (d.hom.obj (Opposite.op (e.inverse.obj L), e.inverse.obj M))) L M x)
    hid.symm).trans (AddEquiv.apply_symm_apply _ _)

end Transport

end DerivedHomAdjunction

end DCAG.DerivedHom

namespace Dualizing

open DCAG.DerivedHom

section AbstractCriterion

universe u₁ v₁ w₁

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
    (d : DerivedHomAdjunction R) (one : DerivedCategory (ModuleCat.{v₁} R))
    (lam : ∀ K : DerivedCategory (ModuleCat.{v₁} R), d.tensor.obj (one, K) ≅ K)

/-- The biduality `K ⟶ RHom(RHom(K, ω), ω)` is an isomorphism if the homothety of `ω` and the
evaluation `RHom(ω, ω) ⊗ K ⟶ RHom(RHom(K, ω), ω)` are. -/
theorem isIso_bidualityMor
    (hlam : DerivedHomAdjunction.IsUnitorNatural d one lam)
    (htri : ∀ K X : DerivedCategory (ModuleCat.{v₁} R),
      DerivedHomAdjunction.IsUnitorTriangleAt d one lam K X)
    (ω K : DerivedCategory (ModuleCat.{v₁} R))
    (hone : IsIso (derivedHomothety d one lam ω))
    (hcurry : IsIso (d.internalCurryMor K ω ω)) :
    IsIso (bidualityMor d ω K) := by
  have := hone
  have := hcurry
  have : IsIso (d.tensor.map (X := (one, K)) (Y := (d.hom.obj (Opposite.op ω, ω), K))
      (derivedHomothety d one lam ω, 𝟙 K)) := DerivedHomAdjunction.isIso_tensor_map _ _
  rw [bidualityMor_eq_internalCurryMor d one lam hlam htri ω K]
  exact inferInstanceAs (IsIso ((lam K).inv ≫ d.tensor.map (X := (one, K))
    (Y := (d.hom.obj (Opposite.op ω, ω), K)) (derivedHomothety d one lam ω, 𝟙 K) ≫ _))

/-- For a morphism `u : X ⟶ RHom(K, ω)`, the transpose of the exchange of `K` and `X`, followed by
`u ⊗ K` and the evaluation, is the biduality followed by `RHom(u, ω)`. -/
private theorem homEquiv_symm_tensorSwap_tensorMap_evaluation
    {X ω K : DerivedCategory (ModuleCat.{v₁} R)}
    (u : X ⟶ d.hom.obj (Opposite.op K, ω)) :
    (d.homEquiv K X ω).symm ((d.tensorSwap K X).hom ≫
        d.tensor.map (X := (X, K)) (Y := (d.hom.obj (Opposite.op K, ω), K)) (u, 𝟙 K) ≫
          d.evaluation K ω) =
      bidualityMor d ω K ≫ d.hom.map
        (X := (Opposite.op (d.hom.obj (Opposite.op K, ω)), ω))
        (Y := (Opposite.op X, ω)) (u.op, 𝟙 ω) := by
  apply (d.homEquiv K X ω).injective
  rw [AddEquiv.apply_symm_apply, d.homEquiv_dinaturality, bidualityMor,
    AddEquiv.apply_symm_apply, d.tensorSwap_naturality_assoc]

/-- The functor `RHom` on compositions. -/
private theorem hom_map_comp
    {A B C : (DerivedCategory (ModuleCat.{v₁} R))ᵒᵖ}
    {X Y Z : DerivedCategory (ModuleCat.{v₁} R)}
    (f : A ⟶ B) (g : B ⟶ C) (f' : X ⟶ Y) (g' : Y ⟶ Z) :
    d.hom.map (X := (A, X)) (Y := (B, Y)) (f, f') ≫
        d.hom.map (X := (B, Y)) (Y := (C, Z)) (g, g') =
      d.hom.map (X := (A, X)) (Y := (C, Z)) (f ≫ g, f' ≫ g') :=
  (d.hom.map_comp _ _).symm

/-- For `α : X ⟶ ω` and `β : Y ≅ ω`, the transpose of the unitor followed by `α` and the inverse of
`β` is the homothety of `ω` followed by `RHom(α, β⁻¹)`. -/
theorem homEquiv_symm_unitorLeft_comp
    (hlam : DerivedHomAdjunction.IsUnitorNatural d one lam)
    {X Y ω : DerivedCategory (ModuleCat.{v₁} R)} (α : X ⟶ ω) (β : Y ≅ ω) :
    (d.homEquiv one X Y).symm ((lam X).hom ≫ α ≫ β.inv) =
      derivedHomothety d one lam ω ≫
        d.hom.map (X := (Opposite.op ω, ω)) (Y := (Opposite.op X, Y)) (α.op, β.inv) := by
  have hsplit : d.hom.map (X := (Opposite.op ω, ω)) (Y := (Opposite.op X, Y))
        (α.op, β.inv) =
      d.hom.map (X := (Opposite.op ω, ω)) (Y := (Opposite.op X, ω)) (α.op, 𝟙 ω) ≫
        d.hom.map (X := (Opposite.op X, ω)) (Y := (Opposite.op X, Y))
          (𝟙 (Opposite.op X), β.inv) := by
    rw [hom_map_comp]
    simp only [Category.comp_id, Category.id_comp]
  apply (d.homEquiv one X Y).injective
  rw [AddEquiv.apply_symm_apply, hsplit, ← Category.assoc (derivedHomothety d one lam ω),
    d.homEquiv_naturality_right, d.homEquiv_dinaturality, derivedHomothety,
    AddEquiv.apply_symm_apply, hlam α, Category.assoc]

/-- For isomorphisms `α : X ≅ ω` and `β : Y ≅ ω`, the homothety of `ω` is an isomorphism if the
transpose of the unitor followed by `α` and the inverse of `β` is. -/
theorem isIso_derivedHomothety_of_isIso_homEquiv_symm
    (hlam : DerivedHomAdjunction.IsUnitorNatural d one lam)
    {X Y ω : DerivedCategory (ModuleCat.{v₁} R)} (α : X ≅ ω) (β : Y ≅ ω)
    (h : IsIso ((d.homEquiv one X Y).symm ((lam X).hom ≫ α.hom ≫ β.inv))) :
    IsIso (derivedHomothety d one lam ω) := by
  have hmap : IsIso (d.hom.map (X := (Opposite.op ω, ω)) (Y := (Opposite.op X, Y))
      (α.hom.op, β.inv)) := DerivedHomAdjunction.isIso_hom_map (d := d) _ _
  have hcomp : IsIso (derivedHomothety d one lam ω ≫
      d.hom.map (X := (Opposite.op ω, ω)) (Y := (Opposite.op X, Y)) (α.hom.op, β.inv)) := by
    rw [← homEquiv_symm_unitorLeft_comp d one lam hlam α.hom β]
    exact h
  exact IsIso.of_isIso_comp_right (derivedHomothety d one lam ω)
    (d.hom.map (X := (Opposite.op ω, ω)) (Y := (Opposite.op X, Y)) (α.hom.op, β.inv))

end AbstractCriterion

section HomothetyModel

open CategoryTheory.MonoidalCategory

universe u₃

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u₃} [CommRing R] (d : DerivedHomData R)

/-- Let `f : L ⟶ I` be a morphism from a K-flat to a K-injective complex, both isomorphic to `ω` in
the derived category. The homothety of `ω` is an isomorphism if the morphism `A ⟶ Hom(L, I)` given
by `f` is a quasi-isomorphism. -/
theorem isIso_derivedHomothety_of_quasiIso
    (ω : DerivedCategory (ModuleCat.{u₃} R)) (L I : Model.Complex R) (hL : L.KFlat)
    [I.IsKInjective] (f : L ⟶ I)
    (iL : DerivedCategory.Q.obj L ≅ ω) (iI : DerivedCategory.Q.obj I ≅ ω)
    (hf : DerivedCategory.Q.map f = iL.hom ≫ iI.inv)
    (hq : QuasiIso (DCAG.HomComplex.TensorHomMap.Phi R (𝟙_ (Model.Complex R)) L ≫
      DCAG.HomComplex.TensorHomMap.postcomp R L (𝟙_ (Model.Complex R) ⊗ L) I ((λ_ L).hom ≫ f))) :
    IsIso (derivedHomothety d.toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex R))) d.tensorUnitLeft ω) := by
  have hQ : IsIso (DerivedCategory.Q.map (DCAG.HomComplex.TensorHomMap.Phi R (𝟙_ (Model.Complex
    R)) L ≫
      DCAG.HomComplex.TensorHomMap.postcomp R L (𝟙_ (Model.Complex R) ⊗ L) I ((λ_ L).hom ≫ f))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hq
  have hinv : IsIso (d.homIso L I).inv := inferInstance
  have hmodel : IsIso ((d.homZeroEquiv (DerivedCategory.Q.obj L)
      (DerivedCategory.Q.obj I)).symm (DerivedCategory.Q.map f)) := by
    rw [d.homZeroEquiv_symm_map L I hL f]
    infer_instance
  refine isIso_derivedHomothety_of_isIso_homEquiv_symm d.toDerivedHomAdjunction
    (DerivedCategory.Q.obj (𝟙_ (Model.Complex R))) d.tensorUnitLeft
    (fun g ↦ d.tensorUnitLeft_naturality g) iL iI ?_
  rw [← hf]
  exact hmodel

end HomothetyModel

section BidualityTransport

universe u₁ v₁ w₁ u₂ v₂ w₂

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
    {S : Type u₂} [CommRing S] [HasDerivedCategory.{w₂} (ModuleCat.{v₂} S)]
    (d : DerivedHomAdjunction R)
    (e : DerivedCategory (ModuleCat.{v₁} R) ≌ DerivedCategory (ModuleCat.{v₂} S))
    [e.functor.Additive]

/-- Let an adjunction be transported along an equivalence. The biduality is the image of the
biduality on the preimages, up to the unit and the counit. -/
theorem bidualityMor_transport (ω K : DerivedCategory (ModuleCat.{v₂} S)) :
    bidualityMor (d.transport e) ω K =
      e.counitInv.app K ≫ e.functor.map
        (bidualityMor d (e.inverse.obj ω) (e.inverse.obj K) ≫
          d.hom.map
            (X := (Opposite.op (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω)),
              e.inverse.obj ω))
            (Y := (Opposite.op (e.inverse.obj (e.functor.obj
                (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω)))),
              e.inverse.obj ω))
            ((equivalenceUnitObjIso e
                (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω))).hom.op,
              𝟙 (e.inverse.obj ω))) := by
  let W := d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω)
  have h : ((d.transport e).tensorSwap K (e.functor.obj W)).hom ≫ (d.transport e).evaluation K ω =
      e.functor.map ((d.tensorSwap (e.inverse.obj K) (e.inverse.obj (e.functor.obj W))).hom ≫
        d.tensor.map (X := (e.inverse.obj (e.functor.obj W), e.inverse.obj K))
          (Y := (W, e.inverse.obj K)) ((equivalenceUnitObjIso e W).hom, 𝟙 (e.inverse.obj K)) ≫
            d.evaluation (e.inverse.obj K) (e.inverse.obj ω)) ≫ e.counitIso.hom.app ω := by
    rw [DerivedHomAdjunction.evaluation_transport]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (e.functor.map_comp _ _).symm)
  change ((d.transport e).homEquiv K (e.functor.obj W) ω).symm
    (((d.transport e).tensorSwap K (e.functor.obj W)).hom ≫ (d.transport e).evaluation K ω) = _
  rw [h]
  exact (DerivedHomAdjunction.transportHomEquiv_symm_map d e K _ ω _).trans
    (congrArg (fun k ↦ e.counitInv.app K ≫ e.functor.map k)
      (homEquiv_symm_tensorSwap_tensorMap_evaluation _ _))

/-- Let an adjunction be transported along an equivalence. The biduality is an isomorphism if that
on the preimages is. -/
theorem isIso_bidualityMor_transport (ω K : DerivedCategory (ModuleCat.{v₂} S))
    (h : IsIso (bidualityMor d (e.inverse.obj ω) (e.inverse.obj K))) :
    IsIso (bidualityMor (d.transport e) ω K) := by
  have h' := h
  have hhom : IsIso (d.hom.map
      (X := (Opposite.op (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω)),
        e.inverse.obj ω))
      (Y := (Opposite.op (e.inverse.obj (e.functor.obj
          (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω)))),
        e.inverse.obj ω))
      ((equivalenceUnitObjIso e
          (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω))).hom.op,
        𝟙 (e.inverse.obj ω))) :=
    DerivedHomAdjunction.isIso_hom_map (d := d) _ _
  have hall : IsIso (e.counitInv.app K ≫ e.functor.map
      (bidualityMor d (e.inverse.obj ω) (e.inverse.obj K) ≫
        d.hom.map
          (X := (Opposite.op (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω)),
            e.inverse.obj ω))
          (Y := (Opposite.op (e.inverse.obj (e.functor.obj
              (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω)))),
            e.inverse.obj ω))
          ((equivalenceUnitObjIso e
              (d.hom.obj (Opposite.op (e.inverse.obj K), e.inverse.obj ω))).hom.op,
            𝟙 (e.inverse.obj ω)))) := inferInstance
  rw [bidualityMor_transport]
  exact hall

end BidualityTransport

section OverRing

universe u v

attribute [local instance] HasDerivedCategory.standard

open CategoryTheory.MonoidalCategory

variable (A : Type u) [CommRing A]

/-- The biduality over `A` is the transport of that over `ULift A`. -/
theorem dualizingBidualityMor_eq_transport
    (ω K : DerivedCategory (ModuleCat.{max u v} A)) :
    dualizingBidualityMor.{u, v} A ω K =
      bidualityMor ((derivedHomAdjunctionULift.{u, v, max u v + 1}
          (R := A)).toDerivedHomAdjunction.transport (derivedScalarEquivalence.{u, v} A)) ω K :=
  rfl

/-- The biduality over `A` is an isomorphism if the homothety and the evaluation on the preimages
over `ULift A` are. -/
theorem isIso_dualizingBidualityMor_of_ulift
    (ω K : DerivedCategory (ModuleCat.{max u v} A))
    (hone : IsIso (derivedHomothety
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} A))))
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).tensorUnitLeft
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω)))
    (hcurry : IsIso ((derivedHomAdjunctionULift.{u, v, max u v + 1}
        (R := A)).toDerivedHomAdjunction.internalCurryMor
      ((derivedScalarEquivalence.{u, v} A).inverse.obj K)
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω)
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω))) :
    IsIso (dualizingBidualityMor.{u, v} A ω K) := by
  rw [dualizingBidualityMor_eq_transport]
  exact isIso_bidualityMor_transport _ (derivedScalarEquivalence.{u, v} A) ω K
    (isIso_bidualityMor _ _ _ (derivedHomAdjunction_isUnitorNatural (R := ULift.{v} A))
      (derivedHomAdjunction_unitorTriangle (R := ULift.{v} A)) _ _ hone hcurry)

/-- The biduality over `A` is an isomorphism if the homothety of `ω` is, `ω` has finite injective
dimension, `RHom(ω, ω)` has finite Tor dimension and the truncations of `K` are pseudo-coherent. The
conditions are on the preimages over `ULift A`. -/
theorem isIso_dualizingBidualityMor_of_truncLE_pseudoCoherent
    (ω K : DerivedCategory (ModuleCat.{max u v} A))
    (hone : IsIso (derivedHomothety
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} A))))
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).tensorUnitLeft
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω)))
    (hω : DCAG.InjectiveDimension.HasFiniteInjectiveDimension
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω))
    (hTor :
      let D := derivedHomAdjunction (R := ULift.{v} A)
      ∃ a b : ℤ, ∀ (N : ModuleCat.{max u v} (ULift.{v} A)) (i : ℤ), i ∉ Set.Icc a b →
        Limits.IsZero ((DerivedCategory.homologyFunctor
          (ModuleCat.{max u v} (ULift.{v} A)) i).obj
          (D.tensor.obj
            (D.hom.obj
              (Opposite.op ((derivedScalarEquivalence.{u, v} A).inverse.obj ω),
                (derivedScalarEquivalence.{u, v} A).inverse.obj ω),
              (DerivedCategory.singleFunctor
                (ModuleCat.{max u v} (ULift.{v} A)) 0).obj N))))
    (hK : ∀ n : ℤ, DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.TStructure.t.truncLE n).obj
        ((derivedScalarEquivalence.{u, v} A).inverse.obj K))) :
    IsIso (dualizingBidualityMor.{u, v} A ω K) :=
  isIso_dualizingBidualityMor_of_ulift A ω K hone
    (isIso_internalCurryMor_of_truncLE_pseudoCoherent _ _ _ hω hω hTor hK)

end OverRing

end Dualizing
