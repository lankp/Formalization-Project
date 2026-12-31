/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/AdjunctionCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport

/-!
# The unit of the derived tensor product

Let `R` be a commutative ring. The adjunction of derived tensor product and derived Hom on `D(R)`
has a unit `1 ⊗ᴸ K = K`. It is natural in `K` and compatible with the associativity. An equivalence
of derived categories carries the unit of one adjunction to a unit of the other.

## Main definitions

* `DCAG.DerivedHom.DerivedHomAdjunction.IsUnitorNatural`: the unit isomorphism is natural.
* `DCAG.DerivedHom.DerivedHomAdjunction.IsUnitorTriangleAt`: it is compatible with the
  associativity.
* `DCAG.DerivedHom.derivedTensorUnit` and `DCAG.DerivedHom.derivedTensorUnitLeft`: the unit of
  `derivedHomAdjunctionOverRing` and its isomorphism.

## Main results

* `DCAG.DerivedHom.derivedHomAdjunction_unitorTriangle`: the compatibility for
  `derivedHomAdjunction`.

## Implementation notes

The structure `DerivedHomAdjunction` has no unit, so the unit is an argument of the two properties.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0795](https://stacks.math.columbia.edu/tag/0795)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace DCAG.DerivedHom

universe u v w

namespace DerivedHomAdjunction

section Abstract

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
  (d : DerivedHomAdjunction R) (one : DerivedCategory (ModuleCat.{v} R))
  (lam : ∀ K : DerivedCategory (ModuleCat.{v} R), d.tensor.obj (one, K) ≅ K)

/-- The isomorphisms `1 ⊗ K ≅ K` are natural in `K`. -/
def IsUnitorNatural : Prop :=
  ∀ {K K' : DerivedCategory (ModuleCat.{v} R)} (f : K ⟶ K'),
    d.tensor.map (show (one, K) ⟶ (one, K') from (𝟙 one, f)) ≫ (lam K').hom = (lam K).hom ≫ f

/-- The two isomorphisms `(1 ⊗ K) ⊗ X ≅ K ⊗ X`, with and without the associativity, agree. -/
def IsUnitorTriangleAt (K X : DerivedCategory (ModuleCat.{v} R)) : Prop :=
  (d.tensorAssoc one K X).hom ≫ (lam (d.tensor.obj (K, X))).hom =
    d.tensor.map (show (d.tensor.obj (one, K), X) ⟶ (K, X) from ((lam K).hom, 𝟙 X))

/-- The tensor product with an object on the right preserves compositions. -/
theorem tensor_map_fst_comp {A B C : DerivedCategory (ModuleCat.{v} R)}
    (f : A ⟶ B) (g : B ⟶ C) (W : DerivedCategory (ModuleCat.{v} R)) :
    d.tensor.map (show (A, W) ⟶ (C, W) from (f ≫ g, 𝟙 W)) =
      d.tensor.map (show (A, W) ⟶ (B, W) from (f, 𝟙 W)) ≫
        d.tensor.map (show (B, W) ⟶ (C, W) from (g, 𝟙 W)) := by
  rw [d.tensor_map_comp, Category.comp_id]

/-- The tensor product of two morphisms is that of the first with the identity, followed by that of
the identity with the second. -/
private theorem tensor_map_eq_fst_comp_snd {A B C D : DerivedCategory (ModuleCat.{v} R)}
    (f : A ⟶ B) (g : C ⟶ D) :
    d.tensor.map (show (A, C) ⟶ (B, D) from (f, g)) =
      d.tensor.map (show (A, C) ⟶ (B, C) from (f, 𝟙 C)) ≫
        d.tensor.map (show (B, C) ⟶ (B, D) from (𝟙 B, g)) := by
  rw [d.tensor_map_comp]
  simp

variable {d}

/-- The tensor product of two isomorphisms is an isomorphism. -/
theorem isIso_tensor_map {A B C D : DerivedCategory (ModuleCat.{v} R)}
    (f : A ⟶ B) (g : C ⟶ D) [IsIso f] [IsIso g] :
    IsIso (d.tensor.map (show (A, C) ⟶ (B, D) from (f, g))) := by
  have : IsIso (show (A, C) ⟶ (B, D) from (f, g)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  infer_instance

variable {one lam}

/-- The isomorphism `(1 ⊗ K) ⊗ X ≅ K ⊗ X` through the associativity is natural. -/
private theorem unitorTriangle_lhs_naturality (hlam : IsUnitorNatural d one lam)
    {K K' X X' : DerivedCategory (ModuleCat.{v} R)} (f : K' ⟶ K) (g : X' ⟶ X) :
    d.tensor.map (show (d.tensor.obj (one, K'), X') ⟶ (d.tensor.obj (one, K), X) from
        (d.tensor.map (show (one, K') ⟶ (one, K) from (𝟙 one, f)), g)) ≫
      (d.tensorAssoc one K X).hom ≫ (lam (d.tensor.obj (K, X))).hom =
    ((d.tensorAssoc one K' X').hom ≫ (lam (d.tensor.obj (K', X'))).hom) ≫
      d.tensor.map (show (K', X') ⟶ (K, X) from (f, g)) := by
  rw [d.tensorAssoc_naturality_assoc,
    hlam (d.tensor.map (show (K', X') ⟶ (K, X) from (f, g))), Category.assoc]

/-- The isomorphism `(1 ⊗ K) ⊗ X ≅ K ⊗ X` given by that of `K` is natural. -/
private theorem unitorTriangle_rhs_naturality (hlam : IsUnitorNatural d one lam)
    {K K' X X' : DerivedCategory (ModuleCat.{v} R)} (f : K' ⟶ K) (g : X' ⟶ X) :
    d.tensor.map (show (d.tensor.obj (one, K'), X') ⟶ (d.tensor.obj (one, K), X) from
        (d.tensor.map (show (one, K') ⟶ (one, K) from (𝟙 one, f)), g)) ≫
      d.tensor.map (show (d.tensor.obj (one, K), X) ⟶ (K, X) from ((lam K).hom, 𝟙 X)) =
    d.tensor.map (show (d.tensor.obj (one, K'), X') ⟶ (K', X') from ((lam K').hom, 𝟙 X')) ≫
      d.tensor.map (show (K', X') ⟶ (K, X) from (f, g)) := by
  rw [d.tensor_map_comp, d.tensor_map_comp, Category.comp_id, Category.id_comp, hlam f]

/-- If the two isomorphisms agree at `K'` and `X'`, they agree at isomorphic objects. -/
theorem isUnitorTriangleAt_of_iso (hlam : IsUnitorNatural d one lam)
    {K K' X X' : DerivedCategory (ModuleCat.{v} R)} (eK : K' ≅ K) (eX : X' ≅ X)
    (h : IsUnitorTriangleAt d one lam K' X') : IsUnitorTriangleAt d one lam K X := by
  have : IsIso (d.tensor.map (show (one, K') ⟶ (one, K) from (𝟙 one, eK.hom))) :=
    isIso_tensor_map (d := d) (𝟙 one) eK.hom
  have := isIso_tensor_map (d := d)
    (d.tensor.map (show (one, K') ⟶ (one, K) from (𝟙 one, eK.hom))) eX.hom
  rw [IsUnitorTriangleAt, ← cancel_epi (d.tensor.map (show
    (d.tensor.obj (one, K'), X') ⟶ (d.tensor.obj (one, K), X) from
    (d.tensor.map (show (one, K') ⟶ (one, K) from (𝟙 one, eK.hom)), eX.hom))),
    unitorTriangle_lhs_naturality hlam, unitorTriangle_rhs_naturality hlam, h]

end Abstract

section Transport

universe u₁ u₂ v₁ v₂ w₁ w₂

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
  {S : Type u₂} [CommRing S] [HasDerivedCategory.{w₂} (ModuleCat.{v₂} S)]
  (d : DerivedHomAdjunction R) (one : DerivedCategory (ModuleCat.{v₁} R))
  (lam : ∀ K : DerivedCategory (ModuleCat.{v₁} R), d.tensor.obj (one, K) ≅ K)
  (e : DerivedCategory (ModuleCat.{v₁} R) ≌ DerivedCategory (ModuleCat.{v₂} S))
  [e.functor.Additive]

/-- The isomorphism of the unit for the adjunction transported along an equivalence of derived
categories. -/
def transportUnitorLeft (K : DerivedCategory (ModuleCat.{v₂} S)) :
    (d.transport e).tensor.obj (e.functor.obj one, K) ≅ K :=
  e.functor.mapIso (d.tensor.mapIso ((e.unitIso.app one).symm.prod
      (Iso.refl (e.inverse.obj K))) ≪≫ lam (e.inverse.obj K)) ≪≫ e.counitIso.app K

/-- The isomorphism of the unit for the transported adjunction is natural. -/
theorem transportUnitorLeft_natural (hlam : IsUnitorNatural d one lam) :
    IsUnitorNatural (d.transport e) (e.functor.obj one) (transportUnitorLeft d one lam e) := by
  intro K K' f
  have hsp := d.tensor_map_eq_fst_comp_snd (B := one) (e.unitIso.inv.app one) (e.inverse.map f)
  dsimp only [transport, transportTensor, transportUnitorLeft, Functor.comp_obj,
    Functor.comp_map, Functor.prod_obj, Functor.prod_map, Functor.id_obj]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Iso.refl_hom]
  rw [CategoryTheory.Functor.map_id, ← Category.assoc, ← e.functor.map_comp,
    ← Category.assoc, d.tensor_map_comp]
  simp only [Category.id_comp, Category.comp_id]
  rw [hsp, Category.assoc, hlam (e.inverse.map f), ← Category.assoc, e.functor.map_comp,
    Category.assoc, Equivalence.counit_naturality]
  simp only [Category.assoc]

end Transport

end DerivedHomAdjunction

section Models

open CochainComplex

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The isomorphism of the unit of `derivedHomAdjunction` is natural. -/
theorem derivedHomAdjunction_isUnitorNatural :
    DerivedHomAdjunction.IsUnitorNatural
      (derivedHomAdjunction (R := R)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex R)))
      (derivedHomAdjunction (R := R)).tensorUnitLeft :=
  fun f ↦ (derivedHomAdjunction (R := R)).tensorUnitLeft_naturality f

/-- For K-flat complexes `P` and `X` the two isomorphisms `(1 ⊗ P) ⊗ X ≅ P ⊗ X` agree. -/
private theorem unitorTriangle_models (P X : CochainComplex (ModuleCat.{u} R) ℤ)
    (hP : P.KFlat) (hX : X.KFlat) :
    DerivedHomAdjunction.IsUnitorTriangleAt
      (derivedHomAdjunction (R := R)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex R)))
      (derivedHomAdjunction (R := R)).tensorUnitLeft
      (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj X) := by
  set d := derivedHomAdjunction (R := R)
  have h1 : (𝟙_ (Model.Complex R)).KFlat := DerivedHomData.unit_kFlat (R := R)
  have hPX : (P ⊗ X).KFlat := CochainComplex.KFlat.tensor R P X hP hX
  have hcomp := derivedHomAdjunction_tensorAssoc_comparison
    (R := R) (𝟙_ (Model.Complex R)) P X h1 hP hX hPX
  have hsplit := d.tensor_map_fst_comp (d.tensorIso (𝟙_ (Model.Complex R)) P hP).hom
    (DerivedCategory.Q.map (λ_ P).hom) (DerivedCategory.Q.obj X)
  have hnat := d.tensorIso_naturality (λ_ P).hom (𝟙 X) hX hX
  rw [CategoryTheory.Functor.map_id] at hnat
  have hchain : DerivedCategory.Q.map (α_ (𝟙_ (Model.Complex R)) P X).hom ≫
      DerivedCategory.Q.map (λ_ (P ⊗ X)).hom =
      DerivedCategory.Q.map ((λ_ P).hom ⊗ₘ 𝟙 X) := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc, tensorHom_id]
  rw [DerivedHomAdjunction.IsUnitorTriangleAt,
    ← cancel_mono (d.tensorIso P X hX).hom, Category.assoc,
    ← d.tensorUnitLeft_naturality (d.tensorIso P X hX).hom,
    ← d.tensorUnitLeft_comparison (P ⊗ X) hPX, ← d.tensorUnitLeft_comparison P hP,
    reassoc_of% hcomp, hsplit, Category.assoc, hnat, hchain]

/-- The two isomorphisms `(1 ⊗ K) ⊗ X ≅ K ⊗ X` for `derivedHomAdjunction` agree. -/
theorem derivedHomAdjunction_unitorTriangle
    (K X : DerivedCategory (ModuleCat.{u} R)) :
    DerivedHomAdjunction.IsUnitorTriangleAt
      (derivedHomAdjunction (R := R)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex R)))
      (derivedHomAdjunction (R := R)).tensorUnitLeft K X := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative.{u, u} K
  obtain ⟨Y, hY, ⟨eY⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative.{u, u} X
  exact DerivedHomAdjunction.isUnitorTriangleAt_of_iso derivedHomAdjunction_isUnitorNatural
    eP eY (unitorTriangle_models P Y hP hY)

end Models

section OverRing

attribute [local instance] HasDerivedCategory.standard

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

/-- The unit of the derived tensor product of `derivedHomAdjunctionOverRing`. -/
def derivedTensorUnit : DerivedCategory (ModuleCat.{max u v} R) :=
  (derivedScalarEquivalence.{u, v, w} R).functor.obj
    (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} R))))

/-- The isomorphism `1 ⊗ K ≅ K` for `derivedHomAdjunctionOverRing`. -/
def derivedTensorUnitLeft (K : DerivedCategory (ModuleCat.{max u v} R)) :
    (derivedHomAdjunctionOverRing.{u, v, w} R).tensor.obj
      (derivedTensorUnit.{u, v, w} R, K) ≅ K :=
  DerivedHomAdjunction.transportUnitorLeft
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)).toDerivedHomAdjunction
    (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} R))))
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)).tensorUnitLeft
    (derivedScalarEquivalence.{u, v, w} R) K

/-- The isomorphism `1 ⊗ K ≅ K` for `derivedHomAdjunctionOverRing` is natural. -/
theorem derivedTensorUnitLeft_natural :
    DerivedHomAdjunction.IsUnitorNatural (derivedHomAdjunctionOverRing.{u, v, w} R)
      (derivedTensorUnit.{u, v, w} R) (derivedTensorUnitLeft.{u, v, w} R) :=
  DerivedHomAdjunction.transportUnitorLeft_natural _ _ _ _
    (derivedHomAdjunction_isUnitorNatural (R := ULift.{v} R))

end OverRing

end DCAG.DerivedHom
