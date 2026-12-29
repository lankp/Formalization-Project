/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/AdjunctionCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelRestrictScalars
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ProjectionFormula
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.HomComplexAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.ModelCriterion
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChange.Invertibility
public import Preliminaries.MoreOnAlgebra.KFlat.Basic

/-!
# Monoidal coherence for the derived tensor--Hom adjunction

`DCAG.DerivedHom.DerivedHomAdjunction` packages the derived tensor product and derived
Hom bifunctors on `D(R)` together with an associator, a symmetry and the natural Hom
equivalence, but it records no coherence between them: neither the unitor triangle nor the
braiding hexagon is a field. Those two identities are what the duality computations of
Stacks 47 reduce to once the Hom equivalence has been applied, so this module proves them.

Both identities are proved on *models*. On K-flat representatives the derived associator,
symmetry and left unitor are the associator, braiding and left unitor of the genuine symmetric
monoidal category `CochainComplex (ModuleCat R) ℤ` with the Koszul sign convention, so the
chain-level coherence laws of Mathlib apply; both sides of each identity are natural, and every
object of `D(R)` is represented by a K-flat complex, so the identity at representatives extends
to all objects.

## Main definitions

* `DerivedHomAdjunction.IsUnitorNatural`, `DerivedHomAdjunction.IsUnitorTriangleAt`: naturality
  of a left unitor for a chosen tensor unit, and the left-unitor/associator triangle at a pair
  of objects.
* `DerivedHomAdjunction.transportUnitorLeft`: a left unitor for an adjunction transported along
  an additive equivalence of derived categories.
* `derivedTensorUnit`, `derivedTensorUnitLeft`: the tensor unit and left unitor of
  `derivedHomAdjunctionOverRing`, which carries neither of its own.

## Main results

* `derivedHomAdjunction_unitorTriangle`, `derivedHomAdjunction_tensorHexagon`: the triangle and
  the hexagon for the canonical model-level adjunction `derivedHomAdjunction`, at arbitrary
  objects of `D(R)`.
* `DerivedHomAdjunction.isUnitorTriangleAt_of_iso`,
  `DerivedHomAdjunction.isTensorHexagonAt_of_iso`: both identities are natural, hence stable
  under isomorphisms in each variable.
* `exists_kFlat_representative`: every object of `D(R)` is isomorphic to the image of a K-flat
  complex.

## Implementation notes

The coherence identities are not fields of `DerivedHomAdjunction`, and adding them there would
change a structure with many consumers, so they are stated as standalone propositions
`IsUnitorTriangleAt` and `IsTensorHexagonAt` parameterized by the adjunction (and, for the
triangle, by a choice of tensor unit and left unitor, since `DerivedHomAdjunction` has no unit
either). `DerivedHomData.tensorUnitLeft` supplies the unitor on the model side;
`transportUnitorLeft` carries it across `DerivedHomAdjunction.transport`, and
`derivedTensorUnitLeft` is the resulting unitor for `derivedHomAdjunctionOverRing`.

The derived-Hom bifunctor is reached in the library by two different constants:
`DCAG.DerivedHom.ScalarTransportedInternalHom.hom R`, which restricts scalars to `ULift R` and
  back along
`DCAG.DerivedHom.ScalarTransportedInternalHom.scalarEquivalence`, and
`(derivedHomAdjunctionOverRing R).hom`, which transports along `derivedScalarEquivalence`, the
opposite spelling of the same equivalence. `derivedInternalHom_eq` records that these two
constants are in fact *equal*: the two scalar equivalences have the same functor and the same
inverse, swapped, and the internal-Hom bifunctor uses only those, not the unit and counit
isomorphisms (which do differ). So every result stated for either spelling can be rewritten
into the other, and the results of this module apply to both.

Neither of those two constants is `DerivedInternalHom.Model.hom R`: the model API needs the
module universe to equal the ring universe, which is what forces the detour through `ULift.{v} R`
in the first place. The two vocabularies therefore meet over the *lifted* ring, where the module
universe `max u v` is the ring's own: `derivedHomAdjunctionULift_hom_eq` identifies the Hom half
of the lifted adjunction with `DerivedInternalHom.Model.hom (ULift.{v} R)`, so the comparison
`derivedHomULiftIso` already is the comparison of the model bifunctor over `ULift.{v} R` with
derived internal Hom over `R`. What `DerivedHomAdjunction.transport` does not record is that this
comparison is compatible with the two Hom equivalences -- it keeps only the three fields of
`DerivedHomAdjunction` and drops every concrete comparison field of `DerivedHomData`, and it must,
since those fields are stated on `Model.Complex S`, which does not exist at a module universe
different from the ring's. `DerivedHomAdjunction.TransportIso` is the datum that is missing, and
`DerivedHomAdjunction.transportIso` supplies it from the three structure fields alone; the result
for the scalar transport is `derivedHomAdjunctionOverRingIso`.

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

/-- Naturality of a candidate left unitor `lam` for the tensor unit `one`: tensoring a morphism
with the identity of the unit on the left commutes with `lam`. -/
public def IsUnitorNatural : Prop :=
  ∀ {K K' : DerivedCategory (ModuleCat.{v} R)} (f : K ⟶ K'),
    d.tensor.map (show (one, K) ⟶ (one, K') from (𝟙 one, f)) ≫ (lam K').hom = (lam K).hom ≫ f

/-- The left-unitor/associator triangle at a pair of objects: associating `(1 ⊗ K) ⊗ X` and then
removing the unit agrees with removing the unit in the left factor. -/
public def IsUnitorTriangleAt (K X : DerivedCategory (ModuleCat.{v} R)) : Prop :=
  (d.tensorAssoc one K X).hom ≫ (lam (d.tensor.obj (K, X))).hom =
    d.tensor.map (show (d.tensor.obj (one, K), X) ⟶ (K, X) from ((lam K).hom, 𝟙 X))

/-- Splitting a composite in the left slot of a tensored morphism. -/
public theorem tensor_map_fst_comp {A B C : DerivedCategory (ModuleCat.{v} R)}
    (f : A ⟶ B) (g : B ⟶ C) (W : DerivedCategory (ModuleCat.{v} R)) :
    d.tensor.map (show (A, W) ⟶ (C, W) from (f ≫ g, 𝟙 W)) =
      d.tensor.map (show (A, W) ⟶ (B, W) from (f, 𝟙 W)) ≫
        d.tensor.map (show (B, W) ⟶ (C, W) from (g, 𝟙 W)) := by
  rw [d.tensor_map_comp, Category.comp_id]

/-- A tensored morphism is a morphism in the left slot followed by one in the right slot. -/
private theorem tensor_map_eq_fst_comp_snd {A B C D : DerivedCategory (ModuleCat.{v} R)}
    (f : A ⟶ B) (g : C ⟶ D) :
    d.tensor.map (show (A, C) ⟶ (B, D) from (f, g)) =
      d.tensor.map (show (A, C) ⟶ (B, C) from (f, 𝟙 C)) ≫
        d.tensor.map (show (B, C) ⟶ (B, D) from (𝟙 B, g)) := by
  rw [d.tensor_map_comp]
  simp

variable {d}

/-- The tensor bifunctor sends a pair of isomorphisms to an isomorphism. -/
public theorem isIso_tensor_map {A B C D : DerivedCategory (ModuleCat.{v} R)}
    (f : A ⟶ B) (g : C ⟶ D) [IsIso f] [IsIso g] :
    IsIso (d.tensor.map (show (A, C) ⟶ (B, D) from (f, g))) := by
  have : IsIso (show (A, C) ⟶ (B, D) from (f, g)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  infer_instance

variable {one lam}

/-- The left-hand side of the unitor triangle is natural in both variables. -/
private theorem unitorTriangle_lhs_naturality (hlam : IsUnitorNatural d one lam)
    {K K' X X' : DerivedCategory (ModuleCat.{v} R)} (f : K' ⟶ K) (g : X' ⟶ X) :
    d.tensor.map (show (d.tensor.obj (one, K'), X') ⟶ (d.tensor.obj (one, K), X) from
        (d.tensor.map (show (one, K') ⟶ (one, K) from (𝟙 one, f)), g)) ≫
      (d.tensorAssoc one K X).hom ≫ (lam (d.tensor.obj (K, X))).hom =
    ((d.tensorAssoc one K' X').hom ≫ (lam (d.tensor.obj (K', X'))).hom) ≫
      d.tensor.map (show (K', X') ⟶ (K, X) from (f, g)) := by
  rw [d.tensorAssoc_naturality_assoc,
    hlam (d.tensor.map (show (K', X') ⟶ (K, X) from (f, g))), Category.assoc]

/-- The right-hand side of the unitor triangle is natural in both variables. -/
private theorem unitorTriangle_rhs_naturality (hlam : IsUnitorNatural d one lam)
    {K K' X X' : DerivedCategory (ModuleCat.{v} R)} (f : K' ⟶ K) (g : X' ⟶ X) :
    d.tensor.map (show (d.tensor.obj (one, K'), X') ⟶ (d.tensor.obj (one, K), X) from
        (d.tensor.map (show (one, K') ⟶ (one, K) from (𝟙 one, f)), g)) ≫
      d.tensor.map (show (d.tensor.obj (one, K), X) ⟶ (K, X) from ((lam K).hom, 𝟙 X)) =
    d.tensor.map (show (d.tensor.obj (one, K'), X') ⟶ (K', X') from ((lam K').hom, 𝟙 X')) ≫
      d.tensor.map (show (K', X') ⟶ (K, X) from (f, g)) := by
  rw [d.tensor_map_comp, d.tensor_map_comp, Category.comp_id, Category.id_comp, hlam f]

/-- Both sides of the unitor triangle are natural, so the triangle transports along
isomorphisms in each variable. -/
public theorem isUnitorTriangleAt_of_iso (hlam : IsUnitorNatural d one lam)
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

/-- A left unitor for an adjunction transported along an additive equivalence of derived
categories: its tensor unit is the image of the original one, and the unitor is the original one
conjugated by the unit and counit of the equivalence. `DerivedHomAdjunction.transport` carries
no unitor of its own, and neither does `derivedHomAdjunctionOverRing`. -/
public def transportUnitorLeft (K : DerivedCategory (ModuleCat.{v₂} S)) :
    (d.transport e).tensor.obj (e.functor.obj one, K) ≅ K :=
  e.functor.mapIso (d.tensor.mapIso ((e.unitIso.app one).symm.prod
      (Iso.refl (e.inverse.obj K))) ≪≫ lam (e.inverse.obj K)) ≪≫ e.counitIso.app K

/-- Naturality of the transported left unitor. -/
public theorem transportUnitorLeft_natural (hlam : IsUnitorNatural d one lam) :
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

/-- Every object of the derived category of `R`-modules is isomorphic to the localization of a
K-flat cochain complex: take any representative and apply the K-flat resolution of
[stacks 06Y4]. -/
public theorem exists_kFlat_representative (X : DerivedCategory (ModuleCat.{u} R)) :
    ∃ P : CochainComplex (ModuleCat.{u} R) ℤ,
      P.KFlat ∧ Nonempty (DerivedCategory.Q.obj P ≅ X) := by
  obtain ⟨P, f, hP, -, hf, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} (DerivedCategory.Q.objPreimage X)
  have : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
  exact ⟨P, hP, ⟨asIso (DerivedCategory.Q.map f) ≪≫ DerivedCategory.Q.objObjPreimageIso X⟩⟩

/-- The left unitor of the canonical model-level adjunction is natural. -/
public theorem derivedHomAdjunction_isUnitorNatural :
    DerivedHomAdjunction.IsUnitorNatural
      (derivedHomAdjunction (R := R)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex R)))
      (derivedHomAdjunction (R := R)).tensorUnitLeft :=
  fun f => (derivedHomAdjunction (R := R)).tensorUnitLeft_naturality f

/-- The left-unitor/associator triangle on K-flat representatives: there it is the chain-level
triangle `leftUnitor_tensor_hom` of the monoidal category of cochain complexes, transported
through the K-flat tensor comparisons. -/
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

/-- The left-unitor/associator triangle for the canonical model-level derived tensor--Hom
adjunction, at arbitrary objects of `D(R)`: associating `(1 ⊗ K) ⊗ X` and then removing the
unit agrees with removing the unit in the left factor. This is the identity that the biduality
computations of Stacks 47 reduce to, and it is not a field of `DerivedHomAdjunction`. -/
public theorem derivedHomAdjunction_unitorTriangle
    (K X : DerivedCategory (ModuleCat.{u} R)) :
    DerivedHomAdjunction.IsUnitorTriangleAt
      (derivedHomAdjunction (R := R)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex R)))
      (derivedHomAdjunction (R := R)).tensorUnitLeft K X := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_kFlat_representative K
  obtain ⟨Y, hY, ⟨eY⟩⟩ := exists_kFlat_representative X
  exact DerivedHomAdjunction.isUnitorTriangleAt_of_iso derivedHomAdjunction_isUnitorNatural
    eP eY (unitorTriangle_models P Y hP hY)

end Models

section OverRing

attribute [local instance] HasDerivedCategory.standard

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

/-- The tensor unit of `derivedHomAdjunctionOverRing`: the localized complex unit over the
lifted ring `ULift R`, carried to `D(R)` by the scalar equivalence. The transported adjunction
carries no unit of its own. -/
public def derivedTensorUnit : DerivedCategory (ModuleCat.{max u v} R) :=
  (derivedScalarEquivalence.{u, v, w} R).functor.obj
    (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} R))))

/-- The left unitor of `derivedHomAdjunctionOverRing`, obtained by transporting the left unitor
of the lifted model-level adjunction along the scalar equivalence. This is the datum that
`DerivedHomData.tensorUnitLeft` supplies on the model side and that the transported adjunction
of [stacks 0A63] lacks. -/
public def derivedTensorUnitLeft (K : DerivedCategory (ModuleCat.{max u v} R)) :
    (derivedHomAdjunctionOverRing.{u, v, w} R).tensor.obj
      (derivedTensorUnit.{u, v, w} R, K) ≅ K :=
  DerivedHomAdjunction.transportUnitorLeft
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)).toDerivedHomAdjunction
    (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} R))))
    (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := R)).tensorUnitLeft
    (derivedScalarEquivalence.{u, v, w} R) K

/-- The left unitor of `derivedHomAdjunctionOverRing` is natural. -/
public theorem derivedTensorUnitLeft_natural :
    DerivedHomAdjunction.IsUnitorNatural (derivedHomAdjunctionOverRing.{u, v, w} R)
      (derivedTensorUnit.{u, v, w} R) (derivedTensorUnitLeft.{u, v, w} R) :=
  DerivedHomAdjunction.transportUnitorLeft_natural _ _ _ _
    (derivedHomAdjunction_isUnitorNatural (R := ULift.{v} R))

end OverRing

end DCAG.DerivedHom

end
