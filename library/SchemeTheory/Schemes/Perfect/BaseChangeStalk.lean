/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BaseChangeStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Flat.Localization
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# Local rings of a fibre product

## Main results

* `AlgebraicGeometry.BaseChangeStalk.pullback_stalk_isLocalization`: the local ring of a fibre
  product `X ×_Y Y'` at a point is a localization of the tensor product of the local rings of `X`
  and `Y'` over that of `Y`, by the ring map given by the two projections.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The isomorphism of stalks at equal points is `eqToHom`. -/
lemma stalkCongr_of_eq {X : TopCat} (F : X.Presheaf CommRingCat)
    {x y : X} (h : x = y) :
    (F.stalkCongr (.of_eq h)).hom = eqToHom (congrArg F.stalk h) := by
  subst y
  simp [TopCat.Presheaf.stalkCongr]

/-- Composing both morphisms of a cospan with a monomorphism does not change the pullback. -/
lemma pullbackMap_of_comp_mono_isIso {A B W Z : Scheme}
    (a : A ⟶ W) (b : B ⟶ W) (i : W ⟶ Z) [Mono i] :
    IsIso (pullback.map a b (a ≫ i) (b ≫ i) (𝟙 A) (𝟙 B) i
      (by simp) (by simp)) := by
  let k : pullback (a ≫ i) (b ≫ i) ⟶ pullback a b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _)
      ((cancel_mono i).mp (by simpa only [Category.assoc] using
        (pullback.condition : pullback.fst (a ≫ i) (b ≫ i) ≫ (a ≫ i) =
          pullback.snd (a ≫ i) (b ≫ i) ≫ (b ≫ i))))
  refine ⟨⟨k, ?_, ?_⟩⟩ <;> ext <;> simp [k, pullback.map, Category.assoc]

end AlgebraicGeometry

namespace AlgebraicGeometry.BaseChangeStalk

/-- The morphism `Spec 𝒪_{X,x} ⟶ X` is natural, for a point of `Y` equal to `g x`. -/
private lemma specMap_eqToHom_stalkMap_fromSpecStalk {X Y : Scheme} (g : X ⟶ Y) (x : X)
    {z : Y} (h : z = g.base x) :
    Spec.map (eqToHom (congrArg Y.presheaf.stalk h) ≫ g.stalkMap x) ≫
      Y.fromSpecStalk z = X.fromSpecStalk x ≫ g := by
  cases h
  simp

/-- The morphism of pullbacks given by two flat preimmersions over a monomorphism is a flat
preimmersion. -/
private lemma flat_isPreimmersion_pullbackMap_of_comp_mono
    {A B W X Y Z : Scheme} (a : A ⟶ W) (b : B ⟶ W)
    (i : W ⟶ Z) [Mono i] (u : A ⟶ X) (v : B ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z)
    (e₁ : a ≫ i = u ≫ f) (e₂ : b ≫ i = v ≫ g)
    [Flat u] [Flat v] [IsPreimmersion u] [IsPreimmersion v] :
    Flat (pullback.map a b f g u v i e₁ e₂) ∧
      IsPreimmersion (pullback.map a b f g u v i e₁ e₂) := by
  let m₀ : pullback a b ⟶ pullback (a ≫ i) (b ≫ i) :=
    pullback.map a b (a ≫ i) (b ≫ i) (𝟙 A) (𝟙 B) i (by simp) (by simp)
  let m₁ : pullback (a ≫ i) (b ≫ i) ⟶ pullback f g :=
    pullback.map (a ≫ i) (b ≫ i) f g u v (𝟙 Z)
      (by simpa using e₁) (by simpa using e₂)
  have : IsIso m₀ := pullbackMap_of_comp_mono_isIso a b i
  have : Flat m₁ :=
    MorphismProperty.pullbackMap (P := @Flat) (h₁ := inferInstance)
      (h₂ := inferInstance) e₁ e₂
  let : MorphismProperty.IsStableUnderComposition (@IsPreimmersion) :=
    ⟨fun _ _ h₁ h₂ ↦ by
      let := h₁
      let := h₂
      infer_instance⟩
  have : IsPreimmersion m₁ :=
    MorphismProperty.pullbackMap (P := @IsPreimmersion) (h₁ := inferInstance)
      (h₂ := inferInstance) e₁ e₂
  have hw : pullback.map a b f g u v i e₁ e₂ = m₀ ≫ m₁ := by
    ext <;> simp [m₀, m₁, pullback.map, Category.assoc]
  rw [hw]
  exact ⟨inferInstance, inferInstance⟩

/-- Let `w : Spec T ⟶ P` be a flat preimmersion and `φ : T ⟶ 𝒪_{P,x}` a ring map such that `w` after
`Spec.map φ` is the morphism `P.fromSpecStalk x`. Then `𝒪_{P,x}` is a localization of `T`. -/
private lemma exists_isLocalization_of_specMap_comp_eq {T : Type u} [CommRing T] {P : Scheme.{u}}
    (x : P) (φ : CommRingCat.of T ⟶ P.presheaf.stalk x) (w : Spec (.of T) ⟶ P) [Flat w]
    [IsPreimmersion w] (h : Spec.map φ ≫ w = P.fromSpecStalk x) :
    letI := φ.hom.toAlgebra
    ∃ M : Submonoid T, IsLocalization M (P.presheaf.stalk x) := by
  let q : Spec (.of T) := Spec.map φ (IsLocalRing.closedPoint (P.presheaf.stalk x))
  have : IsIso (w.stalkMap q) := isIso_stalkMap_of_flat_isPreimmersion w q
  let ρ : (Spec (.of T)).presheaf.stalk q ⟶ P.presheaf.stalk x :=
    Scheme.stalkClosedPointTo (Spec.map φ)
  have hρcomp : IsIso (w.stalkMap q ≫ ρ) := by
    have h' : IsIso (Scheme.stalkClosedPointTo (Spec.map φ ≫ w)) := by
      rw [h, Scheme.stalkClosedPointTo_fromSpecStalk]
      infer_instance
    change IsIso (w.stalkMap ((Spec.map φ) (IsLocalRing.closedPoint (P.presheaf.stalk x))) ≫
      Scheme.stalkClosedPointTo (Spec.map φ))
    rwa [← Scheme.stalkClosedPointTo_comp]
  have : IsIso ρ := (isIso_comp_left_iff _ _).mp hρcomp
  have hmap : StructureSheaf.toStalk T q ≫ ρ = φ := by
    change ((Scheme.ΓSpecIso (.of T)).inv ≫ (Spec (.of T)).presheaf.germ ⊤ q trivial) ≫ ρ = φ
    rw [Category.assoc]
    exact (congrArg ((Scheme.ΓSpecIso (.of T)).inv ≫ ·)
      (Scheme.germ_stalkClosedPointTo_Spec φ)).trans (Iso.inv_hom_id_assoc _ _)
  let := φ.hom.toAlgebra
  let : Algebra T ((Spec (.of T)).presheaf.stalk q) := StructureSheaf.stalkAlgebra T q
  let e : ((Spec (.of T)).presheaf.stalk q : Type _) ≃+* P.presheaf.stalk x :=
    (asIso ρ).commRingCatIsoToRingEquiv
  have he (r : T) : e (algebraMap T ((Spec (.of T)).presheaf.stalk q) r) = φ.hom r :=
    DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hmap) r
  let p : PrimeSpectrum T := q
  have : IsLocalization.AtPrime ((Spec (.of T)).presheaf.stalk q) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of T) p
  exact ⟨p.asIdeal.primeCompl,
    IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl (AlgEquiv.ofRingEquiv he)⟩

/-- Let `u : Spec A ⟶ X` and `v : Spec B ⟶ Y'` be flat preimmersions over a monomorphism
`i : Spec R ⟶ Y`. A ring map from `A ⊗[R] B` to the local ring of `X ×_Y Y'` at `x` that is
compatible with the projections is a localization. -/
private lemma exists_isLocalization_tensorProduct {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Y') (i : Spec (.of R) ⟶ Y) [Mono i] [Flat u] [Flat v]
    [IsPreimmersion u] [IsPreimmersion v]
    (hu : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ i = u ≫ f)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ i = v ≫ g) (x : ↥(pullback f g))
    (φ : TensorProduct R A B →+* (pullback f g).presheaf.stalk x)
    (hl : Spec.map (CommRingCat.ofHom (φ.comp Algebra.TensorProduct.includeLeftRingHom)) ≫ u =
      (pullback f g).fromSpecStalk x ≫ pullback.fst f g)
    (hr : Spec.map (CommRingCat.ofHom (φ.comp Algebra.TensorProduct.includeRight.toRingHom)) ≫ v =
      (pullback f g).fromSpecStalk x ≫ pullback.snd f g) :
    letI := φ.toAlgebra
    ∃ M : Submonoid (TensorProduct R A B), IsLocalization M ((pullback f g).presheaf.stalk x) := by
  let wQ := pullback.map _ _ f g u v i hu hv
  have hwQ : Flat wQ ∧ IsPreimmersion wQ :=
    flat_isPreimmersion_pullbackMap_of_comp_mono _ _ i u v f g hu hv
  have := hwQ.1
  have := hwQ.2
  refine exists_isLocalization_of_specMap_comp_eq x (CommRingCat.ofHom φ)
    ((pullbackSpecIso R A B).inv ≫ wQ) (pullback.hom_ext ?_ ?_)
  · rw [← hl, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, Category.assoc]
    refine congrArg (Spec.map (CommRingCat.ofHom φ) ≫ ·) ?_
    simp only [wQ, pullback.lift_fst, pullback.map]
    exact pullbackSpecIso_inv_fst_assoc ..
  · rw [← hr, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, Category.assoc]
    refine congrArg (Spec.map (CommRingCat.ofHom φ) ≫ ·) ?_
    simp only [wQ, pullback.lift_snd, pullback.map]
    exact pullbackSpecIso_inv_snd_assoc ..

/-- Two ring maps that agree on `R` factor through the tensor product over `R`. -/
private lemma exists_ringHom_tensorProduct {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] (α : A →+* C) (β : B →+* C)
    (h : α.comp (algebraMap R A) = β.comp (algebraMap R B)) :
    ∃ φ : TensorProduct R A B →+* C, φ.comp Algebra.TensorProduct.includeLeftRingHom = α ∧
      φ.comp Algebra.TensorProduct.includeRight.toRingHom = β :=
  letI : Algebra R C := (α.comp (algebraMap R A)).toAlgebra
  let a : A →ₐ[R] C := { α with commutes' _ := rfl }
  let b : B →ₐ[R] C := { β with commutes' r := (DFunLike.congr_fun h r).symm }
  ⟨(Algebra.TensorProduct.lift a b fun _ _ ↦ .all _ _).toRingHom,
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeLeft a b fun _ _ ↦ .all _ _),
    congrArg AlgHom.toRingHom
      (Algebra.TensorProduct.lift_comp_includeRight a b fun _ _ ↦ .all _ _)⟩

/-- In the situation of `exists_isLocalization_tensorProduct`, ring maps from `A` and `B` to the
local ring of `X ×_Y Y'` at `x` that agree on `R` and are compatible with the projections factor
through a localization of `A ⊗[R] B`. -/
private lemma exists_ringHom_isLocalization_tensorProduct {X Y Y' : Scheme.{u}} (f : X ⟶ Y)
    (g : Y' ⟶ Y) {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Y') (i : Spec (.of R) ⟶ Y) [Mono i] [Flat u] [Flat v]
    [IsPreimmersion u] [IsPreimmersion v]
    (hu : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ i = u ≫ f)
    (hv : Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ i = v ≫ g) (x : ↥(pullback f g))
    (α : A →+* (pullback f g).presheaf.stalk x) (β : B →+* (pullback f g).presheaf.stalk x)
    (h : α.comp (algebraMap R A) = β.comp (algebraMap R B))
    (hl : Spec.map (CommRingCat.ofHom α) ≫ u =
      (pullback f g).fromSpecStalk x ≫ pullback.fst f g)
    (hr : Spec.map (CommRingCat.ofHom β) ≫ v =
      (pullback f g).fromSpecStalk x ≫ pullback.snd f g) :
    ∃ φ : TensorProduct R A B →+* (pullback f g).presheaf.stalk x,
      φ.comp Algebra.TensorProduct.includeLeftRingHom = α ∧
      φ.comp Algebra.TensorProduct.includeRight.toRingHom = β ∧
      letI := φ.toAlgebra
      ∃ M : Submonoid (TensorProduct R A B),
        IsLocalization M ((pullback f g).presheaf.stalk x) := by
  obtain ⟨φ, rfl, rfl⟩ := exists_ringHom_tensorProduct α β h
  exact ⟨φ, rfl, rfl, exists_isLocalization_tensorProduct f g u v i hu hv x φ hl hr⟩

/-- The maps from the local ring of `Y` to that of `X ×_Y Y'` through `X` and through `Y'` agree. -/
private lemma stalkMap_fst_eq_stalkMap_snd {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x : ↥(pullback f g)) :
    ((pullback.fst f g).stalkMap x).hom.comp (f.stalkMap _).hom =
      ((pullback.snd f g).stalkMap x).hom.comp (eqToHom (congrArg Y.presheaf.stalk
        (congrArg (fun k : pullback f g ⟶ Y ↦ k.base x) pullback.condition)) ≫
          g.stalkMap _).hom := by
  have e := Scheme.Hom.stalkMap_congr_hom
    (pullback.fst f g ≫ f) (pullback.snd f g ≫ g) pullback.condition x
  rw [stalkCongr_of_eq Y.presheaf (congrArg (fun k : pullback f g ⟶ Y ↦ k.base x)
    pullback.condition), Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at e
  exact congrArg CommRingCat.Hom.hom (e.trans (Category.assoc _ _ _).symm)

/-- The local ring of a fibre product at a point is a localization of the tensor product of the
local rings at its images. -/
theorem pullback_stalk_isLocalization
    {X Y Y' : Scheme} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (x' : (pullback f g).carrier) :
    let pX : pullback f g ⟶ X := pullback.fst f g
    let pY : pullback f g ⟶ Y' := pullback.snd f g
    let h : (pX ≫ f).base x' = (pY ≫ g).base x' :=
      congrArg (fun k : pullback f g ⟶ Y ↦ k.base x') pullback.condition
    let R := Y.presheaf.stalk ((pX ≫ f).base x')
    let A := X.presheaf.stalk (pX.base x')
    let B := Y'.presheaf.stalk (pY.base x')
    let C := (pullback f g).presheaf.stalk x'
    letI : Algebra R A := (f.stalkMap (pX.base x')).hom.toAlgebra
    letI : Algebra R B :=
      ((eqToHom (congrArg Y.presheaf.stalk h)) ≫ g.stalkMap (pY.base x')).hom.toAlgebra
    ∃ φ : TensorProduct R A B →+* C,
      φ.comp Algebra.TensorProduct.includeLeftRingHom = (pX.stalkMap x').hom ∧
      φ.comp Algebra.TensorProduct.includeRight.toRingHom = (pY.stalkMap x').hom ∧
      letI : Algebra (TensorProduct R A B) C := φ.toAlgebra
      ∃ M : Submonoid (TensorProduct R A B), IsLocalization M C := by
  dsimp only
  let R := Y.presheaf.stalk ((pullback.fst f g ≫ f).base x')
  let A := X.presheaf.stalk ((pullback.fst f g).base x')
  let B := Y'.presheaf.stalk ((pullback.snd f g).base x')
  have h : (pullback.fst f g ≫ f).base x' = (pullback.snd f g ≫ g).base x' :=
    congrArg (fun k : pullback f g ⟶ Y ↦ k.base x') pullback.condition
  let : Algebra R A := (f.stalkMap ((pullback.fst f g).base x')).hom.toAlgebra
  let : Algebra R B := (eqToHom (congrArg Y.presheaf.stalk h) ≫
    g.stalkMap ((pullback.snd f g).base x')).hom.toAlgebra
  have := flat_fromSpecStalk X ((pullback.fst f g).base x')
  have := flat_fromSpecStalk Y' ((pullback.snd f g).base x')
  have hu : Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ Y.fromSpecStalk _ =
      X.fromSpecStalk _ ≫ f := Scheme.SpecMap_stalkMap_fromSpecStalk f
  have hv : Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ Y.fromSpecStalk _ =
      Y'.fromSpecStalk _ ≫ g := specMap_eqToHom_stalkMap_fromSpecStalk g _ h
  have hc : ((pullback.fst f g).stalkMap x').hom.comp (algebraMap R A) =
      ((pullback.snd f g).stalkMap x').hom.comp (algebraMap R B) :=
    stalkMap_fst_eq_stalkMap_snd f g x'
  exact exists_ringHom_isLocalization_tensorProduct (R := R) (A := A) (B := B) f g
    _ _ _ hu hv x' _ _ hc (Scheme.SpecMap_stalkMap_fromSpecStalk (pullback.fst f g))
    (Scheme.SpecMap_stalkMap_fromSpecStalk (pullback.snd f g))

end AlgebraicGeometry.BaseChangeStalk
