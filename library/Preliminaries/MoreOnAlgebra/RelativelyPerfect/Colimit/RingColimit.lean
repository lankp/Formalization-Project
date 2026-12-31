/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/RingColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars
import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.DirectedModel
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars

/-!
# Elements and modules over a filtered colimit of rings

Let `R` be the colimit of a filtered diagram of `R₀`-algebras `R_i`, and `A₀` a flat `R₀`-algebra.
Put `A_i = R_i ⊗ A₀` and `A = R ⊗ A₀`. Elements of `A`, their relations, and finitely presented
modules over `A` with their maps come from some `A_i`.

The index category has any size: it is replaced by a directed order `K` with a final functor
`G : K ⥤ I`.

## References

* [Stacks Project, Tag 05N7](https://stacks.math.columbia.edu/tag/05N7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace PseudoCoherence

universe uI uJ uR uA uM

/-- The map from a directed colimit of algebras to `R` is bijective if every element of `R` comes
from some term and every element of a term that is zero in `R` is zero in a later term. -/
private theorem directLimit_algebra_lift_bijective.{w, u, v}
    {J : Type w} [Preorder J] [Nonempty J] [IsDirectedOrder J] {A : Type u} [CommRing A]
    {S : J → Type v} [∀ j, CommRing (S j)] [∀ j, Algebra A (S j)]
    (f : ∀ i j, i ≤ j → S i →ₐ[A] S j) [DirectedSystem S fun i j h ↦ ⇑(f i j h)]
    {R : Type*} [CommRing R] [Algebra A R] (g : ∀ j, S j →ₐ[A] R)
    (hf : ∀ i j (h : i ≤ j) (x : S i), g j (f i j h x) = g i x)
    (hsurj : ∀ r : R, ∃ (j : J) (s : S j), g j s = r)
    (hinj : ∀ (j : J) (s : S j), g j s = 0 → ∃ (k : J) (hjk : j ≤ k), f j k hjk s = 0) :
    Function.Bijective (DirectLimit.Algebra.lift S f R g hf) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun r ↦ ?_⟩
  · induction x using DirectLimit.induction with
    | ih i s =>
      have hs : g i s = 0 := by
        rw [← DirectLimit.Algebra.lift_of (G := S) (f := f) R g hf i s]
        exact hx
      obtain ⟨k, hik, hk⟩ := hinj i s hs
      change DirectLimit.Algebra.of S f i s = 0
      rw [← DirectLimit.Algebra.of_f (hij := hik), hk, map_zero]
  · obtain ⟨j, s, rfl⟩ := hsurj r
    exact ⟨DirectLimit.Algebra.of S f j s,
      DirectLimit.Algebra.lift_of (G := S) (f := f) R g hf j s⟩

/-- A filtered category of any size has a final functor from a directed order. -/
private theorem exists_directed_final (I : Type uI) [Category.{uJ} I] [IsFiltered I] :
    ∃ (J : Type (max uI uJ)) (_ : PartialOrder J) (_ : IsDirected J (· ≤ ·))
      (_ : Nonempty J) (G : J ⥤ I), G.Final := by
  let e : I ≌ AsSmall.{0} I := AsSmall.equiv
  have : IsFiltered (AsSmall.{0} I) := IsFiltered.of_equivalence e
  obtain ⟨J, _, _, _, G, _⟩ := IsFiltered.exists_directed (AsSmall.{0} I)
  exact ⟨J, inferInstance, inferInstance, inferInstance, G ⋙ e.inverse, inferInstance⟩

/-- A cocone of rings under a diagram of algebras whose structure maps agree is a cocone of
algebras. -/
private def algebraCoconeOfRingCocone {R : Type*} [CommRing R] {J : Type*} [Category* J]
    {F : J ⥤ CommAlgCat.{uR} R} (s : Cocone (F ⋙ forget₂ (CommAlgCat.{uR} R) CommRingCat))
    (a : R →+* s.pt) (ha : ∀ j, (s.ι.app j).hom.comp (algebraMap R (F.obj j)) = a) : Cocone F :=
  letI := a.toAlgebra
  { pt := CommAlgCat.of R s.pt
    ι :=
      { app := fun j ↦ CommAlgCat.ofHom
          { __ := (s.ι.app j).hom
            commutes' := fun r ↦ RingHom.congr_fun (ha j) r }
        naturality := fun i j f ↦ by
          ext x
          exact congrArg (fun q ↦ q.hom x) (s.w f) } }

/-- The structure maps of a cocone of rings under a connected diagram of algebras agree. -/
private theorem exists_comp_algebraMap_eq {R : Type*} [CommRing R] {J : Type*} [Category* J]
    [IsConnected J] {F : J ⥤ CommAlgCat.{uR} R}
    (s : Cocone (F ⋙ forget₂ (CommAlgCat.{uR} R) CommRingCat)) :
    ∃ a : R →+* s.pt, ∀ j, (s.ι.app j).hom.comp (algebraMap R (F.obj j)) = a := by
  refine constant_of_preserves_morphisms' _ fun i j f ↦ ?_
  ext r
  change (s.ι.app i).hom (algebraMap R (F.obj i) r) = (s.ι.app j).hom (algebraMap R (F.obj j) r)
  have hw := congrArg (fun q ↦ q.hom (algebraMap R (F.obj i) r)) (s.w f)
  simpa using hw.symm

/-- A colimit of algebras over a connected category is a colimit of rings. -/
private def isColimitForgetCommAlgCat
    {R : Type*} [CommRing R] {J : Type*} [Category* J] [IsConnected J]
    {F : J ⥤ CommAlgCat.{uR} R} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((forget₂ (CommAlgCat.{uR} R) CommRingCat).mapCocone c) := by
  refine IsColimit.ofExistsUnique fun s ↦ ?_
  obtain ⟨a, ha⟩ := exists_comp_algebraMap_eq s
  let s' := algebraCoconeOfRingCocone s a ha
  refine ⟨CommRingCat.ofHom (hc.desc s').hom.toRingHom, fun j ↦ ?_, fun m hm ↦ ?_⟩
  · ext x
    exact congrArg (fun q ↦ q.hom x) (hc.fac s' j)
  · have hr (r : R) : m.hom (algebraMap R c.pt r) = a r := by
      let j : J := Classical.arbitrary J
      refine (congrArg m.hom ((c.ι.app j).hom.commutes r).symm).trans ?_
      rw [← ha j]
      exact congrArg (fun q ↦ q.hom (algebraMap R (F.obj j) r)) (hm j)
    let m' : c.pt ⟶ s'.pt :=
      letI := a.toAlgebra
      CommAlgCat.ofHom { __ := m.hom, commutes' := hr }
    have he : m' = hc.desc s' := hc.uniq s' m' fun j ↦ by
      ext x
      exact congrArg (fun q ↦ q.hom x) (hm j)
    exact congrArg (fun q ↦ CommRingCat.ofHom q.hom.toRingHom) he

/-- A colimit of algebras over a filtered category is a colimit of sets. -/
private def isColimitForgetULift {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c)) :
    IsColimit ((forget (CommAlgCat.{max uI uJ uR} R₀)).mapCocone
      ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c)) := by
  have : IsConnected I := IsFiltered.isConnected I
  have : PreservesFilteredColimitsOfSize.{uJ, uI}
      (forget CommRingCat.{max uI uJ uR}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max uI uJ uR, max uI uJ uR} _
  exact isColimitOfPreserves (forget CommRingCat.{max uI uJ uR})
    (isColimitForgetCommAlgCat hc)

/-- Every element of `R` comes from some `R_i`. -/
private theorem exists_stage_element {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (x : c.pt) : ∃ i y, (c.ι.app i).hom y = x := by
  obtain ⟨i, y, hy⟩ := Types.jointly_surjective _ (isColimitForgetULift hc) (ULift.up x)
  exact ⟨i, y.down, congrArg ULift.down hy⟩

/-- Two elements of `R_i` and `R_j` agree in `R` if and only if they agree in some `R_k`. -/
private theorem stage_elements_eq_iff {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    {i j : I} (x : F.obj i) (y : F.obj j) :
    (c.ι.app i).hom x = (c.ι.app j).hom y ↔
      ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k), (F.map f).hom x = (F.map g).hom y := by
  have h := Types.FilteredColimit.isColimit_eq_iff _ (isColimitForgetULift hc)
    (xi := ULift.up x) (xj := ULift.up y)
  change (ULift.up ((c.ι.app i).hom x) : ULift.{max uI uJ} c.pt) =
      ULift.up ((c.ι.app j).hom y) ↔
    ∃ (k : I) (f : i ⟶ k) (g : j ⟶ k),
      (ULift.up ((F.map f).hom x) : ULift.{max uI uJ} (F.obj k)) =
        ULift.up ((F.map g).hom y) at h
  simpa only [ULift.up.injEq] using h

/-- Two elements of `R_i` agree in `R` if and only if they agree in some `R_j`. -/
private theorem stage_elements_eq_iff' {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    {i : I} (x y : F.obj i) :
    (c.ι.app i).hom x = (c.ι.app i).hom y ↔
      ∃ (j : I) (f : i ⟶ j), (F.map f).hom x = (F.map f).hom y := by
  have h := Types.FilteredColimit.isColimit_eq_iff' (isColimitForgetULift hc)
    (ULift.up x) (ULift.up y)
  change (ULift.up ((c.ι.app i).hom x) : ULift.{max uI uJ} c.pt) =
      ULift.up ((c.ι.app i).hom y) ↔
    ∃ (j : I) (f : i ⟶ j),
      (ULift.up ((F.map f).hom x) : ULift.{max uI uJ} (F.obj j)) =
        ULift.up ((F.map f).hom y) at h
  simpa only [ULift.up.injEq] using h

/-- Finitely many equalities in `R` between elements of `R_i` hold in some `R_j`. -/
private theorem exists_stage_finite_equalities {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    {σ : Type*} [Finite σ] {i : I} (x y : σ → F.obj i)
    (h : ∀ a, (c.ι.app i).hom (x a) = (c.ι.app i).hom (y a)) :
    ∃ (j : I) (f : i ⟶ j), ∀ a, (F.map f).hom (x a) = (F.map f).hom (y a) := by
  let := Fintype.ofFinite σ
  choose j f hf using fun a ↦ (stage_elements_eq_iff' hc (x a) (y a)).mp (h a)
  let s := IsFiltered.cocone (Discrete.functor fun a ↦ Under.mk (f a))
  refine ⟨s.pt.right, s.pt.hom, fun a ↦ ?_⟩
  have hw : f a ≫ (s.ι.app ⟨a⟩).right = s.pt.hom := Under.w (s.ι.app ⟨a⟩)
  rw [← hw, F.map_comp]
  exact congrArg (fun z ↦ (F.map (s.ι.app ⟨a⟩).right).hom z) (hf a)

/-- The composition `A_i → A_j → A` is `A_i → A`. -/
private theorem stageToLimitMap_comp_stageMap {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] {i j : I} (f : i ⟶ j)
    (y : stageAlgebra F A₀ i) :
    stageToLimitMap c A₀ j (stageMap F A₀ f y) = stageToLimitMap c A₀ i y := by
  have : (stageToLimitMap c A₀ j).comp (stageMap F A₀ f) = stageToLimitMap c A₀ i := by
    ext x
    all_goals simp [stageToLimitMap, stageMap]
  exact RingHom.congr_fun this y

/-- Every element of `A` comes from some `A_i`. -/
private theorem exists_stage_tensor_element {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    (c : Cocone F) (hc : ∀ x : c.pt, ∃ i y, (c.ι.app i).hom y = x)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] (x : c.pt ⊗[R₀] A₀) :
    ∃ (i : I) (y : stageAlgebra F A₀ i), stageToLimitMap c A₀ i y = x := by
  induction x using TensorProduct.inductionOn with
  | tmul x a =>
    obtain ⟨i, y, hy⟩ := hc x
    exact ⟨i, y ⊗ₜ a, by simp [stageToLimitMap, Algebra.TensorProduct.map_tmul, hy]⟩
  | add x z hx hz =>
    obtain ⟨i, y, rfl⟩ := hx
    obtain ⟨j, w, rfl⟩ := hz
    refine ⟨IsFiltered.max i j, stageMap F A₀ (IsFiltered.leftToMax i j) y +
      stageMap F A₀ (IsFiltered.rightToMax i j) w, ?_⟩
    rw [map_add, stageToLimitMap_comp_stageMap, stageToLimitMap_comp_stageMap]

/-- A diagram of algebras over an order is a directed system. -/
private theorem directedSystem_commAlgCat {R₀ : Type*} [CommRing R₀] {K : Type*} [Preorder K]
    (F : K ⥤ CommAlgCat.{uR} R₀) :
    DirectedSystem (fun k ↦ F.obj k) fun _ _ h ↦ ⇑(F.map (homOfLE h)).hom where
  map_self k x := by
    change (F.map (𝟙 k)).hom x = x
    simp
  map_map _ _ _ h h' x := by
    rw [← CommAlgCat.comp_apply, ← F.map_comp, homOfLE_comp]

/-- The homomorphisms `A_i → A_j` over the directed order `K`. -/
private def stageDirectedMap {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] (F : I ⥤ CommAlgCat.{uR} R₀)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀]
    {K : Type*} [PartialOrder K] (G : K ⥤ I) (j k : K) (h : j ≤ k) :
    stageAlgebra F A₀ (G.obj j) →ₐ[R₀] stageAlgebra F A₀ (G.obj k) :=
  Algebra.TensorProduct.map (F.map (G.map (homOfLE h))).hom (AlgHom.id R₀ A₀)

/-- `stageDirectedMap` is `stageMap`. -/
private theorem stageDirectedMap_apply {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] (F : I ⥤ CommAlgCat.{uR} R₀)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀]
    {K : Type*} [PartialOrder K] (G : K ⥤ I) (j k : K) (h : j ≤ k) (y) :
    stageDirectedMap F A₀ G j k h y = stageMap F A₀ (G.map (homOfLE h)) y := rfl

/-- The homomorphisms `A_i → A_j` are functorial. -/
private theorem stageMap_comp {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] (F : I ⥤ CommAlgCat.{uR} R₀)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] {a b d : I} (u : a ⟶ b) (v : b ⟶ d)
    (z : stageAlgebra F A₀ a) :
    stageMap F A₀ (u ≫ v) z = stageMap F A₀ v (stageMap F A₀ u z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x a => simp [stageMap, Algebra.TensorProduct.map_tmul]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The rings `A_i` over the directed order `K` form a directed system. -/
private theorem stageDirectedSystem {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] (F : I ⥤ CommAlgCat.{uR} R₀)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀]
    {K : Type*} [PartialOrder K] (G : K ⥤ I) :
    DirectedSystem (fun j : K ↦ stageAlgebra F A₀ (G.obj j))
      fun j k h ↦ ⇑(stageDirectedMap F A₀ G j k h) where
  map_self j y := by
    rw [stageDirectedMap_apply]
    rw [show G.map (homOfLE (le_refl j)) = 𝟙 _ from G.map_id j]
    induction y using TensorProduct.inductionOn with
    | tmul x a => simp [stageMap]
    | add y z hy hz => simp only [map_add, hy, hz]
  map_map {i j k} hij hjk y := by
    simp only [stageDirectedMap_apply]
    rw [← stageMap_comp, ← G.map_comp, homOfLE_comp]

/-- An element of `A_i` that is zero in `A` is zero in some `A_j`, if finite families of elements of
`R_i` have this property. -/
private theorem exists_stage_tensor_eq_zero {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀] {i : I}
    (hc : ∀ (k : ℕ) (x : Fin k → F.obj i), (∀ a, (c.ι.app i).hom (x a) = 0) →
      ∃ (j : I) (f : i ⟶ j), ∀ a, (F.map f).hom (x a) = 0)
    (y : stageAlgebra F A₀ i) (hy : stageToLimitMap c A₀ i y = 0) :
    ∃ (j : I) (f : i ⟶ j), stageMap F A₀ f y = 0 := by
  classical
  obtain ⟨T, rfl⟩ := TensorProduct.exists_finset y
  rw [← Finset.sum_coe_sort] at hy ⊢
  simp only [stageToLimitMap, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq] at hy
  obtain ⟨k, a, z, hn, hm⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective
    R₀ (m := fun p : T ↦ (c.ι.app i).hom p.1.1) (n := fun p : T ↦ p.1.2)
    (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective) hy
  obtain ⟨j, f, hf⟩ := hc k (fun l ↦ ∑ p : T, a p l • p.1.1) (fun l ↦ by
    have h := hm l; simp only at h; rw [← h, map_sum]; simp only [map_smul])
  refine ⟨j, f, ?_⟩
  simp only [stageMap, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
  have hn' : ∀ p : T, p.1.2 = ∑ l, a p l • z l := hn
  simp_rw [hn', TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [← TensorProduct.sum_tmul]
  have := hf l
  simp only [map_sum, map_smul] at this
  rw [this, TensorProduct.zero_tmul]

/-- An element of `A_i` that is zero in `A` is zero in some `A_j`. -/
private theorem exists_stage_tensor_eq_zero_of_isColimit {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀] {i : I}
    (y : stageAlgebra F A₀ i) (hy : stageToLimitMap c A₀ i y = 0) :
    ∃ (j : I) (f : i ⟶ j), stageMap F A₀ f y = 0 := by
  refine exists_stage_tensor_eq_zero c A₀ (fun k x hx ↦ ?_) y hy
  obtain ⟨j, f, hf⟩ := exists_stage_finite_equalities hc x (fun _ ↦ 0)
    (fun a ↦ by rw [hx a, map_zero])
  exact ⟨j, f, fun a ↦ by rw [hf a, map_zero]⟩

/-- The set `A` is the colimit of the sets `A_i`. -/
private def isColimitForgetStageUnderCocone {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{uR} R₀} {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀] :
    IsColimit (((commAlgCatEquivUnder (CommRingCat.of (ULift.{uR} A₀))).inverse ⋙
      forget (CommAlgCat.{max uR uA} (ULift.{uR} A₀))).mapCocone (stageUnderCocone c A₀)) := by
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨i, y, hy⟩ := exists_stage_tensor_element c (exists_stage_element hc) A₀ x
    exact ⟨i, y, hy.symm⟩
  · intro i x y hxy
    change stageAlgebra F A₀ i at x y
    change stageToLimitMap c A₀ i x = stageToLimitMap c A₀ i y at hxy
    have hz : stageToLimitMap c A₀ i (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨j, f, hf⟩ := exists_stage_tensor_eq_zero_of_isColimit hc A₀ (x - y) hz
    refine ⟨j, f, ?_⟩
    change stageMap F A₀ f x = stageMap F A₀ f y
    exact sub_eq_zero.mp (by simpa only [map_sub] using hf)

/-- Two parallel morphisms into `G k` agree after a morphism `G k → G k'`. -/
private theorem final_exists_coeq_le {I : Type uI} [Category.{uJ} I] {K : Type*}
    [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final] {i : I} {k : K}
    (s s' : i ⟶ G.obj k) : ∃ (k' : K) (h : k ≤ k'),
      s ≫ G.map (homOfLE h) = s' ≫ G.map (homOfLE h) := by
  obtain ⟨k', t, ht⟩ := Functor.Final.exists_coeq G s s'
  exact ⟨k', leOfHom t, by rwa [show homOfLE (leOfHom t) = t from rfl]⟩

/-- Every element of `A` comes from some `A_i` with `i` in `K`. -/
private theorem exists_directed_stage_tensor_element {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀]
    {K : Type*} [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final]
    (x : c.pt ⊗[R₀] A₀) :
    ∃ (k : K) (y : stageAlgebra F A₀ (G.obj k)), stageToLimitMap c A₀ (G.obj k) y = x := by
  obtain ⟨i, y, rfl⟩ := exists_stage_tensor_element c (exists_stage_element hc) A₀ x
  obtain ⟨k, ⟨t⟩⟩ := ((Functor.final_iff_of_isFiltered G).1 inferInstance).1 i
  exact ⟨k, stageMap F A₀ t y, stageToLimitMap_comp_stageMap c A₀ t y⟩

/-- An element of `A_i` that is zero in `A` is zero in some `A_j` with `j` in `K`. -/
private theorem exists_directed_stage_tensor_eq_zero {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    {K : Type*} [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final]
    {k : K} (y : stageAlgebra F A₀ (G.obj k)) (hy : stageToLimitMap c A₀ (G.obj k) y = 0) :
    ∃ (k' : K) (h : k ≤ k'), stageDirectedMap F A₀ G k k' h y = 0 := by
  obtain ⟨i, f, hf⟩ := exists_stage_tensor_eq_zero_of_isColimit hc A₀ y hy
  obtain ⟨k₁, ⟨t⟩⟩ := ((Functor.final_iff_of_isFiltered G).1 inferInstance).1 i
  obtain ⟨k₂, hk₁, hk₂⟩ := directed_of (· ≤ ·) k k₁
  obtain ⟨k', h', he⟩ := final_exists_coeq_le G (f ≫ t ≫ G.map (homOfLE hk₂))
    (G.map (homOfLE hk₁))
  refine ⟨k', hk₁.trans h', ?_⟩
  have hmap : G.map (homOfLE (hk₁.trans h')) = G.map (homOfLE hk₁) ≫ G.map (homOfLE h') :=
    G.map_comp (homOfLE hk₁) (homOfLE h')
  rw [stageDirectedMap_apply, hmap, ← he]
  simp only [Category.assoc, stageMap_comp F A₀ f, hf, map_zero]

/-- The ring `A` is the directed colimit of the `A_i` over `K`. -/
private theorem stage_directLimit_lift_bijective {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    {K : Type*} [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final] :
    letI := stageDirectedSystem F A₀ G
    Function.Bijective (DirectLimit.Algebra.lift (fun k : K ↦ stageAlgebra F A₀ (G.obj k))
      (stageDirectedMap F A₀ G) (c.pt ⊗[R₀] A₀)
      (fun k ↦ Algebra.TensorProduct.map (c.ι.app (G.obj k)).hom (AlgHom.id R₀ A₀))
      (fun _ _ h y ↦ stageToLimitMap_comp_stageMap c A₀ (G.map (homOfLE h)) y)) := by
  let := stageDirectedSystem F A₀ G
  exact directLimit_algebra_lift_bijective _ _ _
    (fun x ↦ exists_directed_stage_tensor_element hc A₀ G x)
    (fun k y hy ↦ exists_directed_stage_tensor_eq_zero hc A₀ G y hy)

/-- A finitely presented module over `A` is the base change of one over some `A_i` (Stacks 05N7). -/
private theorem exists_directed_stage_finitePresentation_baseChange {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    {K : Type*} [PartialOrder K] [IsDirectedOrder K] [Nonempty K]
    (G : K ⥤ I) [G.Final]
    (M : Type*) [AddCommGroup M] [Module (c.pt ⊗[R₀] A₀) M]
    [Module.FinitePresentation (c.pt ⊗[R₀] A₀) M] :
    ∃ (k : K) (Mi : Type (max uR uA)) (_ : AddCommGroup Mi)
      (_ : Module (stageAlgebra F A₀ (G.obj k)) Mi),
      letI := (stageToLimitMap c A₀ (G.obj k)).toAlgebra
      Module.FinitePresentation (stageAlgebra F A₀ (G.obj k)) Mi ∧
        Nonempty ((c.pt ⊗[R₀] A₀) ⊗[stageAlgebra F A₀ (G.obj k)] Mi ≃ₗ[c.pt ⊗[R₀] A₀] M) := by
  let := stageDirectedSystem F A₀ G
  let : ∀ k : K, Algebra (stageAlgebra F A₀ (G.obj k)) (c.pt ⊗[R₀] A₀) := fun k ↦
    (stageToLimitMap c A₀ (G.obj k)).toAlgebra
  have htower : ∀ k : K, IsScalarTower R₀ (stageAlgebra F A₀ (G.obj k)) (c.pt ⊗[R₀] A₀) :=
    fun k ↦ IsScalarTower.of_algebraMap_eq fun r ↦
      ((Algebra.TensorProduct.map (c.ι.app (G.obj k)).hom (AlgHom.id R₀ A₀)).commutes r).symm
  have hbij := stage_directLimit_lift_bijective hc A₀ G
  obtain ⟨h1, -, -⟩ :=
    Module.exists_finitePresentation_and_baseChange_eq_of_lift_bijective.{_, _, _, _, 0}
    (stageDirectedMap F A₀ G)
    (fun _ _ h y ↦ stageToLimitMap_comp_stageMap c A₀ (G.map (homOfLE h)) y) hbij
  obtain ⟨k, Mk, _, _, hfp, ⟨e⟩⟩ := h1 M
  exact ⟨k, Mk, inferInstance, inferInstance, hfp, ⟨e⟩⟩

/-- The elements above a given one in a directed order are directed. -/
private theorem isDirectedOrder_upperSet {K : Type*} [PartialOrder K] [IsDirectedOrder K]
    (k : K) : IsDirectedOrder {l : K // k ≤ l} := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨m, ha, hb⟩ := directed_of (· ≤ ·) a.1 b.1
  exact ⟨⟨m, a.2.trans ha⟩, ha, hb⟩

/-- The algebra `A` over `A_k` is the directed colimit of the `A_l` with `l` above `k`. -/
private theorem stage_above_directLimit_lift_bijective {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    {K : Type*} [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final]
    (k : K) :
    letI := isDirectedOrder_upperSet k
    letI := fun l : {l : K // k ≤ l} ↦
      (stageDirectedMap F A₀ G k l.1 l.2).toRingHom.toAlgebra
    letI := (stageToLimitMap c A₀ (G.obj k)).toAlgebra
    letI := stageDirectedSystem F A₀ G
    ∃ (f : ∀ l l' : {l : K // k ≤ l}, l ≤ l' →
        stageAlgebra F A₀ (G.obj l.1) →ₐ[stageAlgebra F A₀ (G.obj k)]
          stageAlgebra F A₀ (G.obj l'.1))
      (_hf₀ : ∀ l l' h y, f l l' h y = stageDirectedMap F A₀ G l.1 l'.1 h y)
      (_ : DirectedSystem (fun l : {l : K // k ≤ l} ↦ stageAlgebra F A₀ (G.obj l.1))
        fun l l' h ↦ ⇑(f l l' h))
      (g : ∀ l : {l : K // k ≤ l}, stageAlgebra F A₀ (G.obj l.1) →ₐ[stageAlgebra F A₀ (G.obj k)]
          c.pt ⊗[R₀] A₀)
      (_hg₀ : ∀ l y, g l y = stageToLimitMap c A₀ (G.obj l.1) y)
      (hf : ∀ l l' h y, g l' (f l l' h y) = g l y),
      Function.Bijective (DirectLimit.Algebra.lift _ f _ g hf) := by
  let := isDirectedOrder_upperSet k
  let := stageDirectedSystem F A₀ G
  let := fun l : {l : K // k ≤ l} ↦
    (stageDirectedMap F A₀ G k l.1 l.2).toRingHom.toAlgebra
  let := (stageToLimitMap c A₀ (G.obj k)).toAlgebra
  have hmm := fun (a b d : K) (h₁ : a ≤ b) (h₂ : b ≤ d) (y : stageAlgebra F A₀ (G.obj a)) ↦
    DirectedSystem.map_map (f := fun j k h ↦ ⇑(stageDirectedMap F A₀ G j k h)) h₁ h₂ y
  let f : ∀ l l' : {l : K // k ≤ l}, l ≤ l' →
      stageAlgebra F A₀ (G.obj l.1) →ₐ[stageAlgebra F A₀ (G.obj k)]
        stageAlgebra F A₀ (G.obj l'.1) := fun l l' h ↦
    { stageDirectedMap F A₀ G l.1 l'.1 h with
      commutes' := fun y ↦ hmm _ _ _ l.2 h y }
  let g : ∀ l : {l : K // k ≤ l}, stageAlgebra F A₀ (G.obj l.1) →ₐ[stageAlgebra F A₀ (G.obj k)]
      c.pt ⊗[R₀] A₀ := fun l ↦
    { stageToLimitMap c A₀ (G.obj l.1) with
      commutes' := fun y ↦
        stageToLimitMap_comp_stageMap c A₀ (G.map (homOfLE l.2)) y }
  have hf : ∀ l l' h y, g l' (f l l' h y) = g l y := fun l l' h y ↦
    stageToLimitMap_comp_stageMap c A₀ (G.map (homOfLE h)) y
  have hds : DirectedSystem (fun l : {l : K // k ≤ l} ↦ stageAlgebra F A₀ (G.obj l.1))
      fun l l' h ↦ ⇑(f l l' h) :=
    { map_self := fun l y ↦ DirectedSystem.map_self
        (f := fun j k h ↦ ⇑(stageDirectedMap F A₀ G j k h)) y
      map_map := fun {_ _ _} h₁ h₂ y ↦ hmm _ _ _ h₁ h₂ y }
  refine ⟨f, fun _ _ _ _ ↦ rfl, hds, g, fun _ _ ↦ rfl, hf, ?_⟩
  refine directLimit_algebra_lift_bijective f g hf (fun r ↦ ?_) (fun l y hy ↦ ?_)
  · obtain ⟨m, y, rfl⟩ := exists_directed_stage_tensor_element hc A₀ G r
    obtain ⟨n, hkn, hmn⟩ := directed_of (· ≤ ·) k m
    exact ⟨⟨n, hkn⟩, stageDirectedMap F A₀ G m n hmn y,
      stageToLimitMap_comp_stageMap c A₀ (G.map (homOfLE hmn)) y⟩
  · obtain ⟨m, hlm, hm⟩ := exists_directed_stage_tensor_eq_zero hc A₀ G y hy
    exact ⟨⟨m, l.2.trans hlm⟩, hlm, hm⟩

/-- A map over `A` between base changes of modules over `A_k`, the first finitely presented, comes
from some `A_l`, and two maps over `A_k` that agree over `A` agree over some `A_l` (Stacks 05N7). -/
private theorem stage_above_finitePresentation_baseChange.{uM', uN'} {R₀ : Type uR}
    [CommRing R₀] {I : Type uI} [Category.{uJ} I] [IsFiltered I] {F : I ⥤ CommAlgCat.{uR} R₀}
    {c : Cocone F}
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    {K : Type*} [PartialOrder K] [IsDirectedOrder K] [Nonempty K] (G : K ⥤ I) [G.Final]
    (k : K) :
    letI := fun l : {l : K // k ≤ l} ↦
      (stageDirectedMap F A₀ G k l.1 l.2).toRingHom.toAlgebra
    letI := fun l : {l : K // k ≤ l} ↦ (stageToLimitMap c A₀ (G.obj l.1)).toAlgebra
    letI := (stageToLimitMap c A₀ (G.obj k)).toAlgebra
    ∃ (_ : ∀ l : {l : K // k ≤ l}, IsScalarTower (stageAlgebra F A₀ (G.obj k))
        (stageAlgebra F A₀ (G.obj l.1)) (c.pt ⊗[R₀] A₀)),
    (∀ (M : Type uM') [AddCommGroup M] [Module (stageAlgebra F A₀ (G.obj k)) M]
        [Module.FinitePresentation (stageAlgebra F A₀ (G.obj k)) M]
        (N : Type uN') [AddCommGroup N] [Module (stageAlgebra F A₀ (G.obj k)) N]
        (φ : (c.pt ⊗[R₀] A₀) ⊗[stageAlgebra F A₀ (G.obj k)] M →ₗ[c.pt ⊗[R₀] A₀]
          (c.pt ⊗[R₀] A₀) ⊗[stageAlgebra F A₀ (G.obj k)] N),
        ∃ (l : {l : K // k ≤ l})
          (φl : stageAlgebra F A₀ (G.obj l.1) ⊗[stageAlgebra F A₀ (G.obj k)] M →ₗ[
              stageAlgebra F A₀ (G.obj l.1)]
              stageAlgebra F A₀ (G.obj l.1) ⊗[stageAlgebra F A₀ (G.obj k)] N),
          ∀ x, φ (LinearMap.rTensor M (IsScalarTower.toAlgHom (stageAlgebra F A₀ (G.obj k))
              (stageAlgebra F A₀ (G.obj l.1)) (c.pt ⊗[R₀] A₀)).toLinearMap x) =
            LinearMap.rTensor N (IsScalarTower.toAlgHom (stageAlgebra F A₀ (G.obj k))
              (stageAlgebra F A₀ (G.obj l.1)) (c.pt ⊗[R₀] A₀)).toLinearMap (φl x)) ∧
    (∀ (M : Type uM') [AddCommGroup M] [Module (stageAlgebra F A₀ (G.obj k)) M]
        [Module.Finite (stageAlgebra F A₀ (G.obj k)) M]
        (N : Type uN') [AddCommGroup N] [Module (stageAlgebra F A₀ (G.obj k)) N]
        (u u' : M →ₗ[stageAlgebra F A₀ (G.obj k)] N),
        u.baseChange (c.pt ⊗[R₀] A₀) = u'.baseChange (c.pt ⊗[R₀] A₀) →
          ∃ l : {l : K // k ≤ l}, u.baseChange (stageAlgebra F A₀ (G.obj l.1)) =
            u'.baseChange (stageAlgebra F A₀ (G.obj l.1))) := by
  let := isDirectedOrder_upperSet k
  let := fun l : {l : K // k ≤ l} ↦
    (stageDirectedMap F A₀ G k l.1 l.2).toRingHom.toAlgebra
  let := fun l : {l : K // k ≤ l} ↦ (stageToLimitMap c A₀ (G.obj l.1)).toAlgebra
  let := (stageToLimitMap c A₀ (G.obj k)).toAlgebra
  have htower : ∀ l : {l : K // k ≤ l}, IsScalarTower (stageAlgebra F A₀ (G.obj k))
      (stageAlgebra F A₀ (G.obj l.1)) (c.pt ⊗[R₀] A₀) := fun l ↦
    IsScalarTower.of_algebraMap_eq fun y ↦
      (stageToLimitMap_comp_stageMap c A₀ (G.map (homOfLE l.2)) y).symm
  obtain ⟨f, hf₀, hds, g, hg₀, hf, hbij⟩ := stage_above_directLimit_lift_bijective hc A₀ G k
  have hg : ∀ l, g l = IsScalarTower.toAlgHom (stageAlgebra F A₀ (G.obj k))
      (stageAlgebra F A₀ (G.obj l.1)) (c.pt ⊗[R₀] A₀) := fun l ↦ AlgHom.ext (hg₀ l)
  have hf' : ∀ l l' (h : l ≤ l') y, algebraMap (stageAlgebra F A₀ (G.obj l'.1))
      (c.pt ⊗[R₀] A₀) (f l l' h y) = algebraMap (stageAlgebra F A₀ (G.obj l.1))
      (c.pt ⊗[R₀] A₀) y := fun l l' h y ↦ by
    simpa [hg] using hf l l' h y
  have hbij' : Function.Bijective (DirectLimit.Algebra.lift _ f (c.pt ⊗[R₀] A₀)
      (fun l ↦ IsScalarTower.toAlgHom (stageAlgebra F A₀ (G.obj k))
        (stageAlgebra F A₀ (G.obj l.1)) (c.pt ⊗[R₀] A₀)) hf') := by
    have hfun : (fun l : {l : K // k ≤ l} ↦ IsScalarTower.toAlgHom (stageAlgebra F A₀ (G.obj k))
        (stageAlgebra F A₀ (G.obj l.1)) (c.pt ⊗[R₀] A₀)) = g := funext fun l ↦ (hg l).symm
    subst hfun
    exact hbij
  have h05N7 :=
    Module.exists_finitePresentation_and_baseChange_eq_of_lift_bijective.{_, _, _, uM', uN'}
      f hf' hbij'
  exact ⟨htower, fun M _ _ _ N _ _ φ ↦ h05N7.2.1 M N φ, fun M _ _ _ N _ _ u u' h ↦
    h05N7.2.2 M N u u' h⟩

end PseudoCoherence
