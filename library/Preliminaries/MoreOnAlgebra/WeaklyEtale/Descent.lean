/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/WeaklyEtale/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.CoconeOfRingCocone
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Algebra.Category.AlgCat.FilteredColimits
public import Mathlib.RingTheory.Etale.Weakly
public import Preliminaries.CommutativeAlgebra.Limits.FlatProjection
public import Preliminaries.Tags.StacksAttribute

/-!
# Localizations, étale algebras and filtered colimits are weakly étale

## Main results

* `Algebra.weaklyEtale_of_isLocalization_etale_filteredColimit`: localizations, étale algebras and
  filtered colimits of weakly étale algebras are weakly étale.

## References

* [Stacks Project, Tag 092N](https://stacks.math.columbia.edu/tag/092N)
* [Olivier, *Anneaux absolument plats universels et épimorphismes à buts réduits*][Olivier-AF]
-/

@[expose] public section

universe u v w

section Sources

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

/-- The map `F j ⊗ F j → c.pt ⊗ c.pt`; reducible, so that `simp` sees the tensor map. -/
private abbrev tensorMap {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{w} A} (c : Cocone F) (j : J) :
    (F.obj j ⊗[A] F.obj j) →ₐ[A] (c.pt ⊗[A] c.pt) :=
  Algebra.TensorProduct.map (c.ι.app j).hom (c.ι.app j).hom

/-- The map `F j ⊗ F j → F k ⊗ F k` of a transition map; reducible like `tensorMap`. -/
private abbrev tensorTransition {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{w} A) {j k : J} (g : j ⟶ k) :
    (F.obj j ⊗[A] F.obj j) →ₐ[A] (F.obj k ⊗[A] F.obj k) :=
  Algebra.TensorProduct.map (F.map g).hom (F.map g).hom

/-- A cocone leg composed with a transition map is the cocone leg of the source. -/
private lemma hom_map_hom_apply {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{w} A} (c : Cocone F) {j k : J} (g : j ⟶ k) (a : F.obj j) :
    (c.ι.app k).hom ((F.map g).hom a) = (c.ι.app j).hom a :=
  congrArg (fun h : (F.obj j) →ₐ[A] c.pt ↦ h a) (congrArg CommAlgCat.Hom.hom (c.w g))

private lemma tensorMap_transition {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{w} A} (c : Cocone F) {j k : J} (g : j ⟶ k)
    (z : F.obj j ⊗[A] F.obj j) :
    tensorMap c k (tensorTransition F g z) = tensorMap c j z := by
  have heq : (c.ι.app k).hom.comp (F.map g).hom = (c.ι.app j).hom :=
    AlgHom.ext (hom_map_hom_apply c g)
  change ((Algebra.TensorProduct.map (c.ι.app k).hom (c.ι.app k).hom).comp
    (Algebra.TensorProduct.map (F.map g).hom (F.map g).hom)) z = _
  rw [← Algebra.TensorProduct.map_comp, heq]

private lemma exists_tensor_lift {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{w} A} {c : Cocone F} (hc : IsColimit c)
    (z : c.pt ⊗[A] c.pt) :
    ∃ (j : J) (y : F.obj j ⊗[A] F.obj j), tensorMap c j y = z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
      obtain ⟨j, a, ha⟩ := AlgebraicGeometry.exists_lift_of_isColimit hc x
      obtain ⟨k, b, hb⟩ := AlgebraicGeometry.exists_lift_of_isColimit hc y
      let m := IsFiltered.max j k
      let fj := IsFiltered.leftToMax j k
      let fk := IsFiltered.rightToMax j k
      refine ⟨m, (F.map fj).hom a ⊗ₜ[A] (F.map fk).hom b, ?_⟩
      simp only [tensorMap, Algebra.TensorProduct.map_tmul]
      rw [hom_map_hom_apply, hom_map_hom_apply]
      exact congrArg₂ (fun a b ↦ a ⊗ₜ[A] b) ha hb
  | add x y hx hy =>
      obtain ⟨j, a, ha⟩ := hx
      obtain ⟨k, b, hb⟩ := hy
      let m := IsFiltered.max j k
      let fj := IsFiltered.leftToMax j k
      let fk := IsFiltered.rightToMax j k
      refine ⟨m, tensorTransition F fj a + tensorTransition F fk b, ?_⟩
      rw [map_add, tensorMap_transition, tensorMap_transition, ha, hb]

private lemma exists_fin_tensor_lift {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{w} A} {c : Cocone F} (hc : IsColimit c)
    {n : ℕ} (z : Fin n → c.pt ⊗[A] c.pt) :
    ∃ (j : J) (y : Fin n → F.obj j ⊗[A] F.obj j),
      ∀ i, tensorMap c j (y i) = z i := by
  induction n with
  | zero => exact ⟨IsFiltered.nonempty.some, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
      obtain ⟨j, y, hy⟩ := ih (fun i ↦ z i.castSucc)
      obtain ⟨k, t, ht⟩ := exists_tensor_lift hc (z (Fin.last n))
      let m := IsFiltered.max j k
      let fj := IsFiltered.leftToMax j k
      let fk := IsFiltered.rightToMax j k
      refine ⟨m, Fin.lastCases (tensorTransition F fk t)
        (fun i ↦ tensorTransition F fj (y i)), ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun q ↦ ?_) i
      · simpa using (tensorMap_transition c fk t).trans ht
      · simpa using (tensorMap_transition c fj (y q)).trans (hy q)

private lemma lmul_map {A : Type u} [CommRing A]
    {S : Type v} [CommRing S] [Algebra A S]
    {T : Type w} [CommRing T] [Algebra A T]
    (h : S →ₐ[A] T) (z : S ⊗[A] S) :
    h ((Algebra.TensorProduct.lmul' A) z) =
      (Algebra.TensorProduct.lmul' A)
        ((Algebra.TensorProduct.map h h) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [Algebra.TensorProduct.lmul'_apply_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A relation `∑ i, μ (f i) * x i = 0` over the colimit comes from one over a stage. -/
private lemma exists_relation_of_isColimit {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{w} A} {c : Cocone F} (hc : IsColimit c)
    (hcD : IsColimit ((forget (CommAlgCat A)).mapCocone c))
    {n : ℕ} (f : Fin n → c.pt ⊗[A] c.pt) (x : Fin n → c.pt)
    (hx : ∑ i, Algebra.TensorProduct.lmul' A (f i) * x i = 0) :
    ∃ (l : J) (a : Fin n → F.obj l ⊗[A] F.obj l) (y : Fin n → F.obj l),
      (∀ i, tensorMap c l (a i) = f i) ∧ (∀ i, (c.ι.app l).hom (y i) = x i) ∧
        ∑ i, Algebra.TensorProduct.lmul' A (a i) * y i = 0 := by
  obtain ⟨j, a, ha⟩ := exists_fin_tensor_lift hc f
  obtain ⟨k, y, hy⟩ := AlgebraicGeometry.exists_fin_alg_lift hc x
  let fj := IsFiltered.leftToMax j k
  let fk := IsFiltered.rightToMax j k
  have ha' i : tensorMap c _ (tensorTransition F fj (a i)) = f i :=
    (tensorMap_transition c fj (a i)).trans (ha i)
  have hy' i : (c.ι.app _).hom ((F.map fk).hom (y i)) = x i :=
    (hom_map_hom_apply c fk (y i)).trans (hy i)
  let r : F.obj (IsFiltered.max j k) :=
    ∑ i, Algebra.TensorProduct.lmul' A (tensorTransition F fj (a i)) * (F.map fk).hom (y i)
  have hr : (c.ι.app _).hom r = 0 := by
    simp only [r, map_sum, map_mul, lmul_map (c.ι.app _).hom]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [← ha' i, ← hy' i]).trans hx
  obtain ⟨l, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcD r (0 : F.obj _)).mp
    (hr.trans (map_zero (c.ι.app _).hom).symm)
  refine ⟨l, fun i ↦ tensorTransition F g (tensorTransition F fj (a i)),
    fun i ↦ (F.map g).hom ((F.map fk).hom (y i)),
    fun i ↦ (tensorMap_transition c g _).trans (ha' i),
    fun i ↦ (hom_map_hom_apply c g _).trans (hy' i), ?_⟩
  change (F.map g).hom r = (F.map g).hom 0 at hg
  simpa [r, map_sum, map_mul, lmul_map] using hg

/-- Over a weakly étale algebra a relation `∑ i, μ (a i) * y i = 0` is trivial. -/
private lemma exists_trivialization_of_weaklyEtale {A : Type u} [CommRing A]
    (S : Type w) [CommRing S] [Algebra A S] [Algebra.WeaklyEtale A S]
    {n : ℕ} (a : Fin n → S ⊗[A] S) (y : Fin n → S)
    (h : ∑ i, Algebra.TensorProduct.lmul' A (a i) * y i = 0) :
    ∃ (q : ℕ) (b : Fin n → Fin q → S ⊗[A] S) (z : Fin q → S),
      (∀ i, y i = ∑ t, Algebra.TensorProduct.lmul' A (b i t) * z t) ∧
        ∀ t, ∑ i, a i * b i t = 0 := by
  let : Algebra (S ⊗[A] S) S := (Algebra.TensorProduct.lmul' A).toRingHom.toAlgebra
  have : Module.Flat (S ⊗[A] S) S := Algebra.WeaklyEtale.flat_lmul' A S
  exact Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h

/-- The multiplication map of a filtered colimit of weakly étale algebras is flat. -/
private lemma flat_lmul_of_isColimit {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{w} A) (c : Cocone F) (hc : IsColimit c)
    (hcD : IsColimit ((forget (CommAlgCat A)).mapCocone c))
    (hF : ∀ j, Algebra.WeaklyEtale A (F.obj j)) :
    (Algebra.TensorProduct.lmul' A (S := c.pt)).Flat := by
  let L := Algebra.TensorProduct.lmul' A (S := c.pt)
  let : Algebra (c.pt ⊗[A] c.pt) c.pt := L.toRingHom.toAlgebra
  change Module.Flat (c.pt ⊗[A] c.pt) c.pt
  refine Module.Flat.of_forall_isTrivialRelation fun {n f x} hx ↦ ?_
  obtain ⟨l, a, y, ha, hy, h⟩ := exists_relation_of_isColimit hc hcD f x hx
  have := hF l
  obtain ⟨q, b, z, hz, hb⟩ := exists_trivialization_of_weaklyEtale (F.obj l) a y h
  refine ⟨q, fun i t ↦ tensorMap c l (b i t), fun t ↦ (c.ι.app l).hom (z t), fun i ↦ ?_,
    fun t ↦ ?_⟩
  · rw [← hy i, hz i, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change _ = L (tensorMap c l (b i t)) * _
    rw [map_mul, lmul_map]
  · simp only [← ha, ← map_mul]
    rw [← map_sum, hb t, map_zero]

/-- A localization is weakly étale. -/
private lemma weaklyEtale_of_isLocalization (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] : Algebra.WeaklyEtale A B := by
  constructor
  · exact IsLocalization.flat B M
  · apply RingHom.Flat.of_bijective
    let l := Algebra.TensorProduct.lmul' A (S := B)
    let i : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
    have hii : (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) =
        Algebra.TensorProduct.includeRight := by
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext M
      ext a
      simp
    refine ⟨?_, ?_⟩
    · exact Function.LeftInverse.injective (g := i) (f := l) (fun x ↦ by
        induction x with
        | tmul x y =>
          rw [show i (l (x ⊗ₜ[A] y)) = i (x * y) by simp [l]]
          rw [map_mul]
          have hiy : i y = (Algebra.TensorProduct.includeRight :
              B →ₐ[A] B ⊗[A] B) y := congrArg (fun h : B →ₐ[A] B ⊗[A] B ↦ h y) hii
          rw [hiy]
          simp [i]
        | add x y hx hy => simp only [map_add, hx, hy])
    · exact Function.RightInverse.surjective (g := i) (f := l) (fun x ↦ by simp [l, i])

/-- A filtered colimit of weakly étale algebras is weakly étale if it is a colimit of types. -/
private lemma weaklyEtale_of_isColimit_of_forget {A : Type u} [CommRing A]
    {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{w} A) (c : Cocone F) (hc : IsColimit c)
    (hcD : IsColimit ((forget (CommAlgCat A)).mapCocone c))
    (hF : ∀ j, Algebra.WeaklyEtale A (F.obj j)) :
    Algebra.WeaklyEtale A c.pt := by
  let (j : J) : Algebra.WeaklyEtale A (F.obj j) := hF j
  let : Module.Flat A c.pt :=
    AlgebraicGeometry.flat_of_isColimit F c hc hcD (fun _ ↦ inferInstance)
  exact ⟨inferInstance, flat_lmul_of_isColimit F c hc hcD hF⟩

/-- A localization and an étale algebra over a commutative ring are weakly étale, and an
arbitrary filtered colimit of weakly étale algebras is weakly étale. -/
@[stacks 092N]
theorem Algebra.weaklyEtale_of_isLocalization_etale_filteredColimit
    (A : Type u) [CommRing A] :
    (∀ (B : Type v) [CommRing B] [Algebra A B] (M : Submonoid A)
      [IsLocalization M B], Algebra.WeaklyEtale A B) ∧
    (∀ (B : Type v) [CommRing B] [Algebra A B] [Algebra.Etale A B],
      Algebra.WeaklyEtale A B) ∧
    (∀ (J : Type w) [SmallCategory J] [IsFiltered J] [Small.{max u (w + 1)} J]
      (F : J ⥤ CommAlgCat.{w} A) (c : Cocone F), IsColimit c →
      (∀ j, Algebra.WeaklyEtale A (F.obj j)) → Algebra.WeaklyEtale A c.pt) := by
  constructor
  · intro B _ _ M _
    exact weaklyEtale_of_isLocalization A B M
  constructor
  · intro B _ _ _
    infer_instance
  · intro J _ _ _ F c hc hF
    have hcR := DCAG.CommAlgCat.isColimitForgetToCommRing hc
    have hcD : IsColimit ((forget (CommAlgCat A)).mapCocone c) :=
      isColimitOfPreserves (forget CommRingCat.{w}) hcR
    exact weaklyEtale_of_isColimit_of_forget F c hc hcD hF

end Sources
