/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.ModulesOnSites.Sheaf.SheafFlatCover

/-!
# The stalks of a flat sheaf of modules are flat

Let `Φ` be a point of a ringed site.

## Main results

* `DCAG.isFlatModuleStalk_of_isFlat_freeUniverse`: the stalk at `Φ` of a flat sheaf of modules is
  flat over the stalk of the structure sheaf.
* `DCAG.SheafOfModules.isFlat_of_mono_sheafTensorRight_map`: a sheaf of modules is flat if the
  tensor product with it preserves monomorphisms.

## References

* [Stacks Project, Tag 05VB](https://stacks.math.columbia.edu/tag/05VB)
* [Stacks Project, Tag 05VC](https://stacks.math.columbia.edu/tag/05VC)
* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w' w v' v u' u

namespace DCAG

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section General

variable [LocallySmall.{w} C]

section Family

variable {A : Type u'} [Category.{v'} A] [HasColimitsOfSize.{w, w} A]
  {FC : A → A → Type*} {CC : A → Type w'}
  [∀ (X Y : A), FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w'} A FC]
  [PreservesFilteredColimitsOfSize.{w, w} (forget A)]

/-- A finite family of elements of the fibre of a presheaf at a point of a site comes from a
single neighbourhood, which may moreover be taken to refine any prescribed neighbourhood. -/
lemma exists_toPresheafFiber_family (Φ : J.Point.{w}) (P : Cᵒᵖ ⥤ A) (X₀ : C)
    (x₀ : Φ.fiber.obj X₀) {l : ℕ} (m : Fin l → ToType (Φ.presheafFiber.obj P)) :
    ∃ (X : C) (x : Φ.fiber.obj X) (g : X ⟶ X₀), Φ.fiber.map g x = x₀ ∧
      ∃ z : Fin l → ToType (P.obj (op X)), ∀ i, Φ.toPresheafFiber X x P (z i) = m i := by
  induction l with
  | zero => exact ⟨X₀, x₀, 𝟙 X₀, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ l ih =>
    obtain ⟨X, x, g, hg, z, hz⟩ := ih (fun i => m i.castSucc)
    obtain ⟨Y, y, t, ht⟩ := Φ.toPresheafFiber_jointly_surjective (P := P) (m (Fin.last l))
    obtain ⟨W, p, q, -⟩ :=
      IsCofilteredOrEmpty.cone_objs (Φ.fiber.elementsMk X x) (Φ.fiber.elementsMk Y y)
    refine ⟨W.1, W.2, p.1 ≫ g, ?_, Fin.lastCases ((P.map q.1.op) t) fun i => (P.map p.1.op) (z i),
      Fin.lastCases ?_ ?_⟩
    · rw [Φ.fiber.map_comp]
      exact (congrArg (Φ.fiber.map g) p.2).trans hg
    · simpa [Φ.toPresheafFiber_w_apply q.1 W.2 P t, q.2] using ht
    · intro i
      simpa [Φ.toPresheafFiber_w_apply p.1 W.2 P (z i), p.2] using hz i

end Family

/-- The module form of `DCAG.exists_toPresheafFiber_family`: a finite family of elements of the
stalk of a presheaf of modules consists of germs of sections over a single neighbourhood. -/
lemma exists_toPresheafModuleFiber_family (Φ : J.Point.{w}) {R : Cᵒᵖ ⥤ RingCat.{w}}
    (M : PresheafOfModules.{w} R) (X₀ : C) (x₀ : Φ.fiber.obj X₀) {l : ℕ}
    (m : Fin l → (presheafModuleFiber Φ R).obj M) :
    ∃ (X : C) (x : Φ.fiber.obj X) (g : X ⟶ X₀), Φ.fiber.map g x = x₀ ∧
      ∃ z : Fin l → M.obj (op X), ∀ i, toPresheafModuleFiber Φ M X x (z i) = m i :=
  exists_toPresheafFiber_family Φ M.presheaf X₀ x₀ m

section Algebra

variable {R S M : Type*} [CommRing R] [Ring S] [AddCommGroup M] [Module S M] [Module R M]

/-- Flatness from a relation-factorisation criterion stated over a second, isomorphic ring. -/
lemma flat_of_ringEquiv_of_forall_exists_factorization (ε : R ≃+* S)
    (hε : ∀ (c : R) (m : M), c • m = ε c • m)
    (H : ∀ (l : ℕ) (b : Fin l → S) (y : Fin l → M), ∑ i, b i • y i = 0 →
      ∃ (k : ℕ) (B : Fin l → Fin k → S) (t : Fin k → M),
        (∀ i, y i = ∑ j, B i j • t j) ∧ ∀ j, ∑ i, B i j * b i = 0) :
    Module.Flat R M := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {c} {m} hcm => ?_
  obtain ⟨k, B, t, h1, h2⟩ := H l (fun i => ε (c i)) m (by simpa [hε] using hcm)
  refine ⟨k, fun i j => ε.symm (B i j), t, fun i => ?_, fun j => ?_⟩
  · exact (h1 i).trans (Finset.sum_congr rfl fun j _ => by rw [hε, ε.apply_symm_apply])
  · have h3 := congrArg ε.symm (h2 j)
    rw [map_sum, map_zero] at h3
    simp only [map_mul, ε.symm_apply_apply] at h3
    exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm (c i) (ε.symm (B i j))) h3

end Algebra

/-- The germ of a restricted module section is the germ of the section over the larger
neighbourhood. -/
private lemma toPresheafModuleFiber_restrictₛₗ {R : Cᵒᵖ ⥤ RingCat.{w}} (Φ : J.Point.{w})
    (M : PresheafOfModules.{w} R) {U V : C} (g : U ⟶ V) {x : Φ.fiber.obj U} {x' : Φ.fiber.obj V}
    (hx : Φ.fiber.map g x = x') (m : M.obj (op V)) :
    toPresheafModuleFiber Φ M U x (M.restrictₛₗ g.op m) = toPresheafModuleFiber Φ M V x' m :=
  hx ▸ (toPresheafModuleFiber_w Φ M g x m).symm

/-- A relation among germs at a point comes from a relation among sections over a single
neighbourhood of that point. -/
lemma exists_germ_relation (Φ : J.Point.{w}) {R : Cᵒᵖ ⥤ RingCat.{w}} (M : PresheafOfModules.{w} R)
    {l : ℕ} (b : Fin l → (Φ.presheafFiber (A := RingCat.{w})).obj R)
    (y : Fin l → (presheafModuleFiber Φ R).obj M) (hby : ∑ i, b i • y i = 0) :
    ∃ (V : C) (v : Φ.fiber.obj V) (a : Fin l → R.obj (op V)) (s : Fin l → M.obj (op V)),
      (∀ i, Φ.toPresheafFiber V v R (a i) = b i) ∧
        (∀ i, toPresheafModuleFiber Φ M V v (s i) = y i) ∧ ∑ i, a i • s i = 0 := by
  obtain ⟨@⟨X₀, x₀⟩⟩ := IsCofiltered.nonempty (C := Φ.fiber.Elements)
  obtain ⟨U₁, x₁, -, -, s₁, hs₁⟩ := exists_toPresheafModuleFiber_family Φ M X₀ x₀ y
  obtain ⟨U, x, g, hg, a, ha⟩ := exists_toPresheafFiber_family Φ R U₁ x₁ b
  have hs : ∀ i, toPresheafModuleFiber Φ M U x (M.restrictₛₗ g.op (s₁ i)) = y i := fun i =>
    (toPresheafModuleFiber_restrictₛₗ Φ M g hg _).trans (hs₁ i)
  have hrel : toPresheafModuleFiber Φ M U x (∑ i, a i • M.restrictₛₗ g.op (s₁ i)) = 0 := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hby
    rw [toPresheafModuleFiber_smul, ha i, hs i]
  obtain ⟨V, h, v, hv, hz⟩ := (toPresheafModuleFiber_eq_iff Φ M U x
    (∑ i, a i • M.restrictₛₗ g.op (s₁ i)) 0).1 (hrel.trans (map_zero _).symm)
  refine ⟨V, v, fun i => R.map h.op (a i),
    fun i => M.restrictₛₗ h.op (M.restrictₛₗ g.op (s₁ i)), fun i => ?_, fun i => ?_, ?_⟩
  · rw [Φ.toPresheafFiber_w_apply h v R (a i), hv]; exact ha i
  · exact (toPresheafModuleFiber_restrictₛₗ Φ M h hv _).trans (hs i)
  · have h0 : (M.restrictₛₗ h.op) (∑ i, a i • M.restrictₛₗ g.op (s₁ i)) = 0 := by
      rw [PresheafOfModules.restrictₛₗ_apply, hz]
      exact (map_zero ..)
    rw [map_sum] at h0
    simpa only [LinearMap.map_smulₛₗ] using h0

section Flat

variable (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- `DCAG.commRingSheafFiberIso` as a ring isomorphism. -/
noncomputable def stalkRingEquiv :
    (Φ.presheafFiber (A := CommRingCat.{w})).obj O.obj ≃+*
      (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O).obj where
  toFun := (commRingSheafFiberIso Φ O).inv.hom
  invFun := (commRingSheafFiberIso Φ O).hom.hom
  left_inv := (commRingSheafFiberIso Φ O).inv_hom_id_apply
  right_inv := (commRingSheafFiberIso Φ O).hom_inv_id_apply
  map_mul' := map_mul _
  map_add' := map_add _

/-- Stalkwise form of the local relation criterion. -/
lemma exists_germ_factorization (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (hF : SheafOfModules.HasLocalSingleRelationFactorizations O F) (l : ℕ)
    (b : Fin l → (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O).obj)
    (y : Fin l → (presheafModuleFiber Φ (commRingSheafToRingSheaf O).obj).obj F.val)
    (hby : ∑ i, b i • y i = 0) :
    ∃ (k : ℕ)
      (B : Fin l → Fin k →
        (Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O).obj)
      (t : Fin k → (presheafModuleFiber Φ (commRingSheafToRingSheaf O).obj).obj F.val),
      (∀ i, y i = ∑ j, B i j • t j) ∧ ∀ j, ∑ i, B i j * b i = 0 := by
  obtain ⟨V, v, a, s, ha, hs, hrel⟩ := exists_germ_relation Φ F.val b y hby
  obtain ⟨S, hS, hfac⟩ := hF V l a s hrel
  obtain ⟨W, p, hp, w, hw⟩ := Φ.jointly_surjective S hS v
  obtain ⟨k, t, B, hB1, hB2⟩ := hfac p hp
  have hb : ∀ i, Φ.toPresheafFiber W w (commRingSheafToRingSheaf O).obj
      ((commRingSheafToRingSheaf O).obj.map p.op (a i)) = b i := fun i => by
    rw [Φ.toPresheafFiber_w_apply p w _ (a i), hw]; exact ha i
  refine ⟨k, fun i j => Φ.toPresheafFiber W w (commRingSheafToRingSheaf O).obj (B j i),
    fun j => toPresheafModuleFiber Φ F.val W w (t j), fun i => ?_, fun j => ?_⟩
  · rw [← hs i, ← hw, toPresheafModuleFiber_w Φ F.val p w (s i), hB1 i, map_sum]
    exact Finset.sum_congr rfl fun j _ => toPresheafModuleFiber_smul Φ F.val W w (B j i) (t j)
  · have h4 := congrArg (fun z => Φ.toPresheafFiber W w (commRingSheafToRingSheaf O).obj z)
      (hB2 j 0)
    rw [map_sum, map_zero] at h4
    simp only [map_mul, hb] at h4
    exact h4

/-- The stalk of a sheaf of modules satisfying the single-relation local factorisation
criterion is a flat module over the stalk of the structure sheaf. -/
theorem isFlatModuleStalk_of_hasLocalSingleRelationFactorizations
    (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O))
    (hF : SheafOfModules.HasLocalSingleRelationFactorizations O F) :
    IsFlatModuleStalk Φ O F := by
  let _ : Module ((Φ.presheafFiber (A := RingCat.{w})).obj (commRingSheafToRingSheaf O).obj)
      (moduleStalk Φ O F) :=
    ((presheafModuleFiber Φ (commRingSheafToRingSheaf O).obj).obj F.val).isModule
  exact flat_of_ringEquiv_of_forall_exists_factorization (stalkRingEquiv Φ O)
    (fun _ _ => rfl) (exists_germ_factorization Φ O F hF)

end Flat

end General

/-! ### Flatness of stalks -/

section FlatFreeUniverse

variable [LocallySmall.{w} C]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})
  (F : _root_.SheafOfModules.{w} (commRingSheafToRingSheaf O))

/-- The stalk at a point of a site of a flat sheaf of modules is flat over the stalk of the
structure sheaf. -/
@[stacks 05VB]
theorem isFlatModuleStalk_of_isFlat_freeUniverse (Φ : J.Point.{w})
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) :
    IsFlatModuleStalk Φ O F :=
  isFlatModuleStalk_of_hasLocalSingleRelationFactorizations Φ O F
    (SheafOfModules.hasLocalSingleRelationFactorizations_of_isFlat_freeUniverse hF)

end FlatFreeUniverse

namespace SheafOfModules

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [HasSheafify J AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})
  (F : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))

/-- A sheaf of modules is flat if the tensor product with it takes the first morphism of every short
exact sequence to a monomorphism. -/
theorem isFlat_of_mono_sheafTensorRight_map
    (h : ∀ S : ShortComplex
        (_root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)),
      S.ShortExact →
        Mono (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F).map
          S.f)) :
    AlgebraicGeometry.SheafOfModules.IsFlat F := by
  have hcolim : PreservesFiniteColimits
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F) :=
    inferInstance
  let : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F).Additive :=
    (additiveFunctor_iff _).1 (rightExactFunctor_le_additiveFunctor _ _ _
      ((rightExactFunctor_iff _).2 hcolim))
  refine (exactFunctor_iff _).2 ⟨?_, hcolim⟩
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  exact fun S hS => ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi
    (F := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj F)).1
      hcolim S hS).1, h S hS⟩

end SheafOfModules

end DCAG
