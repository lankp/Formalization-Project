/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.WeilDivisor.ComplementCycle
public import SchemeTheory.Divisors.WeilDivisor.TorusSections
public import SchemeTheory.ToricSchemes.Points
public import SchemeTheory.ToricSchemes.Translation
public import SchemeTheory.ToricSchemes.Sumihiro.Translates
import SchemeTheory.GroupoidSchemes.ActionOfPoints

/-!
# The linearized sheaf of an invariant neighbourhood

Let a split torus `T` act on a normal variety `X` that is covered by the translates of an affine
open subscheme `B`, and let `D` be the reduced divisor on the complement of `B`.  Then `D` is
locally principal and `O(D)` carries a `T`-linearization.

## Main results

* `DCAG.Toric.exists_complementCycle_eq_orderAt`: `D` is locally principal.
* `DCAG.Toric.exists_linearization_of_forall_translate_mem`: the linearization, with its
  cocycle identity.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Lemma 1.

## Tags

Sumihiro, linearization, torus action
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Order

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {X : Over (Spec (.of k))} [ModObj (splitTorus k M) X] [LocallyOfFiniteType X.hom]
  [IsIntegral X.left] [IsNormal X.left] [IsLocallyNoetherian X.left]

/-- **Lemma 1, the divisor**: if the translates of `B` cover `X`, the reduced divisor on the
complement of `B` is locally principal. -/
theorem exists_complementCycle_eq_orderAt (B : X.left.Opens) [Nonempty B]
    (hB : ∀ x : X.left, ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate X t).left x ∈ B) (x : X.left) :
    ∃ (V : X.left.Opens) (h : X.left.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, complementCycle B y = X.left.orderAt (h : X.left.GenericFunctions) y := by
  obtain ⟨t, ht⟩ := hB x
  obtain ⟨g, hg⟩ := exists_apply_translate_eq_add_orderAt t (isWeilDivisor_complementCycle B)
  refine ⟨(ModObj.translate X t).left ⁻¹ᵁ B, g⁻¹, ht, fun y hy ↦ ?_⟩
  have h1 := Scheme.orderAt_units_zpow g (-1) y
  rw [zpow_neg_one, neg_one_mul] at h1
  have h2 := hg y
  rw [complementCycle_apply_of_mem (U := B) (p := (ModObj.translate X t).left y) hy] at h2
  rw [h1]
  lia

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] [ModObj (splitTorus k M) X] in
/-- The unit section of `X × T` is the pairing of the identity with the unit of `T`. -/
theorem torusUnitSection_eq_lift_one :
    torusUnitSection X.hom (M := M) =
      (lift (𝟙 X) (toUnit X ≫ torusPoint (k := k) (1 : Multiplicative M →* k))).left := by
  have h1 : (lift (𝟙 X) (toUnit X ≫ torusPoint (k := k)
      (1 : Multiplicative M →* k))).left ≫ pullback.fst X.hom (torusMap k M) = 𝟙 X.left :=
    congrArg (fun f : X ⟶ X ↦ f.left) (lift_fst (𝟙 X) (toUnit X ≫ torusPoint 1))
  have h2 : (lift (𝟙 X) (toUnit X ≫ torusPoint (k := k)
      (1 : Multiplicative M →* k))).left ≫ pullback.snd X.hom (torusMap k M) =
        X.hom ≫ Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.lift k k M (1 : Multiplicative M →* k)).toRingHom) :=
    congrArg (fun f : X ⟶ splitTorus k M ↦ f.left)
      (lift_snd (𝟙 X) (toUnit X ≫ torusPoint (1 : Multiplicative M →* k)))
  refine pullback.hom_ext ?_ ?_
  · exact (torusUnitSection_fst X.hom).trans h1.symm
  · exact (torusUnitSection_snd X.hom).trans h2.symm

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] in
/-- The unit of the torus acts trivially. -/
theorem torusUnitSection_comp_action :
    torusUnitSection X.hom (M := M) ≫ (shear (splitTorus k M) X).hom.left ≫
      pullback.fst X.hom (torusMap k M) = 𝟙 X.left := by
  have h : lift (𝟙 X) (toUnit X ≫ torusPoint (k := k) (1 : Multiplicative M →* k)) ≫
      (shear (splitTorus k M) X).hom ≫ fst X (splitTorus k M) = 𝟙 X := by
    have h1 : torusPoint (k := k) (M := M) 1 = 1 := MonoidHom.map_one torusPointHom
    rw [shear_hom_fst, ModObj.comp_smul, lift_snd, lift_fst, h1, MonObj.comp_one, one_smul]
  rw [torusUnitSection_eq_lift_one]
  exact congrArg (fun f : X ⟶ X ↦ f.left) h

instance isLocallyNoetherian_pullback_torus (N : Type u) [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] : IsLocallyNoetherian (pullback X.hom (torusMap k N)) := by
  have := AddMonoidAlgebra.smooth k N
  have : IsNoetherianRing (AddMonoidAlgebra k N) := Algebra.FiniteType.isNoetherianRing k _
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.fst X.hom (torusMap k N))

instance isNormal_pullback_torus (N : Type u) [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] : IsNormal (pullback X.hom (torusMap k N)) := by
  have := smooth_torusMap (k := k) (M := N)
  have : Smooth (pullback.fst X.hom (torusMap k N)) := inferInstance
  exact isNormal_of_smooth (pullback.fst X.hom (torusMap k N))

instance isIntegral_pullback_torus (N : Type u) [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] : IsIntegral (pullback X.hom (torusMap k N)) := by
  have : IrreducibleSpace ↥(pullback X.hom (torusMap k N)) :=
    irreducibleSpace_pullback_torusMap X.hom
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- The action `σ : X × T → X`, as a morphism of schemes. -/
noncomputable abbrev actionMap : pullback X.hom (torusMap k M) ⟶ X.left :=
  (shear (splitTorus k M) X).hom.left ≫ pullback.fst X.hom (torusMap k M)

omit [LocallyOfFiniteType X.hom] [IsIntegral X.left] [IsNormal X.left]
  [IsLocallyNoetherian X.left] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The action on a rational point of `X × T`. -/
theorem lift_comp_actionMap (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M) :
    (lift x t).left ≫ actionMap = (x ≫ ModObj.translate X t).left := by
  have h : lift x t ≫ (shear (splitTorus k M) X).hom ≫ fst X (splitTorus k M) =
      x ≫ ModObj.translate X t := by
    rw [shear_hom_fst, ModObj.comp_smul, lift_snd, lift_fst, ModObj.comp_translate, toUnit_unit,
      Category.id_comp]
  exact congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ X ↦ f.left) h

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
private theorem torusPoint_left_comp_torusHom {N : Type u} [AddCommGroup N] (g : M →+ N)
    (u : Multiplicative N →* k) :
    (torusPoint u).left ≫ torusHom k g =
      (torusPoint (u.comp (AddMonoidHom.toMultiplicative g))).left := by
  change Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k N u).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g)) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k M _).toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun r : AddMonoidAlgebra k M →+* k ↦ Spec.map (CommRingCat.ofHom r)) ?_
  refine AddMonoidAlgebra.ringHom_ext (fun c ↦ ?_) fun m ↦ ?_
  · change AddMonoidAlgebra.lift k k N u (AddMonoidAlgebra.mapDomain g
      (AddMonoidAlgebra.single 0 c)) = AddMonoidAlgebra.lift k k M _
        (AddMonoidAlgebra.single 0 c)
    rw [AddMonoidAlgebra.mapDomain_single, map_zero, AddMonoidAlgebra.lift_single,
      AddMonoidAlgebra.lift_single]
    simp
  · change AddMonoidAlgebra.lift k k N u (AddMonoidAlgebra.mapDomain g
      (AddMonoidAlgebra.single m 1)) = AddMonoidAlgebra.lift k k M _
        (AddMonoidAlgebra.single m 1)
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single,
      AddMonoidAlgebra.lift_single]
    rfl

omit [LocallyOfFiniteType X.hom] [IsIntegral X.left] [IsNormal X.left]
  [IsLocallyNoetherian X.left] [Module.Free ℤ M] [Module.Finite ℤ M]
  [ModObj (splitTorus k M) X] in
/-- A homomorphism of character lattices on a rational point of `X × T`. -/
theorem lift_comp_torusProductMap {N : Type u} [AddCommGroup N] (g : M →+ N)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (u : Multiplicative N →* k) :
    (lift x (torusPoint u)).left ≫ torusProductMap X.hom g =
      (lift x (torusPoint (u.comp (AddMonoidHom.toMultiplicative g)))).left := by
  have hfst {P : Type u} [AddCommGroup P] (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k P) :
      (lift x t).left ≫ pullback.fst X.hom (torusMap k P) = x.left :=
    congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ X ↦ f.left) (lift_fst x t)
  have hsnd {P : Type u} [AddCommGroup P] (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k P) :
      (lift x t).left ≫ pullback.snd X.hom (torusMap k P) = t.left :=
    congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k P ↦ f.left) (lift_snd x t)
  have hpt := torusPoint_left_comp_torusHom (k := k) g u
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ?_
    exact (congrArg ((lift x (torusPoint u)).left ≫ ·) (torusProductMap_fst X.hom g)).trans
      ((hfst _).trans (hfst _).symm)
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((lift x (torusPoint u)).left ≫ ·) (torusProductMap_snd X.hom g)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ torusHom k g) (hsnd _)).trans (hpt.trans (hsnd _).symm))

omit [LocallyOfFiniteType X.hom] [IsIntegral X.left] [IsNormal X.left]
  [IsLocallyNoetherian X.left] [Module.Free ℤ M] [Module.Finite ℤ M] in
theorem actionMap_comp_hom : actionMap (M := M) (X := X) ≫ X.hom =
    pullback.fst X.hom (torusMap k M) ≫ X.hom := by
  have h := Over.w ((shear (splitTorus k M) X).hom ≫ fst X (splitTorus k M))
  exact (Category.assoc _ _ _).trans h

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] in
private theorem torusShearMap_comp_actionMap_comp_hom
    (h : (shear (splitTorus k M) X).hom.left ≫ pullback.fst X.hom (torusMap k M) ≫ X.hom =
      pullback.fst X.hom (torusMap k M) ≫ X.hom) :
    torusShearMap X.hom ((Over.forget _).mapIso (shear (splitTorus k M) X)) h ≫
        actionMap ≫ X.hom =
      pullback.fst X.hom (torusMap k (M × M)) ≫ X.hom := by
  set Φ := (Over.forget _).mapIso (shear (splitTorus k M) X) with hΦ
  exact (congrArg (torusShearMap X.hom Φ h ≫ ·) actionMap_comp_hom).trans
    ((torusShearMap_fst_assoc X.hom Φ h X.hom).trans
      ((congrArg (torusProductMap X.hom (AddMonoidHom.inr M M) ≫ ·) h).trans
        (torusProductMap_fst_assoc X.hom _ X.hom)))

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] [ModObj (splitTorus k M) X] in
/-- A rational point of `X × T` is a pair of a rational point of `X` and a point of the torus. -/
private theorem exists_left_eq_lift_torusPoint {N : Type u} [AddCommGroup N]
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (pullback.fst X.hom (torusMap k N) ≫ X.hom)) :
    ∃ (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (u : Multiplicative N →* k),
      w.left = (lift x (torusPoint u)).left := by
  let x : 𝟙_ (Over (Spec (.of k))) ⟶ X :=
    Over.homMk (w.left ≫ pullback.fst X.hom (torusMap k N)) (by
      exact (Category.assoc _ _ _).trans (Over.w w))
  let p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k N :=
    Over.homMk (w.left ≫ pullback.snd X.hom (torusMap k N)) (by
      change (w.left ≫ pullback.snd X.hom (torusMap k N)) ≫ torusMap k N = _
      rw [Category.assoc, ← pullback.condition]
      exact Over.w w)
  obtain ⟨u, hu⟩ := torusPoint_surjective p
  refine ⟨x, u, ?_⟩
  rw [hu]
  refine pullback.hom_ext ?_ ?_
  · exact (congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ X ↦ f.left) (lift_fst x p)).symm
  · exact (congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k N ↦ f.left)
      (lift_snd x p)).symm

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] in
/-- The shear `(x, s, t) ↦ (t x, s)` on a rational point. -/
private theorem lift_comp_torusShearMap
    (h : (shear (splitTorus k M) X).hom.left ≫ pullback.fst X.hom (torusMap k M) ≫ X.hom =
      pullback.fst X.hom (torusMap k M) ≫ X.hom)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (u : Multiplicative (M × M) →* k) :
    (lift x (torusPoint u)).left ≫
        torusShearMap X.hom ((Over.forget _).mapIso (shear (splitTorus k M) X)) h =
      (lift (x ≫ ModObj.translate X
          (torusPoint (u.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.inr M M)))))
        (torusPoint (u.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.inl M M))))).left := by
  set Φ := (Over.forget _).mapIso (shear (splitTorus k M) X) with hΦ
  set s := u.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.inl M M)) with hs
  set t := u.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.inr M M)) with ht
  refine pullback.hom_ext ?_ ?_
  · have h1 : (lift x (torusPoint u)).left ≫
          torusProductMap X.hom (AddMonoidHom.inr M M) ≫ actionMap =
        (x ≫ ModObj.translate X (torusPoint t)).left :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ actionMap) (lift_comp_torusProductMap _ x u)).trans
          (lift_comp_actionMap x (torusPoint t)))
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((lift x (torusPoint u)).left ≫ ·) (torusShearMap_fst X.hom Φ h)).trans ?_
    exact h1.trans (congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ X ↦ f.left)
      (lift_fst _ _)).symm
  · have h1 : (lift x (torusPoint u)).left ≫
          torusProductMap X.hom (AddMonoidHom.inl M M) ≫ pullback.snd X.hom (torusMap k M) =
        (torusPoint s).left :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd X.hom (torusMap k M))
          (lift_comp_torusProductMap _ x u)).trans
            (congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M ↦ f.left)
              (lift_snd x (torusPoint s))))
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((lift x (torusPoint u)).left ≫ ·) (torusShearMap_snd X.hom Φ h)).trans ?_
    exact h1.trans (congrArg (fun f : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M ↦ f.left)
      (lift_snd _ _)).symm

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] in
/-- The associativity of the action on a rational point. -/
private theorem lift_comp_torusProductMap_diag_comp_actionMap
    (h : (shear (splitTorus k M) X).hom.left ≫ pullback.fst X.hom (torusMap k M) ≫ X.hom =
      pullback.fst X.hom (torusMap k M) ≫ X.hom)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (u : Multiplicative (M × M) →* k) :
    (lift x (torusPoint u)).left ≫
        torusProductMap X.hom ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) ≫ actionMap =
      (lift x (torusPoint u)).left ≫
        torusShearMap X.hom ((Over.forget _).mapIso (shear (splitTorus k M) X)) h ≫
          actionMap := by
  set s := u.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.inl M M)) with hs
  set t := u.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.inr M M)) with ht
  have hdiag : u.comp (AddMonoidHom.toMultiplicative
      ((AddMonoidHom.id M).prod (AddMonoidHom.id M))) = s * t := by
    refine MonoidHom.ext fun m ↦ ?_
    change u (Multiplicative.ofAdd (m.toAdd, m.toAdd)) =
      u (Multiplicative.ofAdd (m.toAdd, 0)) * u (Multiplicative.ofAdd (0, m.toAdd))
    rw [← map_mul, ← ofAdd_add, Prod.mk_add_mk, add_zero, zero_add]
  have hL : (lift x (torusPoint u)).left ≫
        torusProductMap X.hom ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) ≫ actionMap =
      (x ≫ ModObj.translate X (torusPoint (s * t))).left :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ actionMap) (lift_comp_torusProductMap _ x u)).trans
        ((lift_comp_actionMap x _).trans (by rw [hdiag])))
  have hR : (lift x (torusPoint u)).left ≫
        torusShearMap X.hom ((Over.forget _).mapIso (shear (splitTorus k M) X)) h ≫ actionMap =
      ((x ≫ ModObj.translate X (torusPoint t)) ≫ ModObj.translate X (torusPoint s)).left :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ actionMap) (lift_comp_torusShearMap h x u)).trans (lift_comp_actionMap _ _))
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [torusPoint_mul, ModObj.translate_mul, Category.assoc]

omit [IsIntegral X.left] [IsLocallyNoetherian X.left] in
/-- The action is associative: `σ (x, s t) = σ (σ (x, t), s)`. -/
theorem torusProductMap_diag_comp_actionMap [IsAlgClosed k] [IsSeparated X.hom]
    (h : (shear (splitTorus k M) X).hom.left ≫ pullback.fst X.hom (torusMap k M) ≫ X.hom =
      pullback.fst X.hom (torusMap k M) ≫ X.hom) :
    torusProductMap X.hom ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) ≫ actionMap =
      torusShearMap X.hom ((Over.forget _).mapIso (shear (splitTorus k M) X)) h ≫
        actionMap := by
  set W : Over (Spec (.of k)) := Over.mk (pullback.fst X.hom (torusMap k (M × M)) ≫ X.hom)
  have : LocallyOfFiniteType W.hom := by
    have := smooth_torusMap (k := k) (M := M × M)
    have : Smooth (pullback.fst X.hom (torusMap k (M × M))) := inferInstance
    change LocallyOfFiniteType (pullback.fst X.hom (torusMap k (M × M)) ≫ X.hom)
    infer_instance
  have : IsReduced W.left :=
    inferInstanceAs (IsReduced (pullback X.hom (torusMap k (M × M))))
  let F : W ⟶ X := Over.homMk
    (torusProductMap X.hom ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) ≫ actionMap) (by
      rw [Category.assoc, actionMap_comp_hom, torusProductMap_fst_assoc]
      rfl)
  set Φ := (Over.forget _).mapIso (shear (splitTorus k M) X) with hΦ
  let G : W ⟶ X := Over.homMk (torusShearMap X.hom Φ h ≫ actionMap)
    ((Category.assoc _ _ _).trans (torusShearMap_comp_actionMap_comp_hom h))
  refine congrArg (fun f : W ⟶ X ↦ f.left) (Over.hom_ext_of_points (f := F) (g := G) fun w ↦ ?_)
  obtain ⟨x, u, hw⟩ := exists_left_eq_lift_torusPoint w
  refine Over.OverMorphism.ext ?_
  change w.left ≫ torusProductMap X.hom _ ≫ actionMap =
    w.left ≫ torusShearMap X.hom Φ h ≫ actionMap
  rw [hw]
  exact lift_comp_torusProductMap_diag_comp_actionMap h x u

/-- **Lemma 1, the linearization**: there is a rational function `φ` on `X × T` with
`σ^* D = pr^* D + div φ`, equal to `1` on `X × {1}`, and satisfying
`φ (x, s t) = φ (t x, s) φ (x, t)`. -/
theorem exists_linearization_of_forall_translate_mem [IsAlgClosed k] [IsSeparated X.hom]
    (B : X.left.Opens) [Nonempty B]
    (hB : ∀ x : X.left, ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate X t).left x ∈ B)
    (h : (shear (splitTorus k M) X).hom.left ≫ pullback.fst X.hom (torusMap k M) ≫ X.hom =
      pullback.fst X.hom (torusMap k M) ≫ X.hom) :
    ∃ φ : (pullback X.hom (torusMap k M)).GenericFunctionsˣ,
      (∀ y, ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom))
            ((shear (splitTorus k M) X).hom.left y) =
          ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom)) y +
            (pullback X.hom (torusMap k M)).orderAt
              (φ : (pullback X.hom (torusMap k M)).GenericFunctions) y) ∧
      (∀ (z : genericPoints X.left) (ξ : genericPoints ↥(pullback X.hom (torusMap k M)))
        (hξ : (ξ : ↥(pullback X.hom (torusMap k M))) ⤳ torusUnitSection X.hom z.1),
        ∃ a : (pullback X.hom (torusMap k M)).presheaf.stalk (torusUnitSection X.hom z.1),
          (pullback X.hom (torusMap k M)).presheaf.stalkSpecializes hξ a =
              (φ : (pullback X.hom (torusMap k M)).GenericFunctions) ξ ∧
            (torusUnitSection X.hom).stalkMap z.1 a = 1) ∧
      ∀ (hμ : IsMaximallyDominating (torusProductMap X.hom
            ((AddMonoidHom.id M).prod (AddMonoidHom.id M))))
        (hα : IsMaximallyDominating
          (torusShearMap X.hom ((Over.forget _).mapIso (shear (splitTorus k M) X)) h))
        (hπ : IsMaximallyDominating (torusProductMap X.hom (AddMonoidHom.inr M M))),
        (torusProductMap X.hom ((AddMonoidHom.id M).prod
            (AddMonoidHom.id M))).genericPullback hμ φ =
          (torusShearMap X.hom ((Over.forget _).mapIso (shear (splitTorus k M) X))
              h).genericPullback hα φ *
            (torusProductMap X.hom (AddMonoidHom.inr M M)).genericPullback hπ φ := by
  have hloc := exists_complementCycle_eq_orderAt B hB
  obtain ⟨φ, h1, h2⟩ := exists_linearization X.hom
    ((Over.forget _).mapIso (shear (splitTorus k M) X)) (torusUnitSection X.hom)
    (torusUnitSection_fst X.hom) torusUnitSection_comp_action hloc
  refine ⟨φ, h1, h2, fun hμ hα hπ ↦ ?_⟩
  exact linearization_cocycle X.hom ((Over.forget _).mapIso (shear (splitTorus k M) X)) h
    torusUnitSection_comp_action (torusProductMap_diag_comp_actionMap h) hloc φ h1 h2 hμ hα hπ

end DCAG.Toric
