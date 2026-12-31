/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Sumihiro.Sections
public import SchemeTheory.ToricSchemes.Sumihiro.Weights
public import SchemeTheory.Divisors.WeilDivisor.TorusWeights
public import SchemeTheory.Divisors.WeilDivisor.AffineComplement
public import SchemeTheory.ToricSchemes.StableOpen
public import SchemeTheory.ToricSchemes.Points
import SchemeTheory.Divisors.GenericFunctions.Sections

/-!
# Sumihiro's theorem for split tori

A normal variety with an action of a split torus, covered by the translates of an affine open
subscheme, is covered by stable affine open subschemes.

## Main results

* `DCAG.Toric.exists_isAffineOpen_isStable_of_forall_translate_mem`.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Theorem 5.

## Tags

torus action, Sumihiro, stable affine open
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Order TopologicalSpace HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {X : Over (Spec (.of k))} [ModObj (splitTorus k M) X] [LocallyOfFiniteType X.hom]
  [IsIntegral X.left] [IsNormal X.left] [IsLocallyNoetherian X.left]

/-- Some nonzero element of an algebraically closed field is not an `n`-th root of unity. -/
private theorem exists_ne_zero_pow_ne_one [IsAlgClosed k] {n : ℕ} (hn : 0 < n) :
    ∃ u : k, u ≠ 0 ∧ u ^ n ≠ 1 := by
  classical
  have : Infinite k := IsAlgClosed.instInfinite
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset
    (insert 0 (Polynomial.nthRoots n (1 : k)).toFinset)
  rw [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn, not_or] at hu
  exact ⟨u, hu.1, hu.2⟩

/-- The characters of the torus separate the character lattice. -/
theorem eq_of_forall_character_eq [IsAlgClosed k] (m m' : M)
    (h : ∀ t : Multiplicative M →* k, t (.ofAdd m) = t (.ofAdd m')) : m = m' := by
  classical
  by_contra hne
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨i, hi⟩ : ∃ i, b.repr (m - m') i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (sub_eq_zero.1 (b.repr.injective (by rw [map_zero]; exact Finsupp.ext h0)))
  set e := b.repr (m - m') i with he
  obtain ⟨u, hu0, hu⟩ := exists_ne_zero_pow_ne_one (k := k) (Int.natAbs_pos.2 hi)
  let χ : Multiplicative M →* k := (Units.coeHom k).comp ((zpowersHom kˣ (Units.mk0 u hu0)).comp
    (AddMonoidHom.toMultiplicative ((Finsupp.applyAddHom i).comp
      b.repr.toLinearMap.toAddMonoidHom)))
  have hχ (x : M) : χ (.ofAdd x) = u ^ b.repr x i := by
    change ((Units.mk0 u hu0 ^ b.repr x i : kˣ) : k) = _
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have h1 := h χ
  rw [hχ, hχ] at h1
  have h2 : u ^ e = 1 := by
    rw [he, map_sub, Finsupp.sub_apply, zpow_sub₀ hu0, h1, div_self (zpow_ne_zero _ hu0)]
  rcases Int.natAbs_eq e with h3 | h3
  · rw [h3, zpow_natCast] at h2
    exact hu h2
  · rw [h3, zpow_neg, zpow_natCast, inv_eq_one] at h2
    exact hu h2

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] in
/-- The value of a character at a rational point, as a constant on the base. -/
theorem torusPoint_appTop_character (t : Multiplicative M →* k) (m : M) :
    (torusPoint t).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.single m 1)) = (Scheme.ΓSpecIso (.of k)).inv (t (.ofAdd m)) := by
  refine (congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (AddMonoidAlgebra.lift k k M t).toRingHom)) (AddMonoidAlgebra.single m 1))).symm.trans ?_
  change (Scheme.ΓSpecIso (.of k)).inv (AddMonoidAlgebra.lift k k M t
    (AddMonoidAlgebra.single m 1)) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]

/-- The translation by a point of the torus. -/
noncomputable abbrev translation (t : Multiplicative M →* k) : X.left ≅ X.left :=
  (Over.forget _).mapIso (ModObj.translateIso X (torusPoint t))

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsNormal X.left]
  [IsLocallyNoetherian X.left] [ModObj (splitTorus k M) X] in
theorem genericPullback_eq_of_eq {A B : Scheme.{u}} {q q' : A ⟶ B}
    (e : q = q') (hq : IsMaximallyDominating q) (hq' : IsMaximallyDominating q')
    (c : B.GenericFunctions) : q.genericPullback hq c = q'.genericPullback hq' c := by
  subst e
  rfl

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsNormal X.left]
  [IsLocallyNoetherian X.left] in
/-- The translations fix the generic point. -/
private theorem translation_genericPoint (t : Multiplicative M →* k) :
    (translation (X := X) t).hom (genericPoint X.left) = genericPoint X.left := by
  have h := (isMaximallyDominating_of_flat (translation (X := X) t).hom).mapsTo
    (Scheme.genericPoint_mem_genericPoints X.left)
  rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at h

/-- The inclusion of `X × {t}` into `X × T`. -/
private noncomputable def torusPointSection (t : Multiplicative M →* k) :
    X.left ⟶ pullback X.hom (torusMap k M) :=
  (lift (𝟙 X) (toUnit X ≫ torusPoint t)).left

omit [Module.Free ℤ M] [Module.Finite ℤ M] [ModObj (splitTorus k M) X]
  [LocallyOfFiniteType X.hom] [IsIntegral X.left] [IsNormal X.left]
  [IsLocallyNoetherian X.left] in
private theorem torusPointSection_fst (t : Multiplicative M →* k) :
    torusPointSection (X := X) t ≫ pullback.fst X.hom (torusMap k M) = 𝟙 X.left :=
  congrArg (fun f : X ⟶ X ↦ f.left) (lift_fst (𝟙 X) (toUnit X ≫ torusPoint t))

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] in
private theorem torusPointSection_actionMap (t : Multiplicative M →* k) :
    torusPointSection (X := X) t ≫ actionMap (M := M) (X := X) =
      (translation (X := X) t).hom := by
  have h : lift (𝟙 X) (toUnit X ≫ torusPoint t) ≫ (shear (splitTorus k M) X).hom ≫
      fst X (splitTorus k M) = ModObj.translate X (torusPoint t) := by
    rw [shear_hom_fst, ModObj.comp_smul, lift_snd, lift_fst, ← ModObj.comp_translate,
      Category.id_comp]
  exact congrArg (fun f : X ⟶ X ↦ f.left) h

omit [Module.Free ℤ M] [Module.Finite ℤ M] [ModObj (splitTorus k M) X]
  [LocallyOfFiniteType X.hom] [IsIntegral X.left] [IsNormal X.left]
  [IsLocallyNoetherian X.left] in
private theorem torusPointSection_snd (t : Multiplicative M →* k) :
    torusPointSection (X := X) t ≫ pullback.snd X.hom (torusMap k M) =
      X.hom ≫ (torusPoint t).left :=
  congrArg (fun f : X ⟶ splitTorus k M ↦ f.left) (lift_snd (𝟙 X) (toUnit X ≫ torusPoint t))

omit [Module.Free ℤ M] [Module.Finite ℤ M] [ModObj (splitTorus k M) X]
  [LocallyOfFiniteType X.hom] [IsNormal X.left] [IsLocallyNoetherian X.left] in
private theorem fst_torusPointSection_genericPoint (t : Multiplicative M →* k) :
    (pullback.fst X.hom (torusMap k M))
      (torusPointSection (X := X) t (genericPoint X.left)) = genericPoint X.left := by
  exact congrArg (fun g : X.left ⟶ X.left ↦ g (genericPoint X.left)) (torusPointSection_fst t)

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsNormal X.left]
  [IsLocallyNoetherian X.left] in
private theorem actionMap_torusPointSection_genericPoint (t : Multiplicative M →* k) :
    (actionMap (M := M) (X := X))
      (torusPointSection (X := X) t (genericPoint X.left)) = genericPoint X.left := by
  rw [← Scheme.Hom.comp_apply, torusPointSection_actionMap]
  exact translation_genericPoint (X := X) t

omit [IsNormal X.left] in
/-- The factor of the linearization is a unit at the generic point of `X × {t}`. -/
private theorem exists_isUnit_stalk_torusPointSection
    [IsIntegral (pullback X.hom (torusMap k M))] [IsNormal (pullback X.hom (torusMap k M))]
    [IsLocallyNoetherian (pullback X.hom (torusMap k M))] (B : X.left.Opens) [Nonempty B]
    (φ : (pullback X.hom (torusMap k M)).GenericFunctionsˣ)
    (h1 : ∀ y, ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom))
          ((shear (splitTorus k M) X).hom.left y) =
        ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom)) y +
          (pullback X.hom (torusMap k M)).orderAt
            (φ : (pullback X.hom (torusMap k M)).GenericFunctions) y)
    (t : Multiplicative M →* k) (ξ : genericPoints ↥(pullback X.hom (torusMap k M)))
    (hξ : (ξ : ↥(pullback X.hom (torusMap k M))) ⤳
      torusPointSection (X := X) t (genericPoint X.left)) :
    ∃ a : (pullback X.hom (torusMap k M)).presheaf.stalk
        (torusPointSection (X := X) t (genericPoint X.left)),
      IsUnit a ∧ (pullback X.hom (torusMap k M)).presheaf.stalkSpecializes hξ a =
        (φ : (pullback X.hom (torusMap k M)).GenericFunctions) ξ := by
  have hηB : genericPoint X.left ∈ B := by
    obtain ⟨⟨y, hy⟩⟩ := ‹Nonempty B›
    exact (genericPoint_specializes y).mem_open B.isOpen hy
  refine exists_isUnit_stalk_of_forall_orderAt_eq_zero φ
    ((pullback.fst X.hom (torusMap k M)) ⁻¹ᵁ B ⊓ (actionMap (M := M) (X := X)) ⁻¹ᵁ B)
    ⟨show _ ∈ B from (fst_torusPointSection_genericPoint (X := X) t).symm ▸ hηB,
      show _ ∈ B from (actionMap_torusPointSection_genericPoint (X := X) t).symm ▸ hηB⟩
    (fun y hy _ ↦ ?_) ξ hξ
  have h2 := h1 y
  have h3 (z : ↥(pullback X.hom (torusMap k M)))
      (hz : (pullback.fst X.hom (torusMap k M)) z ∈ B) :
      ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom)) z = 0 := by
    rw [AlgebraicCycle.regularPullback_apply]
    split_ifs
    · exact complementCycle_apply_of_mem hz
    · rfl
  rw [h3 y hy.1, zero_add] at h2
  exact h2.symm.trans (h3 _ hy.2)

/-- A relation `F ^ n · σ^* c = p^* c · χ` of rational functions, read in a local ring. -/
private theorem pow_mul_germ_app_eq {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z]
    (σ p : Y ⟶ Z) (hσ : IsMaximallyDominating σ) (hp : IsMaximallyDominating p)
    (F χr : Y.GenericFunctions) (χ : Γ(Y, ⊤)) (n : ℕ) (c : Z.GenericFunctions)
    (hχ : ∀ ξ : genericPoints Y, Y.presheaf.germ ⊤ ξ.1 trivial χ = χr ξ)
    (hrel : F ^ n * σ.genericPullback hσ c = p.genericPullback hp c * χr)
    (W : Z.Opens) (s : Γ(Z, W)) (ζ : genericPoints Z) (hW : ζ.1 ∈ W)
    (hs : Z.presheaf.germ W ζ.1 hW s = c ζ) (y : Y) (ξ : genericPoints Y)
    (hξ : (ξ : Y) ⤳ y) (a : Y.presheaf.stalk y) (haF : Y.presheaf.stalkSpecializes hξ a = F ξ)
    (hσW : σ y ∈ W) (hpW : p y ∈ W) :
    a ^ n * Y.presheaf.germ (σ ⁻¹ᵁ W) y hσW (σ.app W s) =
      Y.presheaf.germ (p ⁻¹ᵁ W) y hpW (p.app W s) * Y.presheaf.germ ⊤ y trivial χ := by
  have hinj : Function.Injective (Y.presheaf.stalkSpecializes hξ).hom := by
    obtain rfl : ξ = ⟨genericPoint Y, Scheme.genericPoint_mem_genericPoints _⟩ :=
      Subtype.ext (val_genericPoints_eq ξ)
    exact IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  refine hinj ?_
  change Y.presheaf.stalkSpecializes hξ (_ * _) = Y.presheaf.stalkSpecializes hξ (_ * _)
  rw [map_mul, map_mul, map_pow, haF, germ_app_eq_genericPullback σ hσ c W s ζ hW hs ξ y hσW hξ,
    germ_app_eq_genericPullback p hp c W s ζ hW hs ξ y hpW hξ]
  exact (congrFun hrel ξ).trans (congrArg ((p.genericPullback hp) c ξ * ·)
    ((TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _).trans (hχ ξ)).symm)

/-- The germ of `q^* g` restricted along `i`, with `i ≫ q = r`, is `r^*` of the germ of `g`. -/
private theorem stalkMap_germ_app_eq_genericPullback {A Y Z : Scheme.{u}}
    [IsIntegral Z] (i : A ⟶ Y) (q : Y ⟶ Z) (r : A ⟶ Z) (e : i ≫ q = r)
    (hr : IsMaximallyDominating r) (c : Z.GenericFunctions) (W : Z.Opens) (g : Γ(Z, W))
    (z : genericPoints Z) (hz : z.1 ∈ W) (hg : Z.presheaf.germ W z.1 hz g = c z)
    (ζ : genericPoints A) (hW : q (i ζ.1) ∈ W) :
    i.stalkMap ζ.1 (Y.presheaf.germ (q ⁻¹ᵁ W) (i ζ.1) hW (q.app W g)) =
      r.genericPullback hr c ζ := by
  subst e
  refine (Scheme.Hom.germ_stalkMap_apply i _ ζ.1 hW _).trans ?_
  rw [← germ_app_eq_genericPullback (i ≫ q) hr c W g z hz hg ζ ζ.1 hW specializes_rfl,
    TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- The pullback of rational functions along the identity is the identity. -/
private theorem genericPullback_id {A : Scheme.{u}} [IsIntegral A]
    (h : IsMaximallyDominating (𝟙 A)) (c : A.GenericFunctions) :
    (𝟙 A : A ⟶ A).genericPullback h c = c := by
  funext ζ
  obtain ⟨W, hW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq A.presheaf (c ζ)
  rw [← germ_app_eq_genericPullback (𝟙 A) h c W s ζ hW hs ζ ζ.1 hW specializes_rfl,
    TopCat.Presheaf.stalkSpecializes_refl, ← hs]
  rfl

omit [Module.Free ℤ M] [Module.Finite ℤ M] [ModObj (splitTorus k M) X]
  [LocallyOfFiniteType X.hom] [IsNormal X.left] [IsLocallyNoetherian X.left] in
/-- On `X × {t}` the character `m` is the constant `t(m)`. -/
private theorem stalkMap_torusPointSection_character (t : Multiplicative M →* k) (m : M) :
    (torusPointSection (X := X) t).stalkMap (genericPoint X.left)
        ((pullback X.hom (torusMap k M)).presheaf.germ ⊤ _ trivial
          ((pullback.snd X.hom (torusMap k M)).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
              (AddMonoidAlgebra.single m 1)))) =
      ratOfBase X.hom (t (.ofAdd m))
        ⟨genericPoint X.left, Scheme.genericPoint_mem_genericPoints _⟩ := by
  set χ := (pullback.snd X.hom (torusMap k M)).appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1)) with hχ
  set sec := torusPointSection (X := X) t with hsec
  set gp := genericPoint X.left
  refine (Scheme.Hom.germ_stalkMap_apply sec ⊤ gp (show sec gp ∈
    (⊤ : (pullback X.hom (torusMap k M)).Opens) from trivial) _).trans ?_
  rw [← ratOfSection_appTop X.hom ⊤ trivial]
  refine Eq.trans ?_ (ratOfSection_apply ⊤ trivial _ ⟨gp, _⟩
    (show gp ∈ (⊤ : X.left.Opens) from trivial)).symm
  have h2 : sec.appTop χ = X.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv (t (.ofAdd m))) := by
    rw [← torusPoint_appTop_character, hχ, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      hsec, torusPointSection_snd]
    rfl
  refine congrArg (X.left.presheaf.germ ⊤ gp trivial) (h2.trans ?_)
  have h5 : X.left.presheaf.map (homOfLE (le_top : (⊤ : X.left.Opens) ≤ ⊤)).op = 𝟙 _ :=
    X.left.presheaf.map_id _
  exact (ConcreteCategory.congr_hom h5 _).symm

/-- A unit of the local ring at the generic point is a unit rational function. -/
private theorem exists_unit_genericFunctions_apply {A : Scheme.{u}} [IsIntegral A]
    (v : A.presheaf.stalk (genericPoint A)) (hv : IsUnit v) :
    ∃ g : A.GenericFunctionsˣ, (g : A.GenericFunctions)
      ⟨genericPoint A, Scheme.genericPoint_mem_genericPoints _⟩ = v := by
  let g : A.GenericFunctions := fun ζ ↦
    A.presheaf.stalkSpecializes (specializes_of_eq (val_genericPoints_eq ζ)) v
  have hg : IsUnit g := Pi.isUnit_iff.2 fun ζ ↦
    hv.map (A.presheaf.stalkSpecializes (specializes_of_eq (val_genericPoints_eq ζ))).hom
  refine ⟨hg.unit, ?_⟩
  change A.presheaf.stalkSpecializes _ v = v
  exact ConcreteCategory.congr_hom (TopCat.Presheaf.stalkSpecializes_refl _ _) v

omit [IsNormal X.left] in
/-- **The linearization at a point of the torus**: restricted to `X × {t}`, the factor of the
linearization gives a rational function `g` with `g · t^* c = t(m) · c` for every semi-invariant
rational function `c` of weight `m`. -/
theorem exists_unit_forall_translate_eq [IsIntegral (pullback X.hom (torusMap k M))]
    [IsNormal (pullback X.hom (torusMap k M))]
    [IsLocallyNoetherian (pullback X.hom (torusMap k M))] (B : X.left.Opens) [Nonempty B]
    (φ : (pullback X.hom (torusMap k M)).GenericFunctionsˣ)
    (h1 : ∀ y, ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom))
          ((shear (splitTorus k M) X).hom.left y) =
        ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom)) y +
          (pullback X.hom (torusMap k M)).orderAt
            (φ : (pullback X.hom (torusMap k M)).GenericFunctions) y)
    (hpmax : IsMaximallyDominating (pullback.fst X.hom (torusMap k M)))
    (hσmax : IsMaximallyDominating (actionMap (M := M) (X := X)))
    (n : ℕ) (t : Multiplicative M →* k)
    (hτ : IsMaximallyDominating (translation (X := X) t).hom) :
    ∃ g : X.left.GenericFunctionsˣ, ∀ (c : X.left.GenericFunctions) (m : M),
      (φ : (pullback X.hom (torusMap k M)).GenericFunctions) ^ n *
          (actionMap (M := M) (X := X)).genericPullback hσmax c =
        (pullback.fst X.hom (torusMap k M)).genericPullback hpmax c * torusCharacter X.hom m →
      (g : X.left.GenericFunctions) * (translation t).hom.genericPullback hτ c =
        ratOfBase X.hom (t (.ofAdd m)) * c := by
  set sec := torusPointSection (X := X) t with hsec
  set gp := genericPoint X.left with hgp
  set ζ₀ : genericPoints X.left := ⟨gp, Scheme.genericPoint_mem_genericPoints _⟩
  set ξ : genericPoints ↥(pullback X.hom (torusMap k M)) :=
    ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  have hξ : (ξ : ↥(pullback X.hom (torusMap k M))) ⤳ sec gp := genericPoint_specializes _
  obtain ⟨a, ha, haφ⟩ := exists_isUnit_stalk_torusPointSection B φ h1 t ξ hξ
  obtain ⟨g, hg⟩ := exists_unit_genericFunctions_apply (sec.stalkMap gp a)
    (ha.map (sec.stalkMap gp).hom)
  refine ⟨g ^ n, fun c m hrel ↦ funext fun ζ ↦ ?_⟩
  obtain rfl : ζ = ζ₀ := Subtype.ext (val_genericPoints_eq ζ)
  obtain ⟨W, hW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf (c ζ₀)
  set σ := actionMap (M := M) (X := X) with hσ
  set p := pullback.fst X.hom (torusMap k M) with hp
  have hσW : σ (sec gp) ∈ W := (actionMap_torusPointSection_genericPoint (X := X) t).symm ▸ hW
  have hpW : p (sec gp) ∈ W := (fst_torusPointSection_genericPoint (X := X) t).symm ▸ hW
  have key := pow_mul_germ_app_eq σ p hσmax hpmax _ (torusCharacter X.hom m)
    ((pullback.snd X.hom (torusMap k M)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1)))
    n c (fun _ ↦ rfl) hrel W s ζ₀ hW hs (sec gp) ξ hξ a haφ hσW hpW
  have e1 := stalkMap_germ_app_eq_genericPullback sec σ _ (torusPointSection_actionMap t) hτ
    c W s ζ₀ hW hs ζ₀ hσW
  have e2 := stalkMap_germ_app_eq_genericPullback sec p _ (torusPointSection_fst t)
    (isMaximallyDominating_of_flat _) c W s ζ₀ hW hs ζ₀ hpW
  have h4 := congrArg (sec.stalkMap gp).hom key
  rw [map_mul, map_mul, map_pow] at h4
  change sec.stalkMap gp a ^ n * sec.stalkMap gp _ =
    sec.stalkMap gp _ * sec.stalkMap gp _ at h4
  rw [e1, e2, genericPullback_id, stalkMap_torusPointSection_character] at h4
  exact (congrArg (· ^ n * _) hg).trans (h4.trans (mul_comm _ _))

/-- **The linearization**: a function `φ` linearizing the divisor on the complement of `B`, for
which every section of `n D` is a sum of semi-invariant sections of `n D`. -/
private theorem exists_linearization_semiInvariant [IsAlgClosed k] [IsSeparated X.hom]
    (B : X.left.Opens) [Nonempty B]
    (hB : ∀ x : X.left, ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate X t).left x ∈ B) (n : ℕ) :
    ∃ φ : (pullback X.hom (torusMap k M)).GenericFunctionsˣ,
      (∀ y, ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom))
            ((shear (splitTorus k M) X).hom.left y) =
          ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom)) y +
            (pullback X.hom (torusMap k M)).orderAt
              (φ : (pullback X.hom (torusMap k M)).GenericFunctions) y) ∧
      ∀ (hσ : IsMaximallyDominating (actionMap (M := M) (X := X)))
        (hp : IsMaximallyDominating (pullback.fst X.hom (torusMap k M)))
        (a : X.left.GenericFunctions), IsDivisorSection (n • complementCycle B) ⊤ a →
        ∃ c : M →₀ X.left.GenericFunctions, (c.sum fun _ b ↦ b) = a ∧
          (∀ m, IsDivisorSection (n • complementCycle B) ⊤ (c m)) ∧
          ∀ m, (φ : (pullback X.hom (torusMap k M)).GenericFunctions) ^ n *
              (actionMap (M := M) (X := X)).genericPullback hσ (c m) =
            (pullback.fst X.hom (torusMap k M)).genericPullback hp (c m) *
              torusCharacter X.hom m := by
  have h : (shear (splitTorus k M) X).hom.left ≫ pullback.fst X.hom (torusMap k M) ≫ X.hom =
      pullback.fst X.hom (torusMap k M) ≫ X.hom :=
    (Category.assoc _ _ _).symm.trans actionMap_comp_hom
  obtain ⟨φ, hφ1, -, hφ3⟩ := exists_linearization_of_forall_translate_mem (M := M) B hB h
  refine ⟨φ, hφ1, fun hσ hp a has ↦ ?_⟩
  by_cases h0 : a = 0
  · exact ⟨0, by rw [Finsupp.sum_zero_index, h0], fun m _ _ _ h1 ↦ absurd rfl h1,
      fun m ↦ by rw [Finsupp.zero_apply, map_zero, map_zero, mul_zero, zero_mul]⟩
  obtain ⟨a, rfl⟩ := isUnit_genericFunctions_of_ne_zero h0
  exact exists_sum_eq_of_linearization X.hom
    ((Over.forget _).mapIso (shear (splitTorus k M) X)) h torusUnitSection_comp_action
    (torusProductMap_diag_comp_actionMap h) (exists_complementCycle_eq_orderAt B hB)
    (isRegular_fst_torusMap X.hom) φ hφ1 hφ3 hp hσ n a has

omit [LocallyOfFiniteType X.hom] in
/-- A section of `n D`, divided by a section `G` of `n D` whose non-vanishing locus is `V`, is
regular on `V`. -/
private theorem exists_ratOfSection_mul_eq {n : ℕ} {D : AlgebraicCycle X.left ℤ}
    (V : X.left.Opens) (hV : genericPoint X.left ∈ V) (G : X.left.GenericFunctionsˣ)
    (hord : ∀ z, X.left.orderAt (G : X.left.GenericFunctions) z + n * D z =
      n * Set.indicator {w | coheight w = 1 ∧ w ∉ V} 1 z)
    (b : X.left.GenericFunctions) (hb : IsDivisorSection (n • D) ⊤ b) :
    ∃ a : Γ(X.left, V), ratOfSection V hV a * G = b := by
  by_cases h0 : b = 0
  · exact ⟨0, by rw [map_zero, zero_mul, h0]⟩
  obtain ⟨u, rfl⟩ := isUnit_genericFunctions_of_ne_zero h0
  have hv : ∀ z ∈ V, coheight z = 1 →
      0 ≤ X.left.orderAt ((u * G⁻¹ : X.left.GenericFunctionsˣ) : X.left.GenericFunctions) z := by
    intro z hz hz1
    have h1 := hb z trivial hz1
      (u.isUnit.map (Pi.evalRingHom _ (X.left.componentGenericPoint z))).ne_zero
    have h2 := hord z
    rw [Set.indicator_of_notMem (show z ∉ {w | coheight w = 1 ∧ w ∉ V} from fun h ↦ h.2 hz),
      mul_zero] at h2
    have h3 := Scheme.orderAt_units_mul u G⁻¹ z
    have h4 := Scheme.orderAt_units_zpow G (-1) z
    rw [zpow_neg_one] at h4
    have h5 : (n • D) z = n * D z := by simp
    rw [Units.val_mul] at h3
    rw [Units.val_mul, h3, h4]
    lia
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  obtain ⟨a, ha⟩ := (Scheme.exists_section_iff_forall_orderAt_nonneg V _).2 hv
  refine ⟨a, ?_⟩
  have h1 : ratOfSection V hV a =
      ((u * G⁻¹ : X.left.GenericFunctionsˣ) : X.left.GenericFunctions) :=
    funext fun ζ ↦ by
      have hζ : ζ.1 ∈ V := Eq.mpr (congrArg (· ∈ V) (val_genericPoints_eq ζ)) hV
      rw [ratOfSection_apply _ _ _ ζ hζ]
      exact ha ζ hζ
  rw [h1, ← Units.val_mul, inv_mul_cancel_right]

omit [LocallyOfFiniteType X.hom] in
/-- A regular function that is a unit rational function has order zero where it does not
vanish. -/
private theorem orderAt_eq_zero_of_mem_basicOpen (V : X.left.Opens)
    (hV : genericPoint X.left ∈ V) (a : Γ(X.left, V)) (u : X.left.GenericFunctionsˣ)
    (hu : (u : X.left.GenericFunctions) = ratOfSection V hV a) (z : X.left)
    (hz : z ∈ X.left.basicOpen a) (hz1 : coheight z = 1) :
    X.left.orderAt (u : X.left.GenericFunctions) z = 0 := by
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  have hle : X.left.basicOpen a ≤ V := X.left.basicOpen_le a
  have h1 : 0 ≤ X.left.orderAt (u : X.left.GenericFunctions) z := by
    rw [hu]
    exact (Scheme.exists_section_iff_forall_orderAt_nonneg V _).1
      ⟨a, fun ζ h ↦ (ratOfSection_apply _ _ a ζ h).symm⟩ z (hle hz) hz1
  have h2 : 0 ≤ X.left.orderAt ((u⁻¹ : X.left.GenericFunctionsˣ) : X.left.GenericFunctions)
      z := by
    have hmem : genericPoint X.left ∈ X.left.basicOpen a :=
      (genericPoint_specializes _).mem_open (X.left.basicOpen a).isOpen hz
    have : Nonempty (X.left.basicOpen a) := ⟨⟨_, hmem⟩⟩
    obtain ⟨v, hv⟩ : IsUnit ((X.left.presheaf.map (homOfLE hle).op) a) :=
      X.left.toRingedSpace.isUnit_res_basicOpen a
    refine (Scheme.exists_section_iff_forall_orderAt_nonneg (X.left.basicOpen a) _).1
      ⟨(↑v⁻¹ : Γ(X.left, X.left.basicOpen a)), fun ζ h ↦ ?_⟩ z hz hz1
    have h3 : ratOfSection _ hmem (↑v⁻¹ : Γ(X.left, X.left.basicOpen a)) *
        (u : X.left.GenericFunctions) = 1 := by
      rw [hu, ← ratOfSection_res hV hmem hle a, ← hv, ← map_mul, v.inv_mul, map_one]
    have h4 : ratOfSection _ hmem (↑v⁻¹ : Γ(X.left, X.left.basicOpen a)) =
        ((u⁻¹ : X.left.GenericFunctionsˣ) : X.left.GenericFunctions) := by
      rw [← _root_.mul_one (ratOfSection _ hmem _), ← u.mul_inv, ← _root_.mul_assoc, h3,
        _root_.one_mul]
    rw [← ratOfSection_apply _ hmem _ ζ h]
    exact congrFun h4 ζ
  have h3 := Scheme.orderAt_units_zpow u (-1) z
  rw [zpow_neg_one] at h3
  lia

omit [LocallyOfFiniteType X.hom] in
/-- If `G j` divides `G i` with a quotient `a` regular on `V j`, then `a` is invertible only on
`V i`, for sections with non-vanishing loci `V i` and `V j`. -/
private theorem basicOpen_le_of_ratOfSection_mul_eq [X.left.IsSeparated] {n : ℕ} (hn : 0 < n)
    {D : AlgebraicCycle X.left ℤ} (V W : X.left.Opens) (hVaff : IsAffineOpen V)
    (hV : genericPoint X.left ∈ V) (hW : genericPoint X.left ∈ W)
    (G H : X.left.GenericFunctionsˣ)
    (hG : ∀ z, X.left.orderAt (G : X.left.GenericFunctions) z + n * D z =
      n * Set.indicator {w | coheight w = 1 ∧ w ∉ V} 1 z)
    (hH : ∀ z, X.left.orderAt (H : X.left.GenericFunctions) z + n * D z =
      n * Set.indicator {w | coheight w = 1 ∧ w ∉ W} 1 z)
    (a : Γ(X.left, W)) (ha : ratOfSection W hW a * H = G) : X.left.basicOpen a ≤ V := by
  intro y hy
  by_contra hyi
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  obtain ⟨z, hzy, hz1, hzi⟩ := hVaff.exists_coheight_eq_one_specializes hyi
  have hz : z ∈ X.left.basicOpen a := hzy.mem_open (X.left.basicOpen a).isOpen hy
  have hzj : z ∈ W := X.left.basicOpen_le a hz
  have : Nontrivial X.left.GenericFunctions := Pi.nontrivial_at
    (⟨genericPoint X.left, Scheme.genericPoint_mem_genericPoints _⟩ : genericPoints X.left)
  have ha0 : ratOfSection W hW a ≠ 0 := fun h0 ↦ G.ne_zero (by rw [← ha, h0, zero_mul])
  obtain ⟨u, hu⟩ := isUnit_genericFunctions_of_ne_zero ha0
  have h0 := orderAt_eq_zero_of_mem_basicOpen W hW a u hu z hz hz1
  have h1 := hG z
  have h2 := hH z
  rw [Set.indicator_of_mem (show z ∈ {w | coheight w = 1 ∧ w ∉ V} from ⟨hz1, hzi⟩),
    Pi.one_apply, _root_.mul_one] at h1
  rw [Set.indicator_of_notMem (show z ∉ {w | coheight w = 1 ∧ w ∉ W} from fun h ↦ h.2 hzj),
    mul_zero] at h2
  have h3 := Scheme.orderAt_units_mul u H z
  have h4 : ((u * H : X.left.GenericFunctionsˣ) : X.left.GenericFunctions) = G := by
    rw [Units.val_mul, hu, ha]
  rw [h4, h0] at h3
  lia

omit [LocallyOfFiniteType X.hom] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [ModObj (splitTorus k M) X] in
/-- Charts whose coordinates are the components `c m` of the products `b * G i`, for `b` in a set
of generators of `Γ(V i)` containing `1`. The property `Q` of the components is carried along. -/
private theorem exists_charts_of_decomposition [X.left.IsSeparated] {n r : ℕ} (hn : 0 < n)
    {D : AlgebraicCycle X.left ℤ} (V : Fin r → X.left.Opens)
    (haff : ∀ i, IsAffineOpen (V i)) (hgp : ∀ i, genericPoint X.left ∈ V i)
    (G : Fin r → X.left.GenericFunctionsˣ)
    (hord : ∀ i z, X.left.orderAt (G i : X.left.GenericFunctions) z + n * D z =
      n * Set.indicator {w | coheight w = 1 ∧ w ∉ V i} 1 z)
    (s : (i : Fin r) → Finset Γ(X.left, V i)) (hone : ∀ i, 1 ∈ s i)
    (hgen : ∀ i, Subring.closure (Set.range (fun c ↦
      X.hom.appLE ⊤ (V i) le_top ((Scheme.ΓSpecIso (.of k)).inv c)) ∪ s i) = ⊤)
    (Q : X.left.GenericFunctions → M → Prop)
    (hdec : ∀ i, ∀ b ∈ s i, ∃ c : M →₀ X.left.GenericFunctions,
      (c.sum fun _ x ↦ x) = ratOfSection (V i) (hgp i) b * G i ∧
        (∀ m, IsDivisorSection (n • D) ⊤ (c m)) ∧ ∀ m, Q (c m) m) :
    ∃ (N : Type u) (hN : N → X.left.GenericFunctions) (w : N → M) (S : Fin r → Finset N)
      (hchart : ∀ i, IsChartForm X.hom hN (V i) (∑ l ∈ S i, MvPolynomial.X l)),
      (∀ i, Function.Surjective (hchart i).chartHom) ∧
      (∀ i j (a : Γ(X.left, V j)), ratOfSection (V j) (hchart j).genericPoint_mem a *
        evalRat X.hom hN (∑ l ∈ S j, MvPolynomial.X l) =
          evalRat X.hom hN (∑ l ∈ S i, MvPolynomial.X l) → X.left.basicOpen a ≤ V i) ∧
      ∀ l : N, Q (hN l) (w l) := by
  classical
  choose c hcsum hcsec hcQ using fun q : Σ i : Fin r, s i ↦ hdec q.1 q.2.1 q.2.2
  let N := Σ q : Σ i : Fin r, s i, (c q).support
  let hN : N → X.left.GenericFunctions := fun l ↦ c l.1 l.2.1
  let S (q : Σ i : Fin r, s i) : Finset N :=
    (c q).support.attach.map ⟨fun m ↦ ⟨q, m⟩, fun a b hab ↦ by injection hab⟩
  let F (q : Σ i : Fin r, s i) : MvPolynomial N k := ∑ l ∈ S q, MvPolynomial.X l
  have hF (q) : evalRat X.hom hN (F q) =
      ratOfSection (V q.1) (hgp q.1) q.2.1 * (G q.1 : X.left.GenericFunctions) := by
    rw [← hcsum q, map_sum, Finset.sum_map]
    simp only [evalRat, MvPolynomial.eval₂Hom_X', hN]
    exact Finset.sum_attach (c q).support fun m ↦ c q m
  have hFmem (q) : F q ∈ MvPolynomial.homogeneousSubmodule N k 1 :=
    sum_mem fun _ _ ↦ MvPolynomial.isHomogeneous_X _ _
  let one (i : Fin r) : Σ i : Fin r, s i := ⟨i, 1, hone i⟩
  have hFG (i) : evalRat X.hom hN (F (one i)) = G i := by
    exact (hF _).trans ((congrArg (· * _) (map_one _)).trans (_root_.one_mul _))
  have hchart (i : Fin r) : IsChartForm X.hom hN (V i) (F (one i)) := by
    have : Nontrivial X.left.GenericFunctions := Pi.nontrivial_at
      (⟨genericPoint X.left, Scheme.genericPoint_mem_genericPoints _⟩ : genericPoints X.left)
    refine ⟨hgp i, hFmem _, by rw [hFG]; exact (G i).ne_zero, fun l ↦ ?_⟩
    rw [hFG]
    exact exists_ratOfSection_mul_eq (V i) (hgp i) (G i) (hord i) _ (hcsec l.1 l.2.1)
  have hsurj (i : Fin r) : Function.Surjective (hchart i).chartHom := by
    refine (hchart i).surjective_chartHom (s i : Set Γ(X.left, V i)) (hgen i) fun b hb ↦
      ⟨1, F ⟨i, b, hb⟩, by rw [one_smul]; exact hFmem _, by rw [pow_one, hFG, hF]⟩
  exact ⟨N, hN, fun l ↦ l.2.1, fun i ↦ S (one i), hchart, hsurj, fun i j a ha ↦
    basicOpen_le_of_ratOfSection_mul_eq hn (V i) (V j) (haff i) (hgp i) (hgp j) (G i) (G j)
      (hord i) (hord j) a ((congrArg _ (hFG j).symm).trans (ha.trans (hFG i))),
    fun l ↦ hcQ l.1 l.2.1⟩

/-- **The coordinates**: finitely many charts of `X` in semi-invariant coordinates. -/
theorem exists_semiInvariant_charts [IsAlgClosed k]
    [IsSeparated X.hom] [CompactSpace X.left] (B : X.left.Opens) [Nonempty B]
    (hBaff : IsAffineOpen B)
    (hB : ∀ x : X.left, ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate X t).left x ∈ B) :
    ∃ (φ : (pullback X.hom (torusMap k M)).GenericFunctionsˣ) (n r : ℕ)
      (V : Fin r → X.left.Opens) (N : Type u) (hN : N → X.left.GenericFunctions) (w : N → M)
      (S : Fin r → Finset N)
      (hchart : ∀ i, IsChartForm X.hom hN (V i) (∑ l ∈ S i, MvPolynomial.X l)),
      (∀ y, ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom))
            ((shear (splitTorus k M) X).hom.left y) =
          ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom)) y +
            (pullback X.hom (torusMap k M)).orderAt
              (φ : (pullback X.hom (torusMap k M)).GenericFunctions) y) ∧
      (⨆ i, V i = ⊤) ∧ (∀ i, IsAffineOpen (V i)) ∧
      (∀ i, Function.Surjective (hchart i).chartHom) ∧
      (∀ i j (a : Γ(X.left, V j)), ratOfSection (V j) (hchart j).genericPoint_mem a *
        evalRat X.hom hN (∑ l ∈ S j, MvPolynomial.X l) =
          evalRat X.hom hN (∑ l ∈ S i, MvPolynomial.X l) → X.left.basicOpen a ≤ V i) ∧
      ∀ (hσ : IsMaximallyDominating (actionMap (M := M) (X := X)))
        (hp : IsMaximallyDominating (pullback.fst X.hom (torusMap k M))) (l : N),
        (φ : (pullback X.hom (torusMap k M)).GenericFunctions) ^ n *
            (actionMap (M := M) (X := X)).genericPullback hσ (hN l) =
          (pullback.fst X.hom (torusMap k M)).genericPullback hp (hN l) *
            torusCharacter X.hom (w l) := by
  classical
  have : X.left.IsSeparated := by
    have h1 : IsSeparated (X.hom ≫ terminal.from _) := inferInstance
    exact ⟨by rwa [terminal.comp_from] at h1⟩
  obtain ⟨n, r, V, G, s, hn, hV, haff, hgp, hord, hsec, hgen, hbsec⟩ :=
    exists_sections_of_forall_translate_mem (M := M) B hBaff hB
  obtain ⟨φ, hφ1, hdec⟩ := exists_linearization_semiInvariant (M := M) B hB n
  have hpmax : IsMaximallyDominating (pullback.fst X.hom (torusMap k M)) :=
    isMaximallyDominating_of_comp_eq_id (torusUnitSection X.hom) _ (torusUnitSection_fst X.hom)
  have hσmax : IsMaximallyDominating (actionMap (M := M) (X := X)) :=
    isMaximallyDominating_of_comp_eq_id (torusUnitSection X.hom) _ torusUnitSection_comp_action
  obtain ⟨N, hN, w, S, hchart, hsurj, hloc, hrel⟩ := exists_charts_of_decomposition hn V haff
    hgp G hord (fun i ↦ insert 1 (s i)) (fun i ↦ Finset.mem_insert_self _ _)
    (fun i ↦ eq_top_iff.2 ((hgen i).ge.trans (Subring.closure_mono
      (Set.union_subset_union_right _ (Finset.coe_subset.2 (Finset.subset_insert _ _))))))
    (fun x m ↦ (φ : (pullback X.hom (torusMap k M)).GenericFunctions) ^ n *
        (actionMap (M := M) (X := X)).genericPullback hσmax x =
      (pullback.fst X.hom (torusMap k M)).genericPullback hpmax x * torusCharacter X.hom m)
    fun i b hb ↦ hdec hσmax hpmax _ <| by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [map_one, _root_.one_mul]
        exact hsec i
      · exact hbsec i b hb _ fun ζ hζ ↦ (ratOfSection_apply _ _ b ζ hζ).symm
  exact ⟨φ, n, r, V, N, hN, w, S, hchart, hφ1, hV, haff, hsurj, hloc, fun _ _ l ↦ hrel l⟩

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsNormal X.left]
  [IsLocallyNoetherian X.left] in
/-- Translating a regular function and then taking the rational function is the same as pulling
back its rational function. -/
private theorem ratOfSection_translation_app (t : Multiplicative M →* k)
    (hτ : IsMaximallyDominating (translation (X := X) t).hom) (W : X.left.Opens)
    (hW : genericPoint X.left ∈ W)
    (hW' : genericPoint X.left ∈ (translation (X := X) t).hom ⁻¹ᵁ W) (a : Γ(X.left, W)) :
    ratOfSection ((translation (X := X) t).hom ⁻¹ᵁ W) hW' ((translation t).hom.app W a) =
      (translation t).hom.genericPullback hτ (ratOfSection W hW a) := by
  funext ζ
  have hζ : ζ.1 ∈ (translation (X := X) t).hom ⁻¹ᵁ W :=
    Eq.mpr (congrArg (· ∈ (translation (X := X) t).hom ⁻¹ᵁ W) (val_genericPoints_eq ζ)) hW'
  rw [ratOfSection_apply _ _ _ ζ hζ,
    ← germ_app_eq_genericPullback (translation t).hom hτ (ratOfSection W hW a) W a
      ⟨genericPoint X.left, Scheme.genericPoint_mem_genericPoints _⟩ hW
      (ratOfSection_apply _ _ _ ⟨genericPoint X.left, _⟩ hW).symm ζ ζ.1 hζ specializes_rfl,
    TopCat.Presheaf.stalkSpecializes_refl]
  rfl

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsNormal X.left]
  [IsLocallyNoetherian X.left] in
/-- The translations fix the constants. -/
private theorem genericPullback_translation_ratOfBase (t : Multiplicative M →* k)
    (hτ : IsMaximallyDominating (translation (X := X) t).hom) (a : k) :
    (translation (X := X) t).hom.genericPullback hτ (ratOfBase X.hom a) = ratOfBase X.hom a := by
  have hW' : genericPoint X.left ∈ (translation (X := X) t).hom ⁻¹ᵁ ⊤ := trivial
  have hover : (translation (X := X) t).hom ≫ X.hom = X.hom :=
    Over.w (ModObj.translate X (torusPoint t))
  rw [← ratOfSection_appTop X.hom ⊤ trivial a,
    ← ratOfSection_translation_app t hτ ⊤ trivial hW']
  have h5 : X.left.presheaf.map (homOfLE (le_top : (⊤ : X.left.Opens) ≤ ⊤)).op = 𝟙 _ :=
    X.left.presheaf.map_id _
  have h2 : (translation (X := X) t).hom.appTop (X.hom.appTop
      ((Scheme.ΓSpecIso (.of k)).inv a)) = X.hom.appTop ((Scheme.ΓSpecIso (.of k)).inv a) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hover]
  rw [h5]
  exact congrArg (ratOfSection (X := X.left) ⊤ trivial) h2

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
  [IsNormal X.left] [IsLocallyNoetherian X.left] in
/-- The translation by the inverse point inverts the translation. -/
private theorem translate_torusPoint_comp_inv (t : Multiplicative M →* k) :
    ModObj.translate X (torusPoint t) ≫
      ModObj.translate X (torusPoint (t.comp (invMonoidHom (α := Multiplicative M)))) = 𝟙 X := by
  rw [← ModObj.translate_mul, ← torusPoint_mul]
  have h3 : t.comp (invMonoidHom (α := Multiplicative M)) * t = 1 := by
    refine MonoidHom.ext fun m ↦ ?_
    change t m⁻¹ * t m = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [h3, show torusPoint (k := k) (M := M) 1 = 1 from map_one torusPointHom,
    ModObj.translate_one]

/-- The action of the torus on `X` and on semi-invariant coordinates. -/
theorem exists_torusData (B : X.left.Opens) [Nonempty B]
    (φ : (pullback X.hom (torusMap k M)).GenericFunctionsˣ)
    (hφ1 : ∀ y, ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom))
          ((shear (splitTorus k M) X).hom.left y) =
        ((complementCycle B).regularPullback (isRegular_fst_torusMap X.hom)) y +
          (pullback X.hom (torusMap k M)).orderAt
            (φ : (pullback X.hom (torusMap k M)).GenericFunctions) y)
    (n : ℕ) {N : Type u} (hN : N → X.left.GenericFunctions) (w : N → M)
    (hcrel : ∀ (hσ : IsMaximallyDominating (actionMap (M := M) (X := X)))
      (hp : IsMaximallyDominating (pullback.fst X.hom (torusMap k M))) (l : N),
      (φ : (pullback X.hom (torusMap k M)).GenericFunctions) ^ n *
          (actionMap (M := M) (X := X)).genericPullback hσ (hN l) =
        (pullback.fst X.hom (torusMap k M)).genericPullback hp (hN l) *
          torusCharacter X.hom (w l)) :
    ∃ T : TorusData X.hom hN w, T.τ = translation (X := X) := by
  have hpmax : IsMaximallyDominating (pullback.fst X.hom (torusMap k M)) :=
    isMaximallyDominating_of_comp_eq_id (torusUnitSection X.hom) _ (torusUnitSection_fst X.hom)
  have hσmax : IsMaximallyDominating (actionMap (M := M) (X := X)) :=
    isMaximallyDominating_of_comp_eq_id (torusUnitSection X.hom) _ torusUnitSection_comp_action
  -- the torus on `X` and on the coordinates
  have hτmax (t : Multiplicative M →* k) : IsMaximallyDominating (translation (X := X) t).hom :=
    isMaximallyDominating_of_flat _
  choose g hg using fun t ↦ exists_unit_forall_translate_eq B φ hφ1 hpmax hσmax n t (hτmax t)
  exact ⟨{
      τ := translation
      act := fun t ↦ (translation t).hom.genericPullback (hτmax t)
      act_ratOfSection := fun t ↦ ratOfSection_translation_app t (hτmax t)
      genericPoint_mem := fun t W hW ↦ show (translation t).hom (genericPoint X.left) ∈ W from
        (translation_genericPoint (X := X) t).symm ▸ hW
      act_ratOfBase := fun t ↦ genericPullback_translation_ratOfBase t (hτmax t)
      τ_inv := fun t y ↦
        congr($(congrArg (fun f : X ⟶ X ↦ f.left) (translate_torusPoint_comp_inv (X := X) t)) y)
      g := g
      semi := fun t l ↦ hg t (hN l) (w l) (hcrel hσmax hpmax l) }, rfl⟩

omit [IsNormal X.left] [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsIntegral X.left]
  [IsLocallyNoetherian X.left] in
/-- If sections over an open subset add up to one, then every point of this subset is in the
nonvanishing locus of one of them. -/
private theorem exists_mem_basicOpen_of_sum_eq_one {N : Type*} {s : Finset N} {V : X.left.Opens}
    (a : N → Γ(X.left, V)) (h : ∑ m ∈ s, a m = 1) {x : X.left} (hx : x ∈ V) :
    ∃ m ∈ s, x ∈ X.left.basicOpen (a m) := by
  by_contra h0
  push Not at h0
  have h2 : X.left.presheaf.germ V x hx (∑ m ∈ s, a m) ∈
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) := by
    rw [map_sum]
    exact sum_mem fun m hm hu ↦ h0 m hm ((X.left.mem_basicOpen (a m) x hx).2 hu)
  rw [h, map_one] at h2
  exact h2 isUnit_one

omit [LocallyOfFiniteType X.hom] [IsNormal X.left] [IsLocallyNoetherian X.left]
  [ModObj (splitTorus k M) X] [Module.Free ℤ M] [Module.Finite ℤ M] [AddCommGroup M] in
/-- At each point of a chart, some weight component of the form of the chart does not vanish. -/
private theorem exists_mem_basicOpen_weightForm [DecidableEq M] {N : Type u}
    {hN : N → X.left.GenericFunctions}
    (w : N → M) (S : Finset N) (V : X.left.Opens)
    (hchart : IsChartForm X.hom hN V (∑ l ∈ S, MvPolynomial.X l)) (x : X.left) (hx : x ∈ V) :
    ∃ (m : M) (hmem : TorusData.weightForm (k := k) w S m ^ 1 ∈
        MvPolynomial.homogeneousSubmodule N k (1 • 1)),
      x ∈ X.left.basicOpen (hchart.chartHom (Away.mk _ hchart.mem 1
        (TorusData.weightForm w S m ^ 1) hmem)) := by
  classical
  have hFw : ∑ l ∈ S, MvPolynomial.X l =
      ∑ m ∈ S.image w, TorusData.weightForm (k := k) w S m :=
    (Finset.sum_fiberwise_of_maps_to (g := w) (t := S.image w)
      (fun l hl ↦ Finset.mem_image_of_mem w hl) _).symm
  have hmem (m : M) : TorusData.weightForm (k := k) w S m ^ 1 ∈
      MvPolynomial.homogeneousSubmodule N k (1 • 1) := by
    rw [pow_one, one_smul]
    exact TorusData.weightForm_mem _ _
  let a (m : M) := hchart.chartHom (Away.mk _ hchart.mem 1
    (TorusData.weightForm w S m ^ 1) (hmem m))
  have hasum : ∑ m ∈ S.image w, a m = 1 := by
    have : Nontrivial X.left.GenericFunctions := Pi.nontrivial_at
      (⟨genericPoint X.left, Scheme.genericPoint_mem_genericPoints _⟩ : genericPoints X.left)
    refine ratOfSection_injective _ hchart.genericPoint_mem (hchart.isUnit.mul_right_cancel ?_)
    rw [map_sum, map_one, _root_.one_mul, Finset.sum_mul]
    have h2 (m : M) : ratOfSection V hchart.genericPoint_mem (a m) *
        evalRat X.hom hN (∑ l ∈ S, MvPolynomial.X l) =
          evalRat X.hom hN (TorusData.weightForm w S m) := by
      have := hchart.ratOfSection_chartHom 1 _ (hmem m)
      rwa [pow_one (evalRat X.hom hN (∑ l ∈ S, MvPolynomial.X l)), map_pow,
        pow_one (evalRat X.hom hN (TorusData.weightForm w S m))] at this
    rw [Finset.sum_congr rfl fun m _ ↦ h2 m, ← map_sum, ← hFw]
  obtain ⟨m, -, hxm⟩ := exists_mem_basicOpen_of_sum_eq_one a hasum hx
  exact ⟨m, hmem m, hxm⟩

omit [LocallyOfFiniteType X.hom] [IsNormal X.left] [IsLocallyNoetherian X.left]
  [ModObj (splitTorus k M) X] [Module.Free ℤ M] [Module.Finite ℤ M] [AddCommGroup M] in
/-- A form whose quotient by the form of a chart does not vanish identically is nonzero on `X`. -/
private theorem evalRat_ne_zero_of_mem_basicOpen_chartHom {N : Type u}
    {hN : N → X.left.GenericFunctions} {V : X.left.Opens} {F G : MvPolynomial N k}
    (hchart : IsChartForm X.hom hN V F)
    (hmem : G ^ 1 ∈ MvPolynomial.homogeneousSubmodule N k (1 • 1)) (x : X.left)
    (hx : x ∈ X.left.basicOpen (hchart.chartHom (Away.mk _ hchart.mem 1 (G ^ 1) hmem))) :
    evalRat X.hom hN G ≠ 0 := by
  intro h0
  have h2 := hchart.ratOfSection_chartHom 1 _ hmem
  have h2' := h2.trans (show evalRat X.hom hN (G ^ 1) = 0 by
    rw [map_pow, h0, zero_pow one_ne_zero])
  have h3 : hchart.chartHom (Away.mk _ hchart.mem 1 (G ^ 1) hmem) = 0 := by
    refine ratOfSection_injective _ hchart.genericPoint_mem ?_
    rw [map_zero]
    exact (hchart.isUnit.pow 1).mul_left_eq_zero.1 h2'
  rw [h3, Scheme.basicOpen_zero] at hx
  exact hx

/-- **Theorem 5 of Sumihiro**: a normal variety with an action of a split torus, covered by the
translates of an affine open subscheme, is covered by affine open subschemes that are stable under
the translations. -/
theorem exists_isAffineOpen_isStable_of_forall_translate_mem [IsAlgClosed k]
    [IsSeparated X.hom] [CompactSpace X.left] (B : X.left.Opens) [Nonempty B]
    (hBaff : IsAffineOpen B)
    (hB : ∀ x : X.left, ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M,
      (ModObj.translate X t).left x ∈ B) (x : X.left) :
    ∃ W : X.left.Opens, x ∈ W ∧ IsAffineOpen W ∧
      ∀ p : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M, (ModObj.translate X p).left ⁻¹ᵁ W = W := by
  classical
  obtain ⟨φ, n, r, V, N, hN, w, S, hchart, hφ1, hV, haff, hsurj, hloc, hcrel⟩ :=
    exists_semiInvariant_charts (M := M) B hBaff hB
  -- the immersion into projective space
  obtain ⟨ψ, -, hψ, hpre⟩ := IsChartForm.exists_isImmersion hchart hV haff hloc hsurj
  obtain ⟨T, hT⟩ := exists_torusData B φ hφ1 n hN w hcrel
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show x ∈ ⨆ i, V i from hV ▸ trivial)
  -- a weight component of the form of the chart at `x` that does not vanish at `x`
  obtain ⟨m, hmem, hxm⟩ := exists_mem_basicOpen_weightForm w (S j) (V j) (hchart j) x hj
  set G' := TorusData.weightForm (k := k) w (S j) m with hG'
  have hG'mem : G' ∈ MvPolynomial.homogeneousSubmodule N k 1 := TorusData.weightForm_mem _ _
  have hG'0 : evalRat X.hom hN G' ≠ 0 :=
    evalRat_ne_zero_of_mem_basicOpen_chartHom (hchart j) hmem x hxm
  refine ⟨ψ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule N k) G', ?_, ?_, ?_⟩
  · exact ((hchart j).mem_preimage_basicOpen_iff ψ (hψ j) hG'mem hj).2 hxm
  · obtain ⟨d, hd⟩ := T.exists_pow_mem (eq_of_forall_character_eq (k := k) (M := M))
      (S := S) hchart hV haff hsurj j m
    exact IsChartForm.isAffineOpen_preimage_basicOpen hchart hV haff hsurj ψ hψ hpre hG'mem hd
  · have heq := T.preimage_eq_of_forall_le
      (D := ψ ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule N k) G')
      fun t ↦ T.translate_preimage_le hchart hV ψ hψ hG'mem hG'0 t
        (TorusData.scale_weightForm (w := w) t (S j) m)
    rw [hT] at heq
    intro p'
    obtain ⟨t, rfl⟩ := torusPoint_surjective p'
    exact heq t

end DCAG.Toric
