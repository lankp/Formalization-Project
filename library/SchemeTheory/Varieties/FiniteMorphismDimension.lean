/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.Defs.Dimension.Formula

/-!
# Dimensions along a finite morphism of schemes over a field

A finite morphism does not change the transcendence degrees of residue fields.  Hence, for a finite
morphism `g : X ⟶ Y` from an irreducible scheme to an equidimensional scheme of finite type over a
field which is an isomorphism on local rings at the generic point of `X`, the local rings of `X` at
`x` and of `Y` at `g x` have the same Krull dimension.

## Main results

* `AlgebraicGeometry.trdeg_residueField_eq_of_isFinite`: the transcendence degrees.
* `AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isIso_stalkMap`: the dimensions of `X`
  and `Y`.
* `AlgebraicGeometry.ringKrullDim_stalk_eq_of_isFinite_of_isIso_stalkMap`: the dimensions of the
  local rings.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The residue field extensions of a finite morphism are algebraic. -/
theorem isIntegral_residueFieldMap_of_isFinite {X Y : Scheme.{u}} (g : X ⟶ Y) [IsFinite g] (x : X) :
    (g.residueFieldMap x).hom.IsIntegral := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
  let := (g.residueFieldMap x).hom.toAlgebra
  have hV := hU.preimage g
  have h (b : Γ(X, g ⁻¹ᵁ U)) :
      _root_.IsIntegral (Y.residueField (g x)) (X.evaluation (g ⁻¹ᵁ U) x hx b) := by
    obtain ⟨p, hp, hpb⟩ := (g.finite_app U hU).to_isIntegral b
    refine ⟨p.map (Y.evaluation U (g x) hx).hom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 := congrArg (X.evaluation (g ⁻¹ᵁ U) x hx).hom hpb
    rw [Polynomial.hom_eval₂, map_zero] at h1
    refine Eq.trans (congrArg (fun φ ↦ Polynomial.eval₂ φ _ p) (RingHom.ext fun a ↦ ?_)) h1
    exact Scheme.evaluation_naturality_apply g x hx a
  intro y
  obtain ⟨y, rfl⟩ := X.residue_surjective x y
  let : Algebra Γ(X, g ⁻¹ᵁ U) (X.presheaf.stalk x) := (X.presheaf.germ _ x hx).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl y
  have hs' : X.residue x y * X.evaluation (g ⁻¹ᵁ U) x hx s = X.evaluation (g ⁻¹ᵁ U) x hx a :=
    (map_mul _ _ _).symm.trans (congrArg _ hs)
  have h0 : X.evaluation (g ⁻¹ᵁ U) x hx s ≠ 0 :=
    ((IsLocalization.map_units (X.presheaf.stalk x) s).map (X.residue x).hom).ne_zero
  rw [(eq_div_iff h0).2 hs']
  exact (h a).mul (h s).inv

/-- For a finite morphism `g` of schemes over a field `k`, the residue fields at `x` and `g x` have
the same transcendence degree over `k`. -/
theorem trdeg_residueField_eq_of_isFinite (k : Type u) [Field k] {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsFinite g] (sY : Y ⟶ Spec (.of k)) (x : X) :
    letI : Algebra k (Y.residueField (g x)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.Γevaluation (g x)).hom.toAlgebra
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ sY).appTop ≫ X.Γevaluation x).hom.toAlgebra
    Algebra.trdeg k (X.residueField x) = Algebra.trdeg k (Y.residueField (g x)) := by
  let : Algebra k (Y.residueField (g x)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.Γevaluation (g x)).hom.toAlgebra
  let : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ sY).appTop ≫ X.Γevaluation x).hom.toAlgebra
  let := (g.residueFieldMap x).hom.toAlgebra
  have hcomm : ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.Γevaluation (g x)) ≫
      g.residueFieldMap x =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ sY).appTop ≫ X.Γevaluation x := by
    rw [Scheme.Hom.comp_appTop]
    simp only [Category.assoc, Scheme.Γevaluation_naturality]
  have : IsScalarTower k (Y.residueField (g x)) (X.residueField x) :=
    .of_algebraMap_eq fun r ↦ (ConcreteCategory.congr_hom hcomm r).symm
  have : Algebra.IsIntegral (Y.residueField (g x)) (X.residueField x) :=
    ⟨isIntegral_residueFieldMap_of_isFinite g x⟩
  rw [← trdeg_add_eq k (Y.residueField (g x)) (A := X.residueField x),
    trdeg_eq_zero (R := Y.residueField (g x)), add_zero]

section

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (g : X ⟶ Y) [IsFinite g]
  (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IrreducibleSpace X]

include f in
/-- Let `g : X ⟶ Y` be a finite morphism from an irreducible scheme to an equidimensional scheme
locally of finite type over a field.  If `g` is an isomorphism on local rings at the generic point
of `X`, then `X` and `Y` have the same dimension [Stacks, Tag 0A21]. -/
theorem topologicalKrullDim_eq_of_isFinite_of_isIso_stalkMap
    [IsIso (g.stalkMap (genericPoint X))] (hY : Equidimensional Y) :
    topologicalKrullDim X = topologicalKrullDim Y := by
  have h := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X (g ≫ f) (genericPoint X)
  rw [trdeg_residueField_eq_of_isFinite k g f, ← ringKrullDim_eq_of_ringEquiv
      (asIso (g.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv,
    ← topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y f] at h
  exact (topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k X (g ≫ f)
    (.of_preirreducibleSpace X) _).symm.trans
      (h.trans (topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k Y f hY _))

include f in
/-- Let `g : X ⟶ Y` be a finite morphism from an irreducible scheme to an equidimensional scheme
locally of finite type over a field.  If `g` is an isomorphism on local rings at the generic point
of `X`, then the local rings at `x` and `g x` have the same dimension [Stacks, Tag 0A21]. -/
theorem ringKrullDim_stalk_eq_of_isFinite_of_isIso_stalkMap
    [IsIso (g.stalkMap (genericPoint X))] (hY : Equidimensional Y) (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (g x)) := by
  have h := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X (g ≫ f) x
  rw [trdeg_residueField_eq_of_isFinite k g f,
    topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k X (g ≫ f)
      (.of_preirreducibleSpace X), topologicalKrullDim_eq_of_isFinite_of_isIso_stalkMap g f hY,
    ← topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k Y f hY (g x),
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y f] at h
  let : Algebra k (Y.residueField (g x)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Y.Γevaluation (g x)).hom.toAlgebra
  have := residueField_finTrdeg k f (g x)
  have hfin : Cardinal.toENat (Algebra.trdeg k (Y.residueField (g x))) ≠ ⊤ :=
    Cardinal.toENat_ne_top.2 (trdeg_lt_aleph0 k _)
  have hbot (R : Type u) [CommRing R] [Nontrivial R] : ringKrullDim R ≠ ⊥ :=
    ((WithBot.bot_lt_coe 0).trans_le ringKrullDim_nonneg_of_nontrivial).ne'
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 (hbot (X.presheaf.stalk x))
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.1 (hbot (Y.presheaf.stalk (g x)))
  rw [← ha, ← hb] at h ⊢
  exact congrArg _ (ENat.add_right_injective_of_ne_top hfin (WithBot.coe_injective h)).symm

end

end AlgebraicGeometry
