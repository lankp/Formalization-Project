/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.CyclicCover.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForMathlib.FieldTheory.KummerExtension.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Affine
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Basic
import StacksFrontier.AlgebraicGeometry.Properties.ExcellentCriteria
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE

/-!
# Properties of the normalized cyclic cover

## Main results

* `AlgebraicGeometry.CyclicChart.exists_iso_normalizationIn`: the normalized cyclic cover is the
  normalization of $W_0$ in $L = K[t]/(t^w - x)$.
* `AlgebraicGeometry.CyclicChart.isFinite_and_surjective_coverHom`,
  `AlgebraicGeometry.CyclicChart.isNormal_and_isExcellentScheme_cover`: it is finite and surjective
  over $W_0$, normal and excellent.
* `AlgebraicGeometry.CyclicChart.coverAction_comp_coverHom`,
  `AlgebraicGeometry.CyclicChart.coverAction_mul`: the roots of unity act on it over $W_0$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Setup 9.35.

## Tags

cyclic cover, normalization, roots of unity
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.CyclicChart

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] {E : AlgebraicCycle W ℤ}
  (c : CyclicChart W E)

theorem functionFieldHom_algebraMap (b : Γ(W, c.opens)) :
    c.functionFieldHom (algebraMap _ (Spec Γ(W, c.opens)).functionField b) =
      algebraMap _ c.coverRing b :=
  (congrArg (algebraMap c.fractionField c.coverRing) (AlgEquiv.commutes _ b)).trans
    (IsScalarTower.algebraMap_apply _ _ _ b).symm

/-- The integer `w` is not zero in `K`, since $B_0$ contains a primitive root of unity of order
`w`. -/
theorem natCast_w_ne_zero : (c.w : c.fractionField) ≠ 0 := by
  have : NeZero c.w := ⟨(zero_lt_one.trans_le c.one_le).ne'⟩
  exact (c.isPrimitiveRoot.map_of_injective
    (IsFractionRing.injective Γ(W, c.opens) c.fractionField)).neZero'.ne

/-- The ring `L` is reduced and finite over `K`. -/
theorem isReduced_coverRing_and_finite :
    _root_.IsReduced c.coverRing ∧ Module.Finite c.fractionField c.coverRing :=
  AdjoinRoot.isReduced_and_finite_X_pow_sub_C c.natCast_w_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 c.ne_zero)

theorem finite_functionFieldHom : c.functionFieldHom.hom.Finite :=
  (RingHom.finite_algebraMap.2 c.isReduced_coverRing_and_finite.2).comp
    (.of_surjective _ (RingEquiv.surjective _))

/-- **Setup 9.35** (`setup:cyclic`): the normalized cyclic cover is the normalization of
$W_0 \cong \operatorname{Spec}(B_0)$ in `L` in the sense of Setup 9.15. -/
theorem exists_iso_normalizationIn : ∃ e : c.cover ≅ Scheme.normalizationIn c.functionFieldHom,
    e.hom ≫ Scheme.fromNormalizationIn c.functionFieldHom ≫ c.opens.2.isoSpec.inv =
      c.coverHom := by
  obtain ⟨e, he⟩ := Scheme.exists_iso_normalizationIn_spec c.functionFieldHom
    c.functionFieldHom_algebraMap
  exact ⟨e, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.opens.2.isoSpec.inv) he)⟩

/-- **Setup 9.35** (`setup:cyclic`), the morphism `q`.

Source statement: "By Lemma 9.16 (1), $q$ is finite and surjective". -/
@[paper Lan26m "setup:cyclic" "(finite and surjective)"]
theorem isFinite_and_surjective_coverHom (hW : IsQuasiExcellentScheme W) :
    IsFinite c.coverHom ∧ Surjective c.coverHom := by
  obtain ⟨e, he⟩ := c.exists_iso_normalizationIn
  have := c.isReduced_coverRing_and_finite.1
  have : Nontrivial c.coverRing := AdjoinRoot.nontrivial _ (by
    rw [Polynomial.degree_X_pow_sub_C c.one_le]
    exact_mod_cast (zero_lt_one.trans_le c.one_le).ne')
  have h1 : IsQuasiExcellentScheme (Spec Γ(W, c.opens)) :=
    (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType
      (c.opens.2.isoSpec.inv ≫ c.opens.1.ι)).1 hW
  obtain ⟨_, _⟩ := Scheme.isFinite_and_surjective_fromNormalizationIn c.functionFieldHom
    c.finite_functionFieldHom h1
  exact he ▸ ⟨inferInstance, inferInstance⟩

/-- **Setup 9.35** (`setup:cyclic`), the scheme `V`.

Source statement: "$V$ is normal and excellent." -/
@[paper Lan26m "setup:cyclic" "(normal and excellent)"]
theorem isNormal_and_isExcellentScheme_cover (hW : IsExcellentScheme W) :
    IsNormal c.cover ∧ IsExcellentScheme c.cover := by
  obtain ⟨e, -⟩ := c.exists_iso_normalizationIn
  have := c.isReduced_coverRing_and_finite.1
  have := Scheme.isNormal_normalizationIn c.functionFieldHom c.finite_functionFieldHom
  have := (c.isFinite_and_surjective_coverHom hW.isQuasiExcellentScheme).1
  exact ⟨isNormal_of_iso e,
    (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType
      (c.coverHom ≫ c.opens.1.ι)).2 hW⟩

/-- **Setup 9.35** (`setup:cyclic`), the action on `V` is one over $W_0$.

Source statement: "This action of $\mu_w$ on $L$ preserves the integral closure in $L$ of every
subring of $K$. Hence, $\mu_w$ acts on $V$ over $W_0$."

The action on the integral closure is `AlgebraicGeometry.CyclicChart.coverAut`; that it is one on
`V` is `AlgebraicGeometry.CyclicChart.coverAction_mul`.  For every ring `B` with a homomorphism to
`K`, in particular for a subring of `K`, the integral closure of `B` in `L` is preserved by
`AdjoinRoot.autAdjoinRootXPowSubC_mem_cyclicModule` with $a = 0$. -/
@[paper Lan26m "setup:cyclic" "(action over W_0)", reassoc]
theorem coverAction_comp_coverHom (θ : _root_.rootsOfUnity c.w c.fractionField) :
    c.coverAction θ ≫ c.coverHom = c.coverHom := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (Spec.map_comp _ _).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (c.coverAut θ).commutes)))

@[simp]
theorem coverAction_one : c.coverAction 1 = 𝟙 _ := by
  have h : CommRingCat.ofHom (c.coverAut 1).toRingHom = 𝟙 _ := by
    rw [map_one]
    rfl
  exact (congrArg Spec.map h).trans (Spec.map_id _)

/-- The morphisms `AlgebraicGeometry.CyclicChart.coverAction` form an action of the group of roots
of unity. -/
theorem coverAction_mul (θ θ' : _root_.rootsOfUnity c.w c.fractionField) :
    c.coverAction (θ * θ') = c.coverAction θ ≫ c.coverAction θ' := by
  refine Eq.trans (congrArg Spec.map ?_) (Spec.map_comp _ _)
  exact CommRingCat.hom_ext (RingHom.ext fun f ↦ DFunLike.congr_fun (map_mul c.coverAut θ θ') f)

end AlgebraicGeometry.CyclicChart
