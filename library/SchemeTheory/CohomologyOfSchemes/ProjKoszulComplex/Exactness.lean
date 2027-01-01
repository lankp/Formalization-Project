/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/Exactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.BiproductStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjKoszulComplex.Complex

/-!
# Exactness of the Koszul complex on projective space

On `ℙⁿ_A` the Koszul complex `0 ⟶ 𝒪(a) ⟶ 𝒪(a+1)^{n+1} ⟶ ⋯ ⟶ 𝒪(a+n+1) ⟶ 0` of the coordinates is
exact, for every integer `a`.  At a point where the coordinate `Xᵢ` is invertible, the complex of
stalks is the Koszul complex of the sequence `X₀/Xᵢ, …, Xₙ/Xᵢ`, which contains the element `1`.

## Main definitions

* `coordRatioStalk`: the element `X_k/Xᵢ` of the local ring at a point.
* `koszulStalkCoord`: the coordinates of an element of the stalk of a term.

## Main results

* `koszulStalkCoord_stalkMap_koszulDiff`: the differential on stalks.
* `acyclic_koszulComplex`: the exactness.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01MN, 0BQS
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjKoszulComplex

universe u

open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections
open DCAG.AlgebraicGeometry.ProjTrivialization

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable (A : Type u) [CommRing A] (n : ℕ)

/-- The local ring of `ℙⁿ_A` at a point. -/
abbrev koszulStalkRing (x : ProjectiveSpectrum.top (polyGrading A n)) : Type u :=
  ToType ((ProjectiveSpectrum.Proj.structureSheaf (polyGrading A n)).presheaf.stalk x)

variable (a : ℤ)

section Point

variable (x : ProjectiveSpectrum.top (polyGrading A n)) (i : Fin (n + 1))
  (hx : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ∉ x.asHomogeneousIdeal)

/-! ### The elements `X_k/Xᵢ` of a local ring -/

/-- The element `X_k/Xᵢ` of the local ring at a point `x` where `Xᵢ` is invertible. -/
def coordRatioStalk (k : Fin (n + 1)) : koszulStalkRing A n x :=
  (Proj.stalkIso' (polyGrading A n) x).symm
    (twistRatio (polyGrading A n) (X_mem_one A n i) hx ⟨MvPolynomial.X k, X_mem_one A n k⟩)

/-- The element `Xᵢ/Xᵢ` is `1`. -/
theorem coordRatioStalk_self : coordRatioStalk A n x i hx i = 1 := by
  have hmem : (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ 1 ∈
      x.asHomogeneousIdeal.toIdeal.primeCompl :=
    x.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hx 1
  have h : twistRatio (polyGrading A n) (X_mem_one A n i) hx
      ⟨MvPolynomial.X i, X_mem_one A n i⟩ = 1 := by
    refine HomogeneousLocalization.val_injective _ ?_
    rw [val_twistRatio, HomogeneousLocalization.val_one]
    refine Eq.trans (congrArg (fun y : MvPolynomial (Fin (n + 1)) A ↦
      Localization.mk y (⟨(MvPolynomial.X i : MvPolynomial (Fin (n + 1)) A) ^ 1, hmem⟩ :
        x.asHomogeneousIdeal.toIdeal.primeCompl)) (pow_one _).symm) ?_
    exact Localization.mk_self ⟨_, hmem⟩
  rw [coordRatioStalk, h, map_one]

/-! ### Coordinates on the stalks -/

/-- The isomorphism of the stalk of `𝒪(d)` at `x` with the local ring given by `Xᵢ`. -/
def twistStalkEquivX (d : ℤ) :
    ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj (projRingSheaf (polyGrading A n)) x
        (twistingSheaf (polyGrading A n) d)) ≃+ koszulStalkRing A n x :=
  (twistingSheafStalkEquiv (polyGrading A n) (X_mem_one A n i) hx d).toAddEquiv

/-- The coordinate at `s` of an element of the stalk of the `j`-th term. -/
def koszulStalkCoord (j : ℤ) (s : koszulIndex (n + 1) j)
    (z : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (projRingSheaf (polyGrading A n)) x (koszulTerm A n a j))) :
    koszulStalkRing A n x :=
  twistStalkEquivX A n x i hx (a + j)
    ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
      (biproduct.π (koszulFamily A n a j) s)).hom z)

/-- An element of the stalk of a term is determined by its coordinates. -/
theorem koszulStalkCoord_injective (j : ℤ)
    {z z' : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (projRingSheaf (polyGrading A n)) x (koszulTerm A n a j))}
    (h : ∀ s, koszulStalkCoord A n a x i hx j s z = koszulStalkCoord A n a x i hx j s z') :
    z = z' := by
  have hcomp : ∀ s, (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
        (projRingSheaf (polyGrading A n)) x (biproduct.π (koszulFamily A n a j) s)).hom z =
      (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
        (biproduct.π (koszulFamily A n a j) s)).hom z' := fun s ↦
    (twistStalkEquivX A n x i hx (a + j)).injective (h s)
  have hz := _root_.AlgebraicGeometry.SheafOfModules.stalkBiproductLift_stalkMap_π
    (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j) z
  have hz' := _root_.AlgebraicGeometry.SheafOfModules.stalkBiproductLift_stalkMap_π
    (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j) z'
  rw [← hz, ← hz']
  exact congrArg _ (funext hcomp)

/-- Every family of elements of the local ring is the family of coordinates of an element of the
stalk. -/
theorem exists_koszulStalkCoord_eq (j : ℤ) (c : koszulIndex (n + 1) j → koszulStalkRing A n x) :
    ∃ z, ∀ s, koszulStalkCoord A n a x i hx j s z = c s := by
  classical
  refine ⟨_root_.AlgebraicGeometry.SheafOfModules.stalkBiproductLift
    (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j)
    fun s ↦ (twistStalkEquivX A n x i hx (a + j)).symm (c s), fun s ↦ ?_⟩
  refine Eq.trans (congrArg (twistStalkEquivX A n x i hx (a + j)) ?_)
    ((twistStalkEquivX A n x i hx (a + j)).apply_symm_apply (c s))
  refine Eq.trans (map_sum (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
      (projRingSheaf (polyGrading A n)) x (biproduct.π (koszulFamily A n a j) s)).hom
    (fun t ↦ (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
        (projRingSheaf (polyGrading A n)) x (biproduct.ι (koszulFamily A n a j) t)).hom
      ((twistStalkEquivX A n x i hx (a + j)).symm (c t)))
    Finset.univ) ?_
  refine Eq.trans (Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun t _ hts ↦
    _root_.AlgebraicGeometry.SheafOfModules.stalkMap_π_stalkMap_ι_ne
      (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j) hts _) ?_
  exact _root_.AlgebraicGeometry.SheafOfModules.stalkMap_π_stalkMap_ι_self
    (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j) s _

/-! ### The differential on stalks -/

/-- The evaluation of homomorphisms at an element. -/
private def evalModuleHom {R : Type u} [Ring R] {M N : ModuleCat.{u} R} (y : M) :
    (M ⟶ N) →+ N where
  toFun Φ := Φ.hom y
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The multiplication by `X_k` is, on stalks, the multiplication by `X_k/Xᵢ`. -/
theorem twistStalkEquivX_stalkMap_twistMulX (d e : ℤ) (he : (1 : ℤ) + d = e)
    (k : Fin (n + 1))
    (y : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (projRingSheaf (polyGrading A n)) x (twistingSheaf (polyGrading A n) d))) :
    twistStalkEquivX A n x i hx e
        ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
          (twistMulX A n k d e he)).hom y) =
      coordRatioStalk A n x i hx k * twistStalkEquivX A n x i hx d y := by
  obtain rfl : e = ((1 : ℕ) : ℤ) + d := by rw [Nat.cast_one]; exact he.symm
  exact twistingSheafStalkEquiv_stalkMap_twistMulLeftInt (polyGrading A n) (X_mem_one A n i) hx d
    ⟨MvPolynomial.X k, X_mem_one A n k⟩ y

omit hx in
/-- For `t = s ∪ {k}` the entry of the Koszul differential is, on stalks, `±Xₖ`. -/
private theorem stalkMap_koszulCoeff_eq (j : ℤ) (s : koszulIndex (n + 1) j)
    (t : koszulIndex (n + 1) (j + 1)) {k : Fin (n + 1)} (hk : k ∉ s.1) (ht : t.1 = insert k s.1)
    (hdeg : (1 : ℤ) + (a + j) = a + (j + 1)) :
    _root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
        (koszulCoeff A n a j s t) =
      koszulSign k s.1 • _root_.AlgebraicGeometry.SheafOfModules.stalkMap
        (projRingSheaf (polyGrading A n)) x (twistMulX A n k (a + j) (a + (j + 1)) hdeg) :=
  (congrArg (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x)
    (koszulCoeff_eq A n a j s t hk ht)).trans
    (_root_.CategoryTheory.Functor.map_zsmul
      (_root_.AlgebraicGeometry.SheafOfModules.stalkFunctor (projRingSheaf (polyGrading A n)) x))

omit hx in
/-- The entry of the Koszul differential is zero on stalks if `t` is not of the form `s ∪ {k}`. -/
private theorem stalkMap_koszulCoeff_eq_zero (j : ℤ) (s : koszulIndex (n + 1) j)
    (t : koszulIndex (n + 1) (j + 1)) (h : ∀ k : Fin (n + 1), k ∉ s.1 → t.1 ≠ insert k s.1) :
    _root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
      (koszulCoeff A n a j s t) = 0 :=
  (congrArg (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x)
    (koszulCoeff_eq_zero A n a j s t h)).trans
    (_root_.CategoryTheory.Functor.map_zero
      (_root_.AlgebraicGeometry.SheafOfModules.stalkFunctor (projRingSheaf (polyGrading A n)) x)
      _ _)

/-- The matrix entries of the Koszul differential are, on stalks, those of the sequence
`X₀/Xᵢ, …, Xₙ/Xᵢ`. -/
theorem twistStalkEquivX_stalkMap_koszulCoeff (j : ℤ) (s : koszulIndex (n + 1) j)
    (t : koszulIndex (n + 1) (j + 1))
    (y : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (projRingSheaf (polyGrading A n)) x (twistingSheaf (polyGrading A n) (a + j)))) :
    twistStalkEquivX A n x i hx (a + (j + 1))
        ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
          (koszulCoeff A n a j s t)).hom y) =
      koszulRatioCoeff (coordRatioStalk A n x i hx) s t *
        twistStalkEquivX A n x i hx (a + j) y := by
  classical
  have hdeg : (1 : ℤ) + (a + j) = a + (j + 1) := by ring
  by_cases hex : ∃ k : Fin (n + 1), k ∉ s.1 ∧ t.1 = insert k s.1
  · obtain ⟨k, hk, ht⟩ := hex
    refine Eq.trans (congrArg (fun Φ ↦
      twistStalkEquivX A n x i hx (a + (j + 1)) (ModuleCat.Hom.hom Φ y))
      (stalkMap_koszulCoeff_eq A n a x j s t hk ht hdeg)) ?_
    refine Eq.trans ((congrArg (twistStalkEquivX A n x i hx (a + (j + 1)))
      (map_zsmul (evalModuleHom y) (koszulSign k s.1) _)).trans
      (map_zsmul _ (koszulSign k s.1) _)) ?_
    refine Eq.trans (congrArg (fun b : koszulStalkRing A n x ↦ koszulSign k s.1 • b)
      (twistStalkEquivX_stalkMap_twistMulX A n x i hx (a + j) (a + (j + 1)) hdeg k y)) ?_
    rw [koszulRatioCoeff_eq _ s t hk ht, zsmul_eq_mul, mul_assoc]
  · have hzero : ∀ k : Fin (n + 1), k ∉ s.1 → t.1 ≠ insert k s.1 :=
      fun k hk ht ↦ hex ⟨k, hk, ht⟩
    refine Eq.trans (congrArg (fun Φ ↦
      twistStalkEquivX A n x i hx (a + (j + 1)) (ModuleCat.Hom.hom Φ y))
      (stalkMap_koszulCoeff_eq_zero A n a x j s t hzero)) ?_
    rw [koszulRatioCoeff_eq_zero _ s t hzero, zero_mul]
    exact (congrArg (twistStalkEquivX A n x i hx (a + (j + 1)))
      (map_zero (evalModuleHom y))).trans (map_zero _)

/-- The homomorphism of stalks of a composite is the composite of the homomorphisms of stalks. -/
private theorem stalkMap_comp_apply
    {M N P : SheafOfModules.{u} (projRingSheaf (polyGrading A n))} (φ : M ⟶ N) (ψ : N ⟶ P)
    (w : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (projRingSheaf (polyGrading A n)) x M)) :
    (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x ψ).hom
        ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap
          (projRingSheaf (polyGrading A n)) x φ).hom w) =
      (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
        (φ ≫ ψ)).hom w :=
  congrArg (fun Φ ↦ ModuleCat.Hom.hom Φ w)
    (((_root_.AlgebraicGeometry.SheafOfModules.stalkFunctor
      (projRingSheaf (polyGrading A n)) x).map_comp φ ψ).symm)

/-- The component of the differential on stalks from the summand `s` to the summand `t` is the
matrix entry. -/
private theorem stalkMap_π_stalkMap_koszulDiff_stalkMap_ι (j : ℤ) (s : koszulIndex (n + 1) j)
    (t : koszulIndex (n + 1) (j + 1))
    (w : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j s))) :
    (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
          (biproduct.π (koszulFamily A n a (j + 1)) t)).hom
        ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
          (koszulDiff A n a j)).hom
          ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap
            (projRingSheaf (polyGrading A n)) x
            (biproduct.ι (koszulFamily A n a j) s)).hom w)) =
      (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
        (koszulCoeff A n a j s t)).hom w :=
  ((congrArg (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
          (projRingSheaf (polyGrading A n)) x
          (biproduct.π (koszulFamily A n a (j + 1)) t)).hom
        (stalkMap_comp_apply A n x (biproduct.ι (koszulFamily A n a j) s)
          (koszulDiff A n a j) w)).trans
      (stalkMap_comp_apply A n x (biproduct.ι (koszulFamily A n a j) s ≫ koszulDiff A n a j)
        (biproduct.π (koszulFamily A n a (j + 1)) t) w)).trans
    (congrArg (fun Φ : koszulFamily A n a j s ⟶ twistingSheaf (polyGrading A n) (a + (j + 1)) ↦
        (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
          (projRingSheaf (polyGrading A n)) x Φ).hom w)
      ((Category.assoc _ _ _).trans (biproduct_ι_comp_koszulDiff_comp_π A n a j s t)))

omit hx in
/-- The component at `t` of the differential of the element of the stalk with components `c s` is
the sum of the images of the `c s`. -/
private theorem stalkMap_π_stalkMap_koszulDiff_stalkBiproductLift (j : ℤ)
    (t : koszulIndex (n + 1) (j + 1)) (c : ∀ s : koszulIndex (n + 1) j,
      ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
        (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j s))) :
    (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
        (projRingSheaf (polyGrading A n)) x
        (biproduct.π (koszulFamily A n a (j + 1)) t)).hom
      ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap
        (projRingSheaf (polyGrading A n)) x (koszulDiff A n a j)).hom
        (_root_.AlgebraicGeometry.SheafOfModules.stalkBiproductLift
          (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j) c)) =
    ∑ s : koszulIndex (n + 1) j, (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
      (projRingSheaf (polyGrading A n)) x (koszulCoeff A n a j s t)).hom (c s) := by
  classical
  refine Eq.trans (congrArg (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
    (projRingSheaf (polyGrading A n)) x
    (biproduct.π (koszulFamily A n a (j + 1)) t)).hom
    (map_sum (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
        (projRingSheaf (polyGrading A n)) x (koszulDiff A n a j)).hom
      (fun s ↦ (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
          (projRingSheaf (polyGrading A n)) x
          (biproduct.ι (koszulFamily A n a j) s)).hom (c s))
      Finset.univ)) ?_
  refine Eq.trans (map_sum (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
      (projRingSheaf (polyGrading A n)) x
      (biproduct.π (koszulFamily A n a (j + 1)) t)).hom _ Finset.univ) ?_
  exact Finset.sum_congr rfl fun s _ ↦
    stalkMap_π_stalkMap_koszulDiff_stalkMap_ι A n a x j s t (c s)

/-- The differential on stalks is, in coordinates, the Koszul differential of the sequence
`X₀/Xᵢ, …, Xₙ/Xᵢ`. -/
theorem koszulStalkCoord_stalkMap_koszulDiff (j : ℤ) (t : koszulIndex (n + 1) (j + 1))
    (z : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (projRingSheaf (polyGrading A n)) x (koszulTerm A n a j))) :
    koszulStalkCoord A n a x i hx (j + 1) t
        ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
          (koszulDiff A n a j)).hom z) =
      ∑ s : koszulIndex (n + 1) j, koszulRatioCoeff (coordRatioStalk A n x i hx) s t *
        koszulStalkCoord A n a x i hx j s z := by
  classical
  have key : ∀ c : ∀ s : koszulIndex (n + 1) j,
        ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
          (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j s)),
      koszulStalkCoord A n a x i hx (j + 1) t
          ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap
            (projRingSheaf (polyGrading A n)) x (koszulDiff A n a j)).hom
            (_root_.AlgebraicGeometry.SheafOfModules.stalkBiproductLift
              (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j) c)) =
        ∑ s : koszulIndex (n + 1) j, koszulRatioCoeff (coordRatioStalk A n x i hx) s t *
          twistStalkEquivX A n x i hx (a + j) (c s) := by
    intro c
    refine Eq.trans (congrArg (twistStalkEquivX A n x i hx (a + (j + 1)))
      (stalkMap_π_stalkMap_koszulDiff_stalkBiproductLift A n a x j t c)) ?_
    refine Eq.trans (map_sum (twistStalkEquivX A n x i hx (a + (j + 1))) _ Finset.univ) ?_
    exact Finset.sum_congr rfl fun s _ ↦
      twistStalkEquivX_stalkMap_koszulCoeff A n a x i hx j s t (c s)
  have hz := _root_.AlgebraicGeometry.SheafOfModules.stalkBiproductLift_stalkMap_π
    (projRingSheaf (polyGrading A n)) x (koszulFamily A n a j) z
  exact (congrArg (fun z' ↦ koszulStalkCoord A n a x i hx (j + 1) t
    ((_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
      (koszulDiff A n a j)).hom z')) hz.symm).trans (key _)

/-! ### Exactness -/

/-- The coordinates of zero are zero. -/
theorem koszulStalkCoord_zero (j : ℤ) (s : koszulIndex (n + 1) j) :
    koszulStalkCoord A n a x i hx j s 0 = 0 :=
  (congrArg (twistStalkEquivX A n x i hx (a + j)) (map_zero _)).trans (map_zero _)

/-- The differential of the complex of stalks is the homomorphism of stalks of the Koszul
differential. -/
private theorem stalkComplex_d_apply (j : ℤ)
    (z : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
      (projRingSheaf (polyGrading A n)) x (koszulTerm A n a j))) :
    ModuleCat.Hom.hom ((((_root_.AlgebraicGeometry.SheafOfModules.stalkFunctor
          (projRingSheaf (polyGrading A n)) x).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (koszulComplex A n a)).d j (j + 1)) z =
      (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
        (koszulDiff A n a j)).hom z :=
  congrArg (fun φ ↦ ModuleCat.Hom.hom φ z)
    (congrArg (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
      (projRingSheaf (polyGrading A n)) x) (koszulComplex_d A n a j))

/-- The complex of stalks is exact in degree `j + 1` if every element of the kernel of the
differential comes from degree `j`. -/
private theorem exactAt_stalk_of_exists (j : ℤ)
    (h : ∀ z : ↥(_root_.AlgebraicGeometry.SheafOfModules.stalkObj
        (projRingSheaf (polyGrading A n)) x (koszulTerm A n a (j + 1))),
      (_root_.AlgebraicGeometry.SheafOfModules.stalkMap (projRingSheaf (polyGrading A n)) x
          (koszulDiff A n a (j + 1))).hom z = 0 →
        ∃ w, (_root_.AlgebraicGeometry.SheafOfModules.stalkMap
          (projRingSheaf (polyGrading A n)) x (koszulDiff A n a j)).hom w = z) :
    (((_root_.AlgebraicGeometry.SheafOfModules.stalkFunctor
        (projRingSheaf (polyGrading A n)) x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (koszulComplex A n a)).ExactAt (j + 1) := by
  refine (HomologicalComplex.exactAt_iff' _ j (j + 1) (j + 1 + 1)
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).mpr ?_
  refine (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mpr fun z hz ↦ ?_
  obtain ⟨w, hw⟩ := h z ((stalkComplex_d_apply A n a x (j + 1) z).symm.trans hz)
  exact ⟨w, (stalkComplex_d_apply A n a x j w).trans hw⟩

include i hx in
/-- The complex of stalks of the Koszul complex is exact in degree `j + 1` at a point where `Xᵢ` is
invertible. -/
theorem exactAt_stalk_koszulComplex_succ (j : ℤ) :
    (((_root_.AlgebraicGeometry.SheafOfModules.stalkFunctor
        (projRingSheaf (polyGrading A n)) x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (koszulComplex A n a)).ExactAt (j + 1) := by
  classical
  refine exactAt_stalk_of_exists A n a x j fun z hgz ↦ ?_
  obtain ⟨v, hv⟩ := exists_sum_koszulRatioCoeff_eq (coordRatioStalk A n x i hx)
    (coordRatioStalk_self A n x i hx) j
    (fun t ↦ koszulStalkCoord A n a x i hx (j + 1) t z) fun u ↦
      (koszulStalkCoord_stalkMap_koszulDiff A n a x i hx (j + 1) u z).symm.trans
        ((congrArg (koszulStalkCoord A n a x i hx (j + 1 + 1) u) hgz).trans
          (koszulStalkCoord_zero A n a x i hx (j + 1 + 1) u))
  obtain ⟨w, hw⟩ := exists_koszulStalkCoord_eq A n a x i hx j v
  refine ⟨w, koszulStalkCoord_injective A n a x i hx (j + 1) fun t ↦ ?_⟩
  refine (koszulStalkCoord_stalkMap_koszulDiff A n a x i hx j t w).trans ?_
  exact (Finset.sum_congr rfl fun s _ ↦ congrArg _ (hw s)).trans (hv t)

end Point

/-- The complex of stalks of the Koszul complex is exact at every point. -/
theorem acyclic_stalk_koszulComplex (x : ProjectiveSpectrum.top (polyGrading A n)) :
    (((_root_.AlgebraicGeometry.SheafOfModules.stalkFunctor
        (projRingSheaf (polyGrading A n)) x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (koszulComplex A n a)).Acyclic := by
  intro j
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = k + 1 := ⟨j - 1, by ring⟩
  obtain ⟨i, hx⟩ := exists_X_notMem_asHomogeneousIdeal A n x
  exact exactAt_stalk_koszulComplex_succ A n a x i hx k

/-- The Koszul complex `0 ⟶ 𝒪(a) ⟶ 𝒪(a+1)^{n+1} ⟶ ⋯ ⟶ 𝒪(a+n+1) ⟶ 0` on `ℙⁿ_A` is exact. -/
@[stacks 0BQS]
theorem acyclic_koszulComplex : (koszulComplex A n a).Acyclic :=
  (_root_.AlgebraicGeometry.SheafOfModules.acyclic_iff_forall_stalk_acyclic
    (projRingSheaf (polyGrading A n)) (koszulComplex A n a)).mpr
    (acyclic_stalk_koszulComplex A n a)

end DCAG.AlgebraicGeometry.ProjKoszulComplex
