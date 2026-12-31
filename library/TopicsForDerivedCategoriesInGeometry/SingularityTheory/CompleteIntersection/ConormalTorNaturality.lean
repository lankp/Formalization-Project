/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BarResolutionTwoActions
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalTorSequence
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeSquareMap
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeTorAction

/-!
# The identifications in degree minus one and their naturality

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras with kernel `I`,
given as an extension `P : Algebra.Extension k R` with `A = P.Ring`, with `A` and `R` projective
over `k`.  The isomorphisms
$H^{-1}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_1(R, R) \cong I \otimes_A R \cong I / I^2$ of
[Lan26l, Remark 4.3] are natural for commutative squares with sides `A → S`, `A' → R`, `A → A'` and
`S → R`.

## Main definitions

* `DCAG.CompleteIntersection.torOneKerTensorIso`: the connecting isomorphism
  $\operatorname{Tor}^A_1(R, R) \cong I \otimes_A R$.
* `DCAG.CompleteIntersection.kerTensorCotangentIso`: the isomorphism
  $I \otimes_A R \cong I / I^2$.
* `DCAG.CompleteIntersection.kerTensorSquareMap`,
  `DCAG.CompleteIntersection.torOneSquareMap`: the maps induced by a square on
  $I \otimes_A R$ and on Tor.

## Main results

* `DCAG.CompleteIntersection.torOneSquareMap_class`: the map on Tor is induced by any
  morphism of projective resolutions, and so does not depend on it.
* `DCAG.CompleteIntersection.kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor`: the
  composite of the three isomorphisms is `diagonalBaseChangeHomologyNegOneIso`.
* `DCAG.CompleteIntersection.homologyIsoTor_diagonalBaseChangeSquareMap`,
  `DCAG.CompleteIntersection.torOneKerTensorIso_torOneSquareMap`,
  `DCAG.CompleteIntersection.kerTensorCotangentIso_kerTensorSquareMap`: the three squares.
* `DCAG.CompleteIntersection.homologyπ_eq_of_iCycles_eq`: the two actions in degree minus
  one.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

section Single

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-! ### The isomorphisms -/

/-- The inclusion `I → A` of the kernel of `A → R` becomes zero after tensoring with `R` over
`A`. -/
lemma kerShortComplex_f_whiskerRight_of_eq_zero :
    (kerShortComplex P).f ▷ ModuleCat.of P.Ring R = 0 :=
  (cancel_mono (λ_ (ModuleCat.of P.Ring R)).hom).1
    ((kerTensorToRing_eq P).symm.trans
      ((kerTensorToRing_eq_zero P).trans Limits.zero_comp.symm))

/-- The connecting homomorphism $\operatorname{Tor}^A_1(R, R) \to I \otimes_A R$ is an
isomorphism, because `I ⊗[A] R → R` is zero. -/
instance instIsIsoTorOneToTensorKerShortComplex :
    IsIso (torOneToTensor (kerShortComplex_shortExact P) (ModuleCat.of P.Ring R)) :=
  have : Module.Flat P.Ring (kerShortComplex P).X₂ := inferInstanceAs (Module.Flat P.Ring P.Ring)
  have : Epi (torOneToTensor (kerShortComplex_shortExact P) (ModuleCat.of P.Ring R)) :=
    (exact_torOneToTensor (kerShortComplex_shortExact P) (ModuleCat.of P.Ring R)).epi_f
      (kerShortComplex_f_whiskerRight_of_eq_zero P)
  isIso_of_mono_of_epi _

/-- The connecting isomorphism $\operatorname{Tor}^A_1(R, R) \cong I \otimes_A R$ of the sequence
`0 → I → A → R → 0`. -/
def torOneKerTensorIso :
    ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R) ≅
      ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R :=
  (asIso (torOneToTensor (kerShortComplex_shortExact P) (ModuleCat.of P.Ring R)) :)

/-- The isomorphism $I \otimes_A R \cong I / I^2$, $i \otimes r \mapsto r \cdot [i]$, of
`A`-modules. -/
def kerTensorCotangentIso :
    ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R ≅ ModuleCat.of P.Ring P.Cotangent :=
  ((TensorProduct.comm P.Ring P.ker R).trans
    (P.cotangentEquiv.restrictScalars P.Ring)).toModuleIso

/-- The isomorphism `I ⊗[A] R ≅ I / I ^ 2` sends `i ⊗ r` to `r` times the class of `i`. -/
lemma kerTensorCotangentIso_hom_tmul (i : P.ker) (r : R) :
    (kerTensorCotangentIso P).hom (i ⊗ₜ[P.Ring] r) = r • Algebra.Extension.Cotangent.mk i :=
  rfl

/-- The multiplication `I ⊗[A] M → M`, `i ⊗ m ↦ i • m`, for an `A`-module `M`. -/
def kerTensorMul (M : ModuleCat.{u} P.Ring) : P.ker ⊗[P.Ring] M →ₗ[P.Ring] M :=
  TensorProduct.lift ((LinearMap.lsmul P.Ring M).comp P.ker.subtype)

/-- For an `A`-module `M`, the map `I ⊗[A] M → M` sends `i ⊗ m` to `i • m`. -/
lemma kerTensorMul_tmul (M : ModuleCat.{u} P.Ring) (i : P.ker) (m : M) :
    kerTensorMul P M (i ⊗ₜ[P.Ring] m) = (i : P.Ring) • m :=
  rfl

/-- For an `A`-module `M`, the inclusion `I → A` tensored with `M` sends `x` to `1 ⊗ μ(x)`, where
`μ : I ⊗[A] M → M` is the multiplication `i ⊗ m ↦ i • m`. -/
lemma kerShortComplex_f_whiskerRight_apply (M : ModuleCat.{u} P.Ring) (x : P.ker ⊗[P.Ring] M) :
    ((kerShortComplex P).f ▷ M) x = (1 : P.Ring) ⊗ₜ[P.Ring] kerTensorMul P M x := by
  induction x using TensorProduct.inductionOn with
  | tmul i m =>
    refine (ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _).trans ?_
    rw [kerTensorMul_tmul, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    rfl
  | add x y hx hy =>
    exact (map_add ((kerShortComplex P).f ▷ M).hom x y).trans ((congrArg₂ (· + ·) hx hy).trans
      ((TensorProduct.tmul_add _ _ _).symm.trans
        (congrArg ((1 : P.Ring) ⊗ₜ[P.Ring] ·) (map_add (kerTensorMul P M) x y).symm)))

/-- The complex `R ⊗[A] Q`, for a resolution `Q` of `R` over `A`.  An abbreviation, so that the
homology of a complex of modules exists for it. -/
abbrev selfTensorComplex (Q : ProjectiveResolution (ModuleCat.of P.Ring R)) :
    ChainComplex (ModuleCat.{u} P.Ring) ℕ :=
  ((tensorLeft (ModuleCat.of P.Ring R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex

/-- The connecting isomorphism on cycles, for any projective resolution `Q` of `R` over `A`: if
`1 ⊗ q` is a cycle of `R ⊗[A] Q` in degree one and `x` in `I ⊗[A] Q₀` is an element with
`kerTensorMul x = d q`, the class of `1 ⊗ q` goes to the image of `x` in `I ⊗[A] R`. -/
lemma torOneKerTensorIso_hom_class (Q : ProjectiveResolution (ModuleCat.of P.Ring R))
    (z : (selfTensorComplex P Q).cycles 1) (q : Q.complex.X 1)
    (hz : (selfTensorComplex P Q).iCycles 1 z = (1 : R) ⊗ₜ[P.Ring] q)
    (x : P.ker ⊗[P.Ring] Q.complex.X 0)
    (hx : kerTensorMul P (Q.complex.X 0) x = Q.complex.d 1 0 q) :
    (torOneKerTensorIso P).hom ((Q.isoLeftDerivedObj (tensorLeft (ModuleCat.of P.Ring R)) 1).inv
        ((selfTensorComplex P Q).homologyπ 1 z)) = (ModuleCat.of P.Ring P.ker ◁ Q.π.f 0) x := by
  let T := selfTensorComplex P Q
  have hz₀ : (T.d 1 0).hom (T.iCycles 1 z) = 0 :=
    ConcreteCategory.congr_hom (T.iCycles_d 1 0) z
  rw [← T.moduleCatHomologyClass_eq_homologyπ 2 1 0 (by simp) (by simp) ⟨T.iCycles 1 z, hz₀⟩ z rfl]
  refine torOneToTensor_isoLeftDerivedObj_inv_class (kerShortComplex_shortExact P) Q
    ⟨T.iCycles 1 z, hz₀⟩ ((1 : P.Ring) ⊗ₜ[P.Ring] q) ?_ x ?_
  · refine (ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _).trans (Eq.trans ?_ hz.symm)
    exact congrArg (· ⊗ₜ[P.Ring] q) (map_one (algebraMap P.Ring R))
  · exact (kerShortComplex_f_whiskerRight_apply P _ x).trans
      (congrArg ((1 : P.Ring) ⊗ₜ[P.Ring] ·) hx)

/-! ### The composite of the isomorphisms -/

variable [Module.Projective k P.Ring] [Module.Projective k R]

/-- The bar resolution of `R` over `A`, as a resolution of the `A`-module `R`. -/
def extensionBarResolutionOver : ProjectiveResolution (ModuleCat.of P.Ring R) where
  complex := (extensionBarResolutionRestrict P).complex
  projective := (extensionBarResolutionRestrict P).projective
  π := extensionBarAugmentation P
  quasiIso := instQuasiIsoExtensionBarAugmentation P

/-- The class of $1 \otimes (1 \otimes i \otimes 1)$ in the complex `R ⊗[A] Q`, for the bar
resolution `Q` of `R`. -/
def tensorExtensionBarClass (i : P.ker) :
    (selfTensorComplex P (extensionBarResolutionOver P)).homology 1 :=
  (selfTensorComplex P (extensionBarResolutionOver P)).moduleCatHomologyClass 2 1 0 (by simp)
    (by simp) ⟨tensorExtensionBarOne P i, d_tensorExtensionBarOne P i⟩

/-- The class `tensorExtensionBarClass P i` is the class of any element of the cycles over
$1 \otimes (1 \otimes i \otimes 1)$. -/
lemma tensorExtensionBarClass_eq_homologyπ (i : P.ker)
    (z : (selfTensorComplex P (extensionBarResolutionOver P)).cycles 1)
    (hz : (selfTensorComplex P (extensionBarResolutionOver P)).iCycles 1 z =
      tensorExtensionBarOne P i) :
    tensorExtensionBarClass P i =
      (selfTensorComplex P (extensionBarResolutionOver P)).homologyπ 1 z :=
  (selfTensorComplex P (extensionBarResolutionOver P)).moduleCatHomologyClass_eq_homologyπ 2 1 0
    (by simp) (by simp) _ z hz

/-- The comparison of `R ⊗[A] Q` with the tensored bar complex, in homology and backwards, sends the
class of $1 \otimes i \otimes 1$ to the class of $1 \otimes (1 \otimes i \otimes 1)$. -/
private lemma homologyMap_tensorBarComplexIso_inv_conormalHomologyClass (i : P.ker) :
    HomologicalComplex.homologyMap (tensorBarComplexIso P).inv 1
        ((((diagonalBaseChangeBarComplex P).sc 1).mapHomologyIso
          (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R)))).inv
            (conormalHomologyClass P i)) = tensorExtensionBarClass P i := by
  let e := ((diagonalBaseChangeBarComplex P).sc 1).mapHomologyIso
    (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R)))
  have h : e.inv (conormalHomologyClass P i) = HomologicalComplex.moduleCatHomologyClass _ 2 1 0
      (by simp) (by simp) (conormalCycleKerRestrict P i) := by
    have hi := (coe_conormalCycleKer P i).trans (coe_conormalCycleKerRestrict P i).symm
    have hc := HomologicalComplex.mapExactHomologyIso_restrictScalars_moduleCatHomologyClass
      (algebraMap P.Ring (R ⊗[k] R)) (diagonalBaseChangeBarComplex P) 2 1 0 (by simp) (by simp)
        (conormalCycleKerRestrict P i) (hi ▸ (conormalCycleKer P i).2)
    exact (congrArg e.inv.hom ((conormalHomologyClass_eq P i).trans
      ((congrArg _ (Subtype.ext hi)).trans hc.symm))).trans
        (ConcreteCategory.congr_hom e.hom_inv_id _)
  exact (congrArg (HomologicalComplex.homologyMap (tensorBarComplexIso P).inv 1).hom
    (h.trans (homologyMap_tensorBarComplexIso_class P i).symm)).trans
      (ConcreteCategory.congr_hom
        (HomologicalComplex.homologyMapIso (tensorBarComplexIso P) 1).hom_inv_id _)

/-- The bar resolution computes Tor in the same way as a resolution of `R` and as one of `R` over
`A ⊗[k] R`, restricted to `A`. -/
private lemma isoLeftDerivedObj_inv_extensionBarResolutionRestrict
    (y : (selfTensorComplex P (extensionBarResolutionOver P)).homology 1) :
    ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).map
        (extensionModuleRestrictIso P).hom (((extensionBarResolutionRestrict P).isoLeftDerivedObj
          (tensorLeft (ModuleCat.of P.Ring R)) 1).inv y) =
      ((extensionBarResolutionOver P).isoLeftDerivedObj
        (tensorLeft (ModuleCat.of P.Ring R)) 1).inv y := by
  let T := tensorLeft (ModuleCat.of P.Ring R)
  have h := ConcreteCategory.congr_hom (ProjectiveResolution.isoLeftDerivedObj_inv_naturality
    (extensionModuleRestrictIso P).hom (extensionBarResolutionRestrict P)
      (extensionBarResolutionOver P) (𝟙 _) ((Category.id_comp _).trans
        (extensionBarAugmentation_f_zero P)) T 1) y
  exact h.trans (congrArg ((extensionBarResolutionOver P).isoLeftDerivedObj T 1).inv.hom
    (congrArg (fun ψ ↦ ψ.hom y) ((T.mapHomologicalComplex _ ⋙
      HomologicalComplex.homologyFunctor _ _ 1).map_id (extensionBarResolutionRestrict P).complex)))

/-- The isomorphism $H^{-1}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_1(R, R)$ sends the class of
$1 \otimes i \otimes 1$ to the class of $1 \otimes (1 \otimes i \otimes 1)$ in the complex
`R ⊗[A] Q`, for the bar resolution `Q` of `R`. -/
lemma diagonalBaseChangeHomologyIsoTor_hom_class (i : P.ker) :
    (diagonalBaseChangeHomologyIsoTor P 1).hom
        ((diagonalBaseChangeHomologyIsoBarComplex P 1).inv (conormalHomologyClass P i)) =
      ((extensionBarResolutionOver P).isoLeftDerivedObj (tensorLeft (ModuleCat.of P.Ring R)) 1).inv
        (tensorExtensionBarClass P i) := by
  have h : (diagonalBaseChangeHomologyIsoBarComplex P 1).hom
      ((diagonalBaseChangeHomologyIsoBarComplex P 1).inv (conormalHomologyClass P i)) =
        conormalHomologyClass P i :=
    ConcreteCategory.congr_hom (diagonalBaseChangeHomologyIsoBarComplex P 1).inv_hom_id _
  let f := ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).map
    (extensionModuleRestrictIso P).hom
  let g := ((extensionBarResolutionRestrict P).isoLeftDerivedObj
    (tensorLeft (ModuleCat.of P.Ring R)) 1).inv
  let e := ((diagonalBaseChangeBarComplex P).sc 1).mapHomologyIso
    (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R)))
  have h' := (diagonalBaseChangeHomologyIsoTor_hom P 1).trans
    (congrArg (_ ≫ · ≫ _) (ProjectiveResolution.mapHomologyIsoLeftDerivedObj_hom _ _ _))
  refine (ConcreteCategory.congr_hom h' _).trans ?_
  exact (congrArg (fun w ↦ f (g (HomologicalComplex.homologyMap (tensorBarComplexIso P).inv 1
    (e.inv w)))) h).trans ((congrArg (fun w ↦ f (g w))
      (homologyMap_tensorBarComplexIso_inv_conormalHomologyClass P i)).trans
        (isoLeftDerivedObj_inv_extensionBarResolutionRestrict P _))

/-- For a presentation `A → R` with `A` and `R` projective over `k`, the augmentation of the bar
resolution of `R` over `A` sends the element `extensionBarZero P` of degree zero to `1`. -/
lemma extensionBarResolutionOver_π_f_zero_extensionBarZero :
    (extensionBarResolutionOver P).π.f 0 (extensionBarZero P) = (1 : R) := by
  let x : (extensionBarResolutionRestrict P).complex.X 0 := extensionBarZero P
  have h₁ : (extensionBarAugmentation P).f 0 x =
      (extensionModuleRestrictIso P).hom ((extensionBarResolutionRestrict P).π.f 0 x) :=
    ConcreteCategory.congr_hom (extensionBarAugmentation_f_zero P) x
  have h₂ : (extensionBarResolutionRestrict P).π.f 0 x = extensionModuleRestrictOne P :=
    extensionBarResolutionRestrict_π_f_zero_extensionBarZero P
  rw [h₂] at h₁
  exact h₁.trans (extensionModuleRestrictIso_hom_extensionModuleRestrictOne P)

/-- The composite
$H^{-1}(\mathcal T_{R/A}) \cong \operatorname{Tor}^A_1(R, R) \cong I \otimes_A R \cong I / I^2$ is
the isomorphism `diagonalBaseChangeHomologyNegOneIso` of `R ⊗[k] R`-modules, which sends the class
of $1 \otimes i \otimes 1$ to the class of `i`. -/
theorem kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-1)).obj
      (diagonalBaseChange P)) :
    (show P.Cotangent from (kerTensorCotangentIso P).hom ((torOneKerTensorIso P).hom
      ((diagonalBaseChangeHomologyIsoTor P 1).hom x))) =
        (diagonalBaseChangeHomologyNegOneIso P).hom x := by
  obtain ⟨i, hi⟩ := Algebra.Extension.Cotangent.mk_surjective
    (show P.Cotangent from (diagonalBaseChangeHomologyNegOneIso P).hom x)
  have hx : x = (diagonalBaseChangeHomologyIsoBarComplex P 1).inv (conormalHomologyClass P i) := by
    refine (ConcreteCategory.congr_hom
      (diagonalBaseChangeHomologyNegOneIso P).hom_inv_id x).symm.trans
        ((congrArg (diagonalBaseChangeHomologyNegOneIso P).inv.hom hi.symm).trans ?_)
    refine (ConcreteCategory.congr_hom (diagonalBaseChangeHomologyNegOneIso_inv P) _).trans ?_
    exact congrArg (diagonalBaseChangeHomologyIsoBarComplex P 1).inv.hom
      (cotangentToHomology_mk P i)
  let Q := extensionBarResolutionOver P
  let T := selfTensorComplex P Q
  let z : T.cycles 1 := T.cyclesMk (tensorExtensionBarOne P i) 0 (by simp)
    (d_tensorExtensionBarOne P i)
  have hz : T.iCycles 1 z = tensorExtensionBarOne P i := T.i_cyclesMk _ _ _ _
  have h₁ : (torOneKerTensorIso P).hom ((diagonalBaseChangeHomologyIsoTor P 1).hom x) =
      i ⊗ₜ[P.Ring] (1 : R) := by
    refine (congrArg (torOneKerTensorIso P).hom.hom ((congrArg
      (diagonalBaseChangeHomologyIsoTor P 1).hom.hom hx).trans
        ((diagonalBaseChangeHomologyIsoTor_hom_class P i).trans
          (congrArg (Q.isoLeftDerivedObj (tensorLeft (ModuleCat.of P.Ring R)) 1).inv.hom
            (tensorExtensionBarClass_eq_homologyπ P i z hz))))).trans ?_
    refine (torOneKerTensorIso_hom_class P Q z (extensionBarOne P i) hz
      (i ⊗ₜ[P.Ring] (show Q.complex.X 0 from extensionBarZero P))
        (extensionBarResolutionRestrict_d_extensionBarOne P i).symm).trans ?_
    exact congrArg (i ⊗ₜ[P.Ring] ·) (extensionBarResolutionOver_π_f_zero_extensionBarZero P)
  exact (congrArg (kerTensorCotangentIso P).hom.hom h₁).trans ((one_smul R _).trans hi)

/-- The composite of the three isomorphisms is linear over `R ⊗[k] R`, for the diagonal action on
`I / I ^ 2`. -/
lemma kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor_smul (w : R ⊗[k] R)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-1)).obj
      (diagonalBaseChange P)) :
    (show P.Cotangent from (kerTensorCotangentIso P).hom ((torOneKerTensorIso P).hom
      ((diagonalBaseChangeHomologyIsoTor P 1).hom (w • x)))) =
        Algebra.TensorProduct.lmul' k (S := R) w • (show P.Cotangent from
          (kerTensorCotangentIso P).hom ((torOneKerTensorIso P).hom
            ((diagonalBaseChangeHomologyIsoTor P 1).hom x))) :=
  (kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor P (w • x)).trans
    (((diagonalBaseChangeHomologyNegOneIso P).hom.hom.map_smul w x).trans
      (congrArg (Algebra.TensorProduct.lmul' k (S := R) w • ·)
        (kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor P x).symm))

/-- The composite of the three isomorphisms sends the class of a cycle $1 \otimes i \otimes 1$ of
the bar complex to the class of `i`. -/
lemma kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor_class (i : P.ker)
    (z : (diagonalBaseChangeBarComplex P).cycles 1)
    (hz : (diagonalBaseChangeBarComplex P).iCycles 1 z = conormalCycle P i) :
    (show P.Cotangent from (kerTensorCotangentIso P).hom ((torOneKerTensorIso P).hom
      ((diagonalBaseChangeHomologyIsoTor P 1).hom
        ((DerivedCategory.homologyFunctor _ (-1)).map (diagonalBaseChangeIsoExtend P).inv
          ((DerivedCategory.homologyExtendIso (diagonalBaseChangeBarComplex P) 1).inv
            ((diagonalBaseChangeBarComplex P).homologyπ 1 z)))))) =
      Algebra.Extension.Cotangent.mk i := by
  have h₁ : (diagonalBaseChangeBarComplex P).homologyπ 1 z =
      cotangentToHomology P (Algebra.Extension.Cotangent.mk i) :=
    ((diagonalBaseChangeBarComplex P).moduleCatHomologyClass_eq_homologyπ 2 1 0 (by simp) (by simp)
      (conormalCycleKer P i) z (hz.trans (coe_conormalCycleKer P i).symm)).symm.trans
        ((conormalHomologyClass_eq P i).symm.trans (cotangentToHomology_mk P i).symm)
  refine (kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor P _).trans ?_
  refine (congrArg (diagonalBaseChangeHomologyNegOneIso P).hom.hom ((ConcreteCategory.congr_hom
    (homologyExtendIso_inv_comp_map_diagonalBaseChangeIsoExtend P 1) _).trans
      (congrArg (diagonalBaseChangeHomologyIsoBarComplex P 1).inv.hom h₁))).trans ?_
  refine (congrArg (diagonalBaseChangeHomologyNegOneIso P).hom.hom (ConcreteCategory.congr_hom
    (diagonalBaseChangeHomologyNegOneIso_inv P) _).symm).trans ?_
  exact ConcreteCategory.congr_hom (diagonalBaseChangeHomologyNegOneIso P).inv_hom_id _

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The class of the cycle `w • (1 ⊗ i ⊗ 1)`, for `w` in `R ⊗[k] R`. -/
lemma homologyπ_eq_smul_conormalHomologyClass (w : R ⊗[k] R) (i : P.ker)
    (z : (diagonalBaseChangeBarComplex P).cycles 1)
    (hz : (diagonalBaseChangeBarComplex P).iCycles 1 z = w • conormalCycle P i) :
    (diagonalBaseChangeBarComplex P).homologyπ 1 z = w • conormalHomologyClass P i :=
  ((diagonalBaseChangeBarComplex P).moduleCatHomologyClass_eq_homologyπ 2 1 0 (by simp) (by simp)
    (w • conormalCycleKer P i) z
      (hz.trans (congrArg (w • ·) (coe_conormalCycleKer P i).symm))).symm.trans
        ((map_smul _ w (conormalCycleKer P i)).trans
          (congrArg (w • ·) (conormalHomologyClass_eq P i).symm))

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- **Remark 4.3** (`rmk:bar_notation`), the two actions in degree minus one: for `i` in `I` and `a`
in `A`, the cycles $\bar a \otimes i \otimes 1$, $1 \otimes a i \otimes 1$ and
$1 \otimes i \otimes \bar a$ of the bar complex of $\mathcal T_{R/A}$ have the same class.

Source statement: "For $a\in A$, the bar differentials identify the classes of
$\overline{a}\otimes i\otimes1$, $1\otimes ai\otimes1$, and $1\otimes i\otimes\overline{a}$ where
$\overline{a}$ denotes the image of $a$ in $R$." -/
@[paper Lan26l "rmk:bar_notation" "(the two actions in degree minus one)"]
theorem homologyπ_eq_of_iCycles_eq (a : P.Ring) (i : P.ker)
    (z₁ z₂ z₃ : (diagonalBaseChangeBarComplex P).cycles 1)
    (h₁ : (diagonalBaseChangeBarComplex P).iCycles 1 z₁ =
      (algebraMap P.Ring R a ⊗ₜ[k] (1 : R)) • conormalCycle P i)
    (h₂ : (diagonalBaseChangeBarComplex P).iCycles 1 z₂ = conormalCycle P (a * i))
    (h₃ : (diagonalBaseChangeBarComplex P).iCycles 1 z₃ =
      ((1 : R) ⊗ₜ[k] algebraMap P.Ring R a) • conormalCycle P i) :
    (diagonalBaseChangeBarComplex P).homologyπ 1 z₁ =
        (diagonalBaseChangeBarComplex P).homologyπ 1 z₂ ∧
      (diagonalBaseChangeBarComplex P).homologyπ 1 z₂ =
        (diagonalBaseChangeBarComplex P).homologyπ 1 z₃ := by
  have h : (diagonalBaseChangeBarComplex P).homologyπ 1 z₂ = conormalHomologyClass P (a • i) :=
    ((diagonalBaseChangeBarComplex P).moduleCatHomologyClass_eq_homologyπ 2 1 0 (by simp) (by simp)
      (conormalCycleKer P (a • i)) z₂ (h₂.trans (coe_conormalCycleKer P (a • i)).symm)).symm.trans
        (conormalHomologyClass_eq P (a • i)).symm
  exact ⟨(homologyπ_eq_smul_conormalHomologyClass P _ i z₁ h₁).trans
      ((conormalHomologyClass_smul_left P a i).symm.trans h.symm),
    h.trans ((conormalHomologyClass_smul_right P a i).trans
      (homologyπ_eq_smul_conormalHomologyClass P _ i z₃ h₃).symm)⟩

end Single

/-! ### Squares -/

section Square

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] {P : Algebra.Extension.{u} k S} {P' : Algebra.Extension.{u} k R} (g : P.Hom P')

/-- The map of the kernels of `A → S` and `A' → R` induced by a morphism of extensions. -/
def kerSquareMap : P.ker →+ P'.ker where
  toFun i := ⟨g.toAlgHom i, RingHom.mem_ker.2 (algebraMap_toAlgHom_eq_zero_of_mem_ker g i)⟩
  map_zero' := Subtype.ext (map_zero g.toAlgHom)
  map_add' i j := Subtype.ext (map_add g.toAlgHom (i : P.Ring) j)

/-- For a morphism `g` of presentations from `A → S` to `A' → R`, the induced map between the
kernels is the restriction of `A → A'`. -/
lemma coe_kerSquareMap (i : P.ker) : (kerSquareMap g i : P'.Ring) = g.toAlgHom i :=
  rfl

/-- For a morphism of presentations from `A → S` to `A' → R`, the homomorphism `S → R` is semilinear
over `A → A'`. -/
lemma algebraMap_smul_eq (a : P.Ring) (s : S) :
    algebraMap S R (a • s) = g.toRingHom a • algebraMap S R s := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  exact congrArg (· * _) (g.algebraMap_toRingHom a).symm

/-- For a morphism of extensions `A → A'` over `S → R` with kernels `I` and `I'`, and an additive
map `φ : M → M'` which is linear over `A → A'`, the map `I ⊗[A] M → I' ⊗[A'] M'`, `i ⊗ m ↦ i ⊗ φ m`.
-/
def kerTensorMap {M : ModuleCat.{u} P.Ring} {M' : ModuleCat.{u} P'.Ring}
    (φ : M ⟶ (restrictScalars.{u, u, u} g.toRingHom).obj M') :
    P.ker ⊗[P.Ring] M →+ P'.ker ⊗[P'.Ring] M' :=
  TensorProduct.liftAddHom
    { toFun i := ((TensorProduct.mk P'.Ring P'.ker M' (kerSquareMap g i)).toAddMonoidHom).comp
        φ.hom.toAddMonoidHom
      map_zero' := by
        ext m
        exact (congrArg (· ⊗ₜ _) (map_zero _)).trans (TensorProduct.zero_tmul _ _)
      map_add' i j := by
        ext m
        exact (congrArg (· ⊗ₜ _) (map_add _ _ _)).trans (TensorProduct.add_tmul _ _ _) }
    fun a i m ↦ by
      have h₁ : kerSquareMap g (a • i) = g.toRingHom a • kerSquareMap g i :=
        Subtype.ext (map_mul g.toAlgHom a (i : P.Ring))
      have h₂ : (show M' from φ (a • m)) = g.toRingHom a • (show M' from φ m) := φ.hom.map_smul a m
      exact (congrArg (· ⊗ₜ[P'.Ring] (show M' from φ m)) h₁).trans
        ((TensorProduct.smul_tmul _ _ _).trans (congrArg (kerSquareMap g i ⊗ₜ[P'.Ring] ·) h₂.symm))

/-- For a morphism `g` of presentations with kernels `I` and `I'` and a homomorphism `φ : M → M'`
that is semilinear over `A → A'`, the induced map `I ⊗[A] M → I' ⊗[A'] M'` sends `i ⊗ m` to
`g i ⊗ φ m`. -/
lemma kerTensorMap_tmul {M : ModuleCat.{u} P.Ring} {M' : ModuleCat.{u} P'.Ring}
    (φ : M ⟶ (restrictScalars.{u, u, u} g.toRingHom).obj M') (i : P.ker) (m : M) :
    kerTensorMap g φ (i ⊗ₜ[P.Ring] m) = kerSquareMap g i ⊗ₜ[P'.Ring] (show M' from φ m) :=
  rfl

/-- The homomorphism `S → R`, linear over `A → A'`. -/
def ringSquareHom : ModuleCat.of P.Ring S ⟶
    (restrictScalars.{u, u, u} g.toRingHom).obj (ModuleCat.of P'.Ring R) :=
  ModuleCat.ofHom (Y := (restrictScalars.{u, u, u} g.toRingHom).obj (ModuleCat.of P'.Ring R))
    { toFun := algebraMap S R
      map_add' := map_add _
      map_smul' := algebraMap_smul_eq g }

/-- The multiplications `I ⊗[A] M → M` and `I' ⊗[A'] M' → M'` are compatible with the maps induced
by a morphism of presentations and a homomorphism `M → M'` that is semilinear over `A → A'`. -/
lemma kerTensorMul_kerTensorMap {M : ModuleCat.{u} P.Ring} {M' : ModuleCat.{u} P'.Ring}
    (φ : M ⟶ (restrictScalars.{u, u, u} g.toRingHom).obj M') (x : P.ker ⊗[P.Ring] M) :
    kerTensorMul P' M' (kerTensorMap g φ x) = (show M' from φ (kerTensorMul P M x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul i m => exact (φ.hom.map_smul (i : P.Ring) m).symm
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (map_add φ.hom _ _).symm

/-- The map $I \otimes_A S \to I' \otimes_{A'} R$, $i \otimes s \mapsto i \otimes \bar s$. -/
def kerTensorSquareMap : P.ker ⊗[P.Ring] S →+ P'.ker ⊗[P'.Ring] R :=
  kerTensorMap g (ringSquareHom g)

/-- For a morphism `g` of presentations from `A → S` to `A' → R` with kernels `I` and `I'`, the
induced map `I ⊗[A] S → I' ⊗[A'] R` sends `i ⊗ s` to the tensor product of `g i` and the image of
`s`. -/
lemma kerTensorSquareMap_tmul (i : P.ker) (s : S) :
    kerTensorSquareMap g (i ⊗ₜ[P.Ring] s) = kerSquareMap g i ⊗ₜ[P'.Ring] algebraMap S R s :=
  rfl

/-- The map $\operatorname{Tor}^A_1(S, S) \to \operatorname{Tor}^{A'}_1(R, R)$ induced by a morphism
of extensions `A → A'` over `S → R`: the map $I \otimes_A S \to I' \otimes_{A'} R$ through the
connecting isomorphisms.  It is the map induced by any morphism of projective resolutions
(`torOneSquareMap_class`). -/
def torOneSquareMap :
    ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring S)).obj (ModuleCat.of P.Ring S) →+
      ((Tor (ModuleCat.{u} P'.Ring) 1).obj (ModuleCat.of P'.Ring R)).obj (ModuleCat.of P'.Ring R) :=
  ((torOneKerTensorIso P').inv.hom.toAddMonoidHom.comp (kerTensorSquareMap g)).comp
    (torOneKerTensorIso P).hom.hom.toAddMonoidHom

/-- The isomorphism between `Tor₁` over `A` of `R` with itself and `I ⊗[A] R` is natural in the
presentation: it is compatible with the maps induced by a morphism of presentations from `A → S` to
`A' → R`. -/
lemma torOneKerTensorIso_torOneSquareMap (y : ((Tor (ModuleCat.{u} P.Ring) 1).obj
    (ModuleCat.of P.Ring S)).obj (ModuleCat.of P.Ring S)) :
    (torOneKerTensorIso P').hom (torOneSquareMap g y) =
      kerTensorSquareMap g ((torOneKerTensorIso P).hom y) :=
  ConcreteCategory.congr_hom (torOneKerTensorIso P').inv_hom_id _

/-- The isomorphism `I ⊗[A] R ≅ I / I ^ 2` is natural in the presentation: it is compatible with the
maps induced by a morphism of presentations from `A → S` to `A' → R`. -/
lemma kerTensorCotangentIso_kerTensorSquareMap (x : P.ker ⊗[P.Ring] S) :
    (show P'.Cotangent from (kerTensorCotangentIso P').hom (kerTensorSquareMap g x)) =
      Algebra.Extension.Cotangent.map g (kerTensorCotangentIso P |>.hom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul i s =>
    refine Eq.trans ?_ ((Algebra.Extension.Cotangent.map g).map_smul s
      (Algebra.Extension.Cotangent.mk i)).symm
    rw [Algebra.Extension.Cotangent.map_mk]
    exact algebraMap_smul R s (Algebra.Extension.Cotangent.mk (kerSquareMap g i))
  | add x y hx hy =>
    rw [map_add]
    refine (map_add (kerTensorCotangentIso P').hom.hom _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans ?_)
    exact (map_add (Algebra.Extension.Cotangent.map g) _ _).symm.trans (congrArg
      (Algebra.Extension.Cotangent.map g) (map_add (kerTensorCotangentIso P).hom.hom x y).symm)

/-- **The map on Tor is induced by any morphism of resolutions.**  Let `Q` be a projective
resolution of `S` over `A` and `Q'` one of `R` over `A'`, and let `φ : Q → Q'` be a morphism of
complexes, linear over `A → A'`, over `S → R`.  The map $\operatorname{Tor}^A_1(S, S) \to
\operatorname{Tor}^{A'}_1(R, R)$ sends the class of a cycle `1 ⊗ q` of `S ⊗[A] Q` to the class of
`1 ⊗ φ q`. -/
theorem torOneSquareMap_class (Q : ProjectiveResolution (ModuleCat.of P.Ring S))
    (Q' : ProjectiveResolution (ModuleCat.of P'.Ring R))
    (φ : Q.complex ⟶
      ((restrictScalars.{u, u, u} g.toRingHom).mapHomologicalComplex _).obj Q'.complex)
    (hφ : ∀ q : Q.complex.X 0, (show R from Q'.π.f 0 (φ.f 0 q)) =
      algebraMap S R (show S from Q.π.f 0 q))
    (z : (selfTensorComplex P Q).cycles 1) (z' : (selfTensorComplex P' Q').cycles 1)
    (q : Q.complex.X 1) (hz : (selfTensorComplex P Q).iCycles 1 z = (1 : S) ⊗ₜ[P.Ring] q)
    (hz' : (selfTensorComplex P' Q').iCycles 1 z' =
      (1 : R) ⊗ₜ[P'.Ring] (show Q'.complex.X 1 from φ.f 1 q)) :
    torOneSquareMap g ((Q.isoLeftDerivedObj (tensorLeft (ModuleCat.of P.Ring S)) 1).inv
        ((selfTensorComplex P Q).homologyπ 1 z)) =
      (Q'.isoLeftDerivedObj (tensorLeft (ModuleCat.of P'.Ring R)) 1).inv
        ((selfTensorComplex P' Q').homologyπ 1 z') := by
  have hd : (1 : S) ⊗ₜ[P.Ring] Q.complex.d 1 0 q =
      (0 : (ModuleCat.of P.Ring S ⊗ Q.complex.X 0 : ModuleCat.{u} P.Ring)) :=
    (congrArg ((selfTensorComplex P Q).d 1 0).hom hz).symm.trans
      (ConcreteCategory.congr_hom ((selfTensorComplex P Q).iCycles_d 1 0) z)
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (exact_and_epi_whiskerRight (kerShortComplex_shortExact P) (Q.complex.X 0)).1
      ((1 : P.Ring) ⊗ₜ[P.Ring] Q.complex.d 1 0 q)
        ((congrArg (fun s : S ↦ s ⊗ₜ[P.Ring] Q.complex.d 1 0 q)
          (map_one (algebraMap P.Ring S))).trans hd)
  have hx₁ : kerTensorMul P (Q.complex.X 0) x = Q.complex.d 1 0 q :=
    (TensorProduct.lid P.Ring (Q.complex.X 0)).symm.injective
      ((kerShortComplex_f_whiskerRight_apply P _ x).symm.trans hx)
  have hx₂ : kerTensorMul P' (Q'.complex.X 0) (kerTensorMap g (φ.f 0) x) =
      Q'.complex.d 1 0 (show Q'.complex.X 1 from φ.f 1 q) :=
    (kerTensorMul_kerTensorMap g (φ.f 0) x).trans ((congrArg (φ.f 0).hom hx₁).trans
      (ConcreteCategory.congr_hom (φ.comm 1 0) q).symm)
  have h₁ := torOneKerTensorIso_hom_class P Q z q hz x hx₁
  have h₂ := torOneKerTensorIso_hom_class P' Q' z' _ hz' _ hx₂
  refine (ConcreteCategory.isIso_iff_bijective (torOneKerTensorIso P').hom).1 inferInstance |>.1 ?_
  refine (torOneKerTensorIso_torOneSquareMap g _).trans ((congrArg (kerTensorSquareMap g) h₁).trans
    (Eq.trans ?_ h₂.symm))
  clear hx hx₁ hx₂ h₁ h₂
  induction x using TensorProduct.inductionOn with
  | tmul i m => exact congrArg (kerSquareMap g i ⊗ₜ[P'.Ring] ·) (hφ m).symm
  | add x y hx hy =>
    refine (congrArg (kerTensorSquareMap g) (map_add (ModuleCat.of P.Ring P.ker ◁ Q.π.f 0).hom x
      y)).trans ((map_add (kerTensorSquareMap g) _ _).trans ((congrArg₂ (· + ·) hx hy).trans ?_))
    exact (map_add (ModuleCat.of P'.Ring P'.ker ◁ Q'.π.f 0).hom _ _).symm.trans
      (congrArg (ModuleCat.of P'.Ring P'.ker ◁ Q'.π.f 0).hom
        (map_add (kerTensorMap g (φ.f 0)) x y).symm)

variable [IsScalarTower k S R] [Module.Projective k P.Ring] [Module.Projective k P'.Ring]
  [Module.Projective k S] [Module.Projective k R]

/-- **Remark 4.3** (`rmk:bar_notation`), naturality in degree minus one: let `A → S` and `A' → R` be
surjections with kernels `I` and `I'`, and let `A → A'` be a homomorphism over `S → R`.  The
isomorphism $H^{-1}(\mathcal T_{S/A}) \cong \operatorname{Tor}^A_1(S, S)$ commutes with the maps to
$H^{-1}(\mathcal T_{R/A'})$, given by the bar complexes, and to $\operatorname{Tor}^{A'}_1(R, R)$.

Source statement: "this yields $H^{-1}(\mathcal{T}_{R/A}) \cong\operatorname{Tor}^A_1(R,R) \cong
I\otimes_A R \cong I/I^2$.  The identifications in degree minus one are initially of $A$-modules,
and are natural for morphisms of surjections."

The other two squares, for $\operatorname{Tor}^A_1(S, S) \cong I \otimes_A S$ and
$I \otimes_A S \cong I / I^2$, are `torOneKerTensorIso_torOneSquareMap` and
`kerTensorCotangentIso_kerTensorSquareMap`; the map on Tor is the one induced by any morphism of
projective resolutions over `S → R` (`torOneSquareMap_class`), and the composite of the three
isomorphisms is `diagonalBaseChangeHomologyNegOneIso`
(`kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor`).  Here `k` is a commutative ring over
which the four algebras are projective, for example a field. -/
@[paper Lan26l "rmk:bar_notation" "(naturality for squares)"]
theorem homologyIsoTor_diagonalBaseChangeSquareMap
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} (S ⊗[k] S)) (-1)).obj
      (diagonalBaseChange P)) :
    (diagonalBaseChangeHomologyIsoTor P' 1).hom
        (((tensorRestrict k S R).mapDerivedCategoryHomologyIso (-1)).hom.app _
          ((DerivedCategory.homologyFunctor _ (-1)).map (diagonalBaseChangeSquareMap g) x)) =
      torOneSquareMap g ((diagonalBaseChangeHomologyIsoTor P 1).hom x) := by
  refine (ConcreteCategory.isIso_iff_bijective (torOneKerTensorIso P').hom).1 inferInstance |>.1 ?_
  refine (ConcreteCategory.isIso_iff_bijective
    (kerTensorCotangentIso P').hom).1 inferInstance |>.1 ?_
  refine (kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor P' _).trans ?_
  refine (ConcreteCategory.congr_hom (homologyFunctor_map_diagonalBaseChangeSquareMap_negOne g)
    x).trans ?_
  refine Eq.trans ?_ ((congrArg (kerTensorCotangentIso P').hom.hom
    (torOneKerTensorIso_torOneSquareMap g _)).trans
      (kerTensorCotangentIso_kerTensorSquareMap g _)).symm
  exact (conormalSquareMap_apply g _).trans (congrArg (Algebra.Extension.Cotangent.map g)
    (kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor P x).symm)

/-! ### The bar complexes on pure tensors -/

omit [IsScalarTower k S R] [Module.Projective k P.Ring] [Module.Projective k P'.Ring]
  [Module.Projective k S] [Module.Projective k R] [Algebra S R] in
/-- The map between the terms of the two-sided bar resolutions of `A` and `B` given by a
homomorphism `h : A → B` is $a_0 \otimes \dots \otimes a_n \mapsto h(a_0) \otimes \dots \otimes
h(a_n)$. -/
lemma diagonalBarObjMap_barTermEquiv_symm {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (h : A →ₐ[k] B) (n : ℕ) (v : Fin (n + 1) → A) :
    diagonalBarObjMap h n ((barTermEquiv k A n).symm (PiTensorProduct.tprod k v)) =
      (barTermEquiv k B n).symm (PiTensorProduct.tprod k (h ∘ v)) := by
  induction n with
  | zero =>
    obtain ⟨a, rfl⟩ : ∃ a, v = ![a] := ⟨v 0, funext fun i ↦ by fin_cases i; rfl⟩
    have h' : h ∘ ![a] = ![h a] := funext fun i ↦ by fin_cases i; rfl
    rw [h']
    exact (congrArg (diagonalBarObjMap h 0).hom (barTermEquiv_symm_tprod_singleton a)).trans
      ((diagonalModuleMap_apply h _).trans (barTermEquiv_symm_tprod_singleton (h a)).symm)
  | succ n ih =>
    obtain ⟨a, w, rfl⟩ : ∃ a w, v = Fin.cons a w := ⟨_, _, (Fin.cons_self_tail v).symm⟩
    have h' : h ∘ (Fin.cons a w : Fin (n + 2) → A) = Fin.cons (h a) (h ∘ w) :=
      Fin.comp_cons h a w
    rw [h']
    refine (congrArg (diagonalBarObjMap h (n + 1)).hom (barTermEquiv_symm_cons k A n a w)).trans ?_
    refine (barResolutionObjMap_succ_mk _ _ h.toRingHom (Algebra.TensorProduct.map h h).toRingHom
      (map_comp_includeRight h) (diagonalModuleMap h) n (a ⊗ₜ[k] 1) _).trans
        (Eq.trans ?_ (barTermEquiv_symm_cons k B n (h a) (h ∘ w)).symm)
    have h₁ : (Algebra.TensorProduct.map h h).toRingHom (a ⊗ₜ[k] 1) = h a ⊗ₜ[k] 1 :=
      congrArg (h a ⊗ₜ[k] ·) (map_one h)
    rw [h₁]
    exact congrArg (ExtendScalars.mk _ (h a ⊗ₜ[k] 1)) (ih w)

omit [Module.Projective k S] [Module.Projective k R] in
/-- The morphism of tensored bar complexes induced by a square is
$s \otimes v \otimes s' \mapsto \bar s \otimes g(v) \otimes \bar s'$: it sends the image of a tensor
$a_0 \otimes \dots \otimes a_{n + 1}$ to that of $g(a_0) \otimes \dots \otimes g(a_{n + 1})$. -/
lemma diagonalBaseChangeBarComplexSquareMap_f_barTermEquiv_symm (n : ℕ)
    (v : Fin (n + 2) → P.Ring) :
    (diagonalBaseChangeBarComplexSquareMap g).f n (ExtendScalars.mk (extensionTensorMap P) 1
        ((barTermEquiv k P.Ring (n + 1)).symm (PiTensorProduct.tprod k v))) =
      ExtendScalars.mk (extensionTensorMap P') 1
        ((barTermEquiv k P'.Ring (n + 1)).symm (PiTensorProduct.tprod k (g.toAlgHom ∘ v))) :=
  (extendScalarsSquareMap_mk _ _ _ _ (map_comp_extensionTensorMap g) _ 1 _).trans
    (congrArg₂ (fun t y ↦ ExtendScalars.mk (extensionTensorMap P') t y) (map_one _)
      (diagonalBarObjMap_barTermEquiv_symm g.toAlgHom (n + 1) v))

end Square

end DCAG.CompleteIntersection
