/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTwistTensorPow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf

/-!
# The tensor powers of the hyperplane sheaf are the twists: `𝒪(1)^{⊗ d} ≅ 𝒪(d)`

On projective `n`-space over a scheme `S` let `𝒪(d)` be the pullback of the twisting sheaf of `ℙⁿ_ℤ
= Proj ℤ[T₀, …, Tₙ]`. Then

`𝒪(1)^{⊗ d} ≅ 𝒪(d)` for every integer `d`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistTensorPow.twistOver`: The twist `𝒪(d)` on `ℙⁿ_S`: the pullback
  along `ℙⁿ_S ⟶ ℙⁿ_ℤ` of the twisting sheaf of the integral model.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPow.twistOverMulIso`: The multiplication isomorphism `𝒪(a)
  ⊗ 𝒪(b) ≅ 𝒪(a + b)` on `ℙⁿ_S`, for all integers `a` and `b`.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPow.tensorPowModuleProjectiveTwistIso`: `𝒪(1)^{⊗ d} ≅ 𝒪(d)`
  on projective `n`-space over an arbitrary base scheme, for every integer `d`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistTensorPow.isIso_twistMultiplicationMap_integralModel`: The
  multiplication map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)` on `ℙⁿ_ℤ` is an isomorphism for all integers `a` and
  `b`.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPow.isoUnitModuleOfTensorSelfIso`: An invertible
  `𝒪_X`-module isomorphic to its own tensor square is isomorphic to the structure sheaf.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPow.isoOfTensorUnitIso`: A tensor inverse on a scheme is
  unique up to isomorphism: if `A ⊗ B ≅ 𝒪_X` and `A' ⊗ B ≅ 𝒪_X` with `A`, `A'` and `B` invertible,
  then `A ≅ A'`.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPow.twistZeroIsoUnit`: An isomorphism `𝒪(0) ≅ 𝒪` on `ℙⁿ_S`.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPow.twistOverNegIsoUnit`: `𝒪(d) ⊗ 𝒪(-d) ≅ 𝒪` on `ℙⁿ_S`: the
  twist in the opposite degree is a tensor inverse.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleProjectiveImmersion DCAG.RelativeVeryAmple
open DCAG.AlgebraicGeometry.ProjInvertibleLocus

universe u

namespace DCAG.AlgebraicGeometry.ProjTwistTensorPow

/-! ### Two facts about invertible modules on an arbitrary scheme -/

/-- An invertible `𝒪_X`-module isomorphic to its own tensor square is isomorphic to the structure
sheaf. -/
def isoUnitModuleOfTensorSelfIso (X : Scheme.{u}) (M : X.Modules) [IsInvertibleModule X M]
    (m : tensorModules X M M ≅ M) : M ≅ unitModule X :=
  letI hM : DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) M := stacksIsInvertible X M
  letI O := X.presheaf
  letI hO := DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X
  let A : DCAG.SheafOfModules.InvertibleModules O hO := ⟨M, hM⟩
  let Ainv := DCAG.SheafOfModules.picardInvObj O hO A
  let i : DCAG.SheafOfModules.picardTensorObj O hO A Ainv ≅
      DCAG.SheafOfModules.picardUnitObj O hO :=
    DCAG.SheafOfModules.picardTensorComm O hO A Ainv ≪≫
      DCAG.SheafOfModules.picardInvTensorIso O hO A
  let m' : DCAG.SheafOfModules.picardTensorObj O hO A A ≅ A := ObjectProperty.isoMk _ m
  let e : DCAG.SheafOfModules.picardUnitObj O hO ≅ A :=
    i.symm ≪≫
      DCAG.SheafOfModules.picardTensorIso O hO m'.symm (Iso.refl Ainv) ≪≫
      DCAG.SheafOfModules.picardTensorAssoc O hO A A Ainv ≪≫
      DCAG.SheafOfModules.picardTensorIso O hO (Iso.refl A) i ≪≫
      DCAG.SheafOfModules.picardTensorUnitIso O hO A
  ((ObjectProperty.ι _).mapIso e).symm

/-- A tensor inverse on a scheme is unique up to isomorphism: if `A ⊗ B ≅ 𝒪_X` and `A' ⊗ B ≅ 𝒪_X`
with `A`, `A'` and `B` invertible, then `A ≅ A'`. -/
def isoOfTensorUnitIso (X : Scheme.{u}) (A A' B : X.Modules) [IsInvertibleModule X A]
    [IsInvertibleModule X A'] [IsInvertibleModule X B]
    (e : tensorModules X A B ≅ unitModule X) (e' : tensorModules X A' B ≅ unitModule X) :
    A ≅ A' :=
  letI O := X.presheaf
  letI hO := DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X
  let a : DCAG.SheafOfModules.InvertibleModules O hO := ⟨A, stacksIsInvertible X A⟩
  let a' : DCAG.SheafOfModules.InvertibleModules O hO := ⟨A', stacksIsInvertible X A'⟩
  let b : DCAG.SheafOfModules.InvertibleModules O hO := ⟨B, stacksIsInvertible X B⟩
  (ObjectProperty.ι _).mapIso
    (DCAG.SheafOfModules.tensorInverseUniqueIso O hO (X := a) (Y := a') (L := b)
      (ObjectProperty.isoMk _ e) (ObjectProperty.isoMk _ e'))

/-! ### The twists on projective space over a base -/

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ) (S : Scheme.{u})

/-- The twist `𝒪(d)` on `ℙⁿ_S`: the pullback along `ℙⁿ_S ⟶ ℙⁿ_ℤ` of the twisting sheaf of the
integral model. -/
abbrev twistOver (d : ℤ) : (projectiveSpaceOver n S).Modules :=
  (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse n S)).obj
    (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) d)

/-- The homogeneous elements of degree one of `ℤ[T₀, …, Tₙ]` generate it as an algebra over the part
of degree zero. -/
theorem adjoin_degreeOne_integralModel :
    Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0)
      ((MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 1 :
          Submodule _ (MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ))) :
        Set (MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ))) = ⊤ := by
  rw [← DCAG.AlgebraicGeometry.ProjTwistMono.range_coe_degree_one
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))]
  exact DCAG.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
    (Fin (n + 1)) (ULift.{u} ℤ)

/-- The multiplication map `𝒪(a) ⊗ 𝒪(b) ⟶ 𝒪(a + b)` on `ℙⁿ_ℤ` is an isomorphism for all integers `a`
and `b`. -/
theorem isIso_twistMultiplicationMap_integralModel (a b : ℤ) :
    IsIso (twistMultiplicationMap
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) a b) :=
  DCAG.AlgebraicGeometry.ProjRepresentsF1.isIso_twistMultiplicationMap_of_adjoin _
    (adjoin_degreeOne_integralModel n) a b

/-- Every twist on the integral model of projective space is invertible. -/
instance isInvertibleModule_twistingSheaf_integralModel (d : ℤ) :
    IsInvertibleModule (projectiveSpaceAtUniverse.{u} n)
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) d) :=
  DCAG.ProjectiveSpace.isInvertibleModule_twistingSheaf_homogeneousSubmodule
    (ULift.{u} ℤ) n d

/-- Every twist on `ℙⁿ_S` is invertible. -/
instance isInvertibleModule_twistOver (d : ℤ) :
    IsInvertibleModule (projectiveSpaceOver n S) (twistOver n S d) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback
    (projectiveSpaceOver.toIntegralAtUniverse n S) _

/-- The multiplication isomorphism `𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a + b)` on `ℙⁿ_S`, for all integers `a` and `b`.
-/
def twistOverMulIso (a b : ℤ) :
    tensorModules (projectiveSpaceOver n S) (twistOver n S a) (twistOver n S b) ≅
      twistOver n S (a + b) :=
  (pullbackTensorModulesIso (projectiveSpaceOver.toIntegralAtUniverse n S)
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) a)
      (twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) b)).symm ≪≫
    (modulePullback
        (projectiveSpaceOver.toIntegralAtUniverse n S).toLRSHom.toShHom).mapIso
      (@asIso _ _ _ _ _ (isIso_twistMultiplicationMap_integralModel.{u} n a b))

/-! ### The degree-zero twist is the structure sheaf -/

/-- An isomorphism `𝒪(0) ≅ 𝒪` on `ℙⁿ_S`. -/
def twistZeroIsoUnit : twistOver n S 0 ≅ unitModule (projectiveSpaceOver n S) :=
  isoUnitModuleOfTensorSelfIso (projectiveSpaceOver n S) (twistOver n S 0)
    (twistOverMulIso n S 0 0 ≪≫
      eqToIso (congrArg (twistOver n S) (add_zero (0 : ℤ))))

/-- `𝒪(d) ⊗ 𝒪(-d) ≅ 𝒪` on `ℙⁿ_S`: the twist in the opposite degree is a tensor inverse. -/
def twistOverNegIsoUnit (d : ℤ) :
    tensorModules (projectiveSpaceOver n S) (twistOver n S d) (twistOver n S (-d)) ≅
      unitModule (projectiveSpaceOver n S) :=
  twistOverMulIso n S d (-d) ≪≫
    eqToIso (congrArg (twistOver n S) (add_neg_cancel d)) ≪≫
    twistZeroIsoUnit n S

/-! ### The tensor powers of the hyperplane sheaf -/

/-- The isomorphism `𝒪(1)^{⊗ (k+1)} ≅ 𝒪(k+1)` on `ℙⁿ_S`, by induction on `k`. -/
def tensorPowSuccIso : (k : ℕ) →
    tensorPowModule (projectiveSpaceOver n S) (twistOver n S 1) ((k + 1 : ℕ) : ℤ) ≅
      twistOver n S ((k + 1 : ℕ) : ℤ)
  | 0 =>
      tensorPowModuleCongr (projectiveSpaceOver n S) (twistOver n S 1)
          (show ((0 + 1 : ℕ) : ℤ) = 1 from by norm_num) ≪≫
        tensorPowModuleOneIso (projectiveSpaceOver n S) (twistOver n S 1) ≪≫
        eqToIso (congrArg (twistOver n S)
          (show (1 : ℤ) = ((0 + 1 : ℕ) : ℤ) from by norm_num))
  | (k + 1) =>
      tensorPowModuleCongr (projectiveSpaceOver n S) (twistOver n S 1)
          (show ((k + 1 + 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 from by push_cast; ring) ≪≫
        (tensorPowModuleAddIso (projectiveSpaceOver n S) (twistOver n S 1)
          ((k + 1 : ℕ) : ℤ) 1).symm ≪≫
        tensorModulesMapIso (projectiveSpaceOver n S) (tensorPowSuccIso k)
          (tensorPowModuleOneIso (projectiveSpaceOver n S) (twistOver n S 1)) ≪≫
        twistOverMulIso n S ((k + 1 : ℕ) : ℤ) 1 ≪≫
        eqToIso (congrArg (twistOver n S)
          (show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 1 + 1 : ℕ) : ℤ) from by push_cast; ring))

/-- The isomorphism `𝒪(1)^{⊗ (-(k+1))} ≅ 𝒪(-(k+1))` on `ℙⁿ_S`, of the tensor inverses of `𝒪(1)^{⊗
(k+1)} ≅ 𝒪(k+1)`. -/
def tensorPowNegSuccIso (k : ℕ) :
    tensorPowModule (projectiveSpaceOver n S) (twistOver n S 1) (-((k + 1 : ℕ) : ℤ)) ≅
      twistOver n S (-((k + 1 : ℕ) : ℤ)) :=
  isoOfTensorUnitIso (projectiveSpaceOver n S)
    (tensorPowModule (projectiveSpaceOver n S) (twistOver n S 1) (-((k + 1 : ℕ) : ℤ)))
    (twistOver n S (-((k + 1 : ℕ) : ℤ)))
    (tensorPowModule (projectiveSpaceOver n S) (twistOver n S 1) ((k + 1 : ℕ) : ℤ))
    (tensorPowModuleAddIso (projectiveSpaceOver n S) (twistOver n S 1)
        (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) ≪≫
      tensorPowModuleCongr (projectiveSpaceOver n S) (twistOver n S 1)
        (neg_add_cancel _) ≪≫
      tensorPowModuleZeroIso (projectiveSpaceOver n S) (twistOver n S 1))
    (tensorModulesMapIso (projectiveSpaceOver n S)
        (Iso.refl (twistOver n S (-((k + 1 : ℕ) : ℤ))))
        (tensorPowSuccIso n S k) ≪≫
      twistOverNegIsoUnit n S (-((k + 1 : ℕ) : ℤ)))

/-- `𝒪(1)^{⊗ d} ≅ 𝒪(d)` on projective `n`-space over an arbitrary base scheme, for every integer
`d`. -/
def tensorPowModuleProjectiveTwistIso : (d : ℤ) →
    tensorPowModule (projectiveSpaceOver n S) (projectiveSpaceTwistingSheaf n S) d ≅
      (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse n S)).obj
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) d)
  | .ofNat 0 =>
      tensorPowModuleZeroIso (projectiveSpaceOver n S) (twistOver n S 1) ≪≫
        (twistZeroIsoUnit n S).symm
  | .ofNat (k + 1) => tensorPowSuccIso n S k
  | .negSucc k =>
      tensorPowModuleCongr (projectiveSpaceOver n S) (twistOver n S 1)
          (show (Int.negSucc k) = -((k + 1 : ℕ) : ℤ) from by push_cast; rfl) ≪≫
        tensorPowNegSuccIso n S k ≪≫
        eqToIso (congrArg (twistOver n S)
          (show -((k + 1 : ℕ) : ℤ) = (Int.negSucc k) from by push_cast; rfl))

end DCAG.AlgebraicGeometry.ProjTwistTensorPow
