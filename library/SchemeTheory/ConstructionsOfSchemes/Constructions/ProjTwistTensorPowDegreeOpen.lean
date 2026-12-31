/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTwistTensorPowDegreeOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.AffineSectionBasis
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOpenSections
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower

/-!
# The tensor powers of `𝒪_{U_d}(d)` are the divisible twists

Let `S = ⨁_{k ≥ 0} 𝒮 k` be a graded ring, `X = Proj 𝒮`, and let `U_d = ⋃_{f ∈ 𝒮 d} D₊(f)`. The
multiplication maps `𝒪(dn) ⊗ 𝒪(dm) ⟶ 𝒪(d(n + m))` restrict to isomorphisms on `U_d`, and give by
induction on `n` the isomorphisms

`𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(dn)`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.twist`: The twist `𝒪(c)` of `Proj 𝒮`,
  restricted to the degree `d` open `U_d`.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.twistMulIso`: The multiplication isomorphism
  `𝒪_{U_d}(dn) ⊗ 𝒪_{U_d}(dm) ≅ 𝒪_{U_d}(d(n + m))`, for all integers `n` and `m`.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.twistZeroIsoUnit`: The canonical isomorphism
  `𝒪_{U_d}(0) ≅ 𝒪_{U_d}`.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.theta`: The isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅
  𝒪_{U_d}(dn)`, by induction on `n`: the one in degree `n + 1` is the one in degree `n` tensored
  with `𝒪_{U_d}(d)`, followed by the multiplication.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.isInvertibleModule_twist` and
  `isIso_twistMul` — the two clauses of goodness of `U_d`, read at the spellings the tensor-power
  calculus and Stacks Tag 01CD are stated in.: the twists `𝒪(dn)` are invertible on `U_d`, and their
  multiplication maps are isomorphisms.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.theta_succ`: The isomorphism in degree `n +
  1` is the one in degree `n` tensored with `twistOneIso`, preceded by the inverse of the addition
  law of the tensor powers and followed by the multiplication.
* `DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.theta_mul_one`: The addition law of the
  tensor powers at `(n, 1)`, followed by the isomorphism in degree `n + 1`, is the tensor product of
  those in degrees `n` and `1` followed by the multiplication at `(dn, d)`.

## References

* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01N6](https://stacks.math.columbia.edu/tag/01N6)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open RingedSpaceModuleAdjunction
open DCAG.Ample
open DCAG.AlgebraicGeometry.CommonDegreeTwist
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.RelativeVeryAmple

namespace DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮] (d : ℕ)

/-! ### The divisible twists on the degree `d` open -/

/-- The twist `𝒪(c)` of `Proj 𝒮`, restricted to the degree `d` open `U_d`. -/
abbrev twist (c : ℤ) : (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme.Modules :=
  restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d) c

/-- Every twist `𝒪(dn)` is invertible on `U_d`. -/
theorem isInvertibleModule_twist (n : ℤ) :
    IsInvertibleModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
      (twist 𝒮 d ((d : ℤ) * n)) :=
  (ProjDegreeOpenSections.isGoodOpen_degreeOpen 𝒮 d).1 n

/-- Every `d`-divisible twist, with the degree written as a product of natural numbers. -/
instance isInvertibleModule_twist_natCast (n : ℕ) :
    IsInvertibleModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
      (twist 𝒮 d ((n * d : ℕ) : ℤ)) := by
  have h := isInvertibleModule_twist 𝒮 d (n : ℤ)
  rwa [show (d : ℤ) * (n : ℤ) = ((n * d : ℕ) : ℤ) from by push_cast; ring] at h

/-- The degree `d` twist itself is invertible on `U_d`. -/
instance isInvertibleModule_twist_self :
    IsInvertibleModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ)) := by
  have h := isInvertibleModule_twist 𝒮 d 1
  rwa [mul_one] at h

/-- The degree zero twist is invertible on `U_d`. -/
instance isInvertibleModule_twist_zero :
    IsInvertibleModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d 0) := by
  have h := isInvertibleModule_twist 𝒮 d 0
  rwa [mul_zero] at h

/-- The multiplication map of two twists `𝒪(dn)` and `𝒪(dm)` is an isomorphism on `U_d`. -/
theorem isIso_twistMul (n m : ℤ) :
    IsIso ((modulePullback (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι.toLRSHom.toShHom).map
      (twistMultiplicationMap 𝒮 ((d : ℤ) * n) ((d : ℤ) * m))) :=
  (NatIso.isIso_map_iff
    (Scheme.Modules.restrictFunctorIsoPullback (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι)
    (twistMultiplicationMap 𝒮 ((d : ℤ) * n) ((d : ℤ) * m))).mp
    ((ProjDegreeOpenSections.isGoodOpen_degreeOpen 𝒮 d).2 n m)

/-- The multiplication isomorphism `𝒪_{U_d}(dn) ⊗ 𝒪_{U_d}(dm) ≅ 𝒪_{U_d}(d(n + m))`, for all integers
`n` and `m`. -/
def twistMulIso (n m : ℤ) :
    tensorModules (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d ((d : ℤ) * n))
        (twist 𝒮 d ((d : ℤ) * m)) ≅
      twist 𝒮 d ((d : ℤ) * (n + m)) :=
  (pullbackTensorModulesIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι
      (twistingSheaf 𝒮 ((d : ℤ) * n)) (twistingSheaf 𝒮 ((d : ℤ) * m))).symm ≪≫
    @asIso _ _ _ _ _ (isIso_twistMul 𝒮 d n m) ≪≫
    eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
      (show (d : ℤ) * n + (d : ℤ) * m = (d : ℤ) * (n + m) from by ring))

/-- The canonical isomorphism `𝒪_{U_d}(0) ≅ 𝒪_{U_d}`. -/
def twistZeroIsoUnit :
    twist 𝒮 d 0 ≅ unitModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme :=
  (modulePullback (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι.toLRSHom.toShHom).mapIso
      (ProjEulerSequence.twistingSheafZeroIsoUnit 𝒮) ≪≫
    @asIso _ _ _ _ _ (DCAG.PullbackTensorCoherence.isIso_pullbackUnitComparison
      (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).ι.toLRSHom.toShHom)

/-! ### The tensor powers of the degree `d` twist -/

/-- The degree one tensor power of `𝒪_{U_d}(d)` is the twist of degree `d · 1`. -/
def twistOneIso :
    tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ)) 1 ≅
      twist 𝒮 d ((d : ℤ) * 1) :=
  tensorPowModuleOneIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
      (twist 𝒮 d (d : ℤ)) ≪≫
    eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
      (show (d : ℤ) = (d : ℤ) * 1 from by ring))

/-- The isomorphism `𝒪_{U_d}(d)^{⊗ n} ⊗ 𝒪_{U_d}(d)^{⊗ 1} ≅ 𝒪_{U_d}(d)^{⊗ (n+1)}`, with the natural
number `n + 1` as exponent. -/
def thetaStep (n : ℕ) :
    tensorModules (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
        (tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
          (twist 𝒮 d (d : ℤ)) (n : ℤ))
        (tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
          (twist 𝒮 d (d : ℤ)) 1) ≅
      tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
        ((n + 1 : ℕ) : ℤ) :=
  tensorPowModuleAddIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
      (twist 𝒮 d (d : ℤ)) (n : ℤ) 1 ≪≫
    tensorPowModuleCongr (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
      (show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) from by push_cast; ring)

/-- The isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(dn)`, by induction on `n`: the one in degree `n +
1` is the one in degree `n` tensored with `𝒪_{U_d}(d)`, followed by the multiplication. -/
def theta : (n : ℕ) →
    tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
        (n : ℤ) ≅
      twist 𝒮 d ((d : ℤ) * (n : ℤ))
  | 0 =>
      tensorPowModuleCongr (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
          (twist 𝒮 d (d : ℤ)) (show ((0 : ℕ) : ℤ) = 0 from by norm_num) ≪≫
        tensorPowModuleZeroIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
          (twist 𝒮 d (d : ℤ)) ≪≫
        (twistZeroIsoUnit 𝒮 d).symm ≪≫
        eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
          (show (0 : ℤ) = (d : ℤ) * ((0 : ℕ) : ℤ) from by push_cast; ring))
  | (n + 1) =>
      (thetaStep 𝒮 d n).symm ≪≫
        tensorModulesMapIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
          (theta n) (twistOneIso 𝒮 d) ≪≫
        twistMulIso 𝒮 d (n : ℤ) 1 ≪≫
        eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
          (show (d : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * ((n + 1 : ℕ) : ℤ) from by push_cast; ring))

/-- The isomorphism in degree `n + 1` is the one in degree `n` tensored with `twistOneIso`, preceded
by the inverse of the addition law of the tensor powers and followed by the multiplication. -/
theorem theta_succ (n : ℕ) :
    theta 𝒮 d (n + 1) =
      (thetaStep 𝒮 d n).symm ≪≫
        tensorModulesMapIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
          (theta 𝒮 d n) (twistOneIso 𝒮 d) ≪≫
        twistMulIso 𝒮 d (n : ℤ) 1 ≪≫
        eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
          (show (d : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * ((n + 1 : ℕ) : ℤ) from
            by push_cast; ring)) :=
  rfl

/-- The addition law of the tensor powers at `(n, 1)`, followed by the isomorphism in degree `n +
1`, is the tensor product of those in degrees `n` and `1` followed by the multiplication at `(dn,
d)`. -/
theorem theta_mul_one (n : ℕ) :
    (thetaStep 𝒮 d n).hom ≫ (theta 𝒮 d (n + 1)).hom =
      (tensorModulesMapIso (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme
          (theta 𝒮 d n) (twistOneIso 𝒮 d)).hom ≫
        (twistMulIso 𝒮 d (n : ℤ) 1).hom ≫
        eqToHom (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
          (show (d : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * ((n + 1 : ℕ) : ℤ) from by
            push_cast; ring)) := by
  rw [theta_succ]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc, eqToIso.hom]

/-- The isomorphisms `𝒪_{U_d}(d)^{⊗ n} ≅ 𝒪_{U_d}(nd)`, with `nd` a natural number. -/
def thetaNat (n : ℕ) :
    tensorPowModule (AlgebraicGeometry.Proj.degreeOpen 𝒮 d).toScheme (twist 𝒮 d (d : ℤ))
        (n : ℤ) ≅
      twist 𝒮 d ((n * d : ℕ) : ℤ) :=
  theta 𝒮 d n ≪≫
    eqToIso (congrArg (restrictedTwist 𝒮 (AlgebraicGeometry.Proj.degreeOpen 𝒮 d))
      (show (d : ℤ) * (n : ℤ) = ((n * d : ℕ) : ℤ) from by push_cast; ring))

end DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen
