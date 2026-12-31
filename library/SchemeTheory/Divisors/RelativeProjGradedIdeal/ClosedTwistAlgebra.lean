/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGradedIdeal/ClosedTwistAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Composition
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Glue
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGradedIdeal.TwistHom
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.ClosedSubscheme
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.GeneratedQuasicoherent
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen

/-!
# The twists of a relative `Proj` along a closed subscheme

Let `𝒜` be a quasi-coherent graded algebra over a scheme `S`, with `p : Proj_S(𝒜) ⟶ S`, and let
`i : Z ⟶ Proj_S(𝒜)` be a closed immersion. The sheaves `(i_* 𝒪_Z)(d)` form a graded algebra on
`Proj_S(𝒜)`, a quotient of `⨁_{d ≥ 0} 𝒪(d)`. The kernel of the homomorphism
`𝒜 ⟶ ⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))` is the graded ideal that defines `Z` ([Stacks, Tag 0801]).

## Main definitions

* `DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.ofSheafGradedAlgebra`: the sheaf of graded algebras
  underlying a quasi-coherent graded `𝒪_S`-algebra
* `DCAG.AlgebraicGeometry.NonnegTruncation.pushforwardNonnegHom`: the homomorphism of graded
  `𝒪_S`-algebras `(p_*B)_{≥0} ⟶ (p_*C)_{≥0}` induced by a multiplicative family of morphisms in the
  nonnegative degrees
* `DCAG.AlgebraicGeometry.RelativeProjTwists.twistSheafGradedAlgebra`: the graded algebra `⨁_{d ≥ 0}
  𝒪(d)` on `Proj_S(𝒜)`
* `…RelativeProjTwists.restrictionToClosed`: the restriction of a module on `Proj_S(𝒜)` to a closed
  subscheme, `M ⟶ i_*i^*M`
* `…RelativeProjTwists.closedIdealDegreeZero`: the ideal sheaf `ℐ_Z` of the closed subscheme as a
  submodule of `𝒪(0)`: the local sections that restrict to zero on `Z`
* `…RelativeProjTwists.closedGradedIdeal`: the graded ideal `d ↦ ℐ · 𝒪(d)` of the twists generated
  in degree `0` by an `𝒪`-submodule `ℐ` of `𝒪(0)`
* `…RelativeProjTwists.restrictedTwistAlgebra`: the graded algebra `d ↦ (i_*𝒪_Z)(d)` on `Proj_S(𝒜)`:
  the degreewise quotient of the twists by the graded ideal generated in degree `0` by the ideal
  sheaf of `Z`
* `…restrictionHom`: the quotient homomorphism `q : ⨁_d 𝒪(d) ⟶ ⨁_d (i_*𝒪_Z)(d)`
* `…RelativeProjTwists.closedTwistTarget`: the graded `𝒪_S`-algebra `⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))`
* `…RelativeProjTwists.psiClosedHom`: the homomorphism `𝒜 ⟶ ⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))`: the
  homogeneous-section map of the relative `Proj` followed by the restriction to the closed subscheme
* `…RelativeProjTwists.closedVanishingIdeal`: the graded ideal of the homogeneous local sections of
  `𝒜` that vanish on the closed subscheme

## Main results

* `…RelativeProjTwists.quasiSeparated_toBase`: the structure morphism of a relative Proj is
  quasi-separated: it is separated
* `…isQuasicoherent_pushforward_twist`: the direct images of the twists of a quasi-compact relative
  `Proj` are quasi-coherent
* `…isQuasicoherent_pushforward_piece`: the direct images of the homogeneous pieces of a
  quasi-coherent graded algebra on a quasi-compact relative `Proj` are quasi-coherent
* `…isQuasicoherent_closedIdealDegreeZero`: `ℐ_Z` is quasi-coherent: it is the sectionwise kernel of
  a morphism of quasi-coherent modules
* `…RelativeProjTwists.restrictionHom_app_eq_zero_iff`: a homogeneous local section of the twists
  dies in `(i_*𝒪_Z)(n)` exactly when it lies in `ℐ_Z · 𝒪(n)`
* `…RelativeProjTwists.mem_closedVanishingIdeal_iff`: a homogeneous local section of `𝒜` lies in `ℐ`
  exactly when its image in `p_*((i_*𝒪_Z)(n))` vanishes

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.PushforwardGradedAlgebra
open DCAG.AlgebraicGeometry.NonnegTruncation
open DCAG.AlgebraicGeometry.SheafSymmetricAlgebra
open scoped ZeroObject

universe u

/-! ### Reading data of Situation 01NN as a sheaf of graded algebras -/

namespace DCAG.AlgebraicGeometry.SheafSymmetricAlgebra

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}}

/-- The sheaf of graded algebras underlying a quasi-coherent graded `𝒪_S`-algebra. -/
def ofSheafGradedAlgebra (B : SheafGradedAlgebra S) :
    SheafOfModules.GradedAlgebra.{u, u} S.ringCatSheaf where
  piece := B.piece
  mul i j :=
    { app W := (B.mul i j).app W.unop
      map_smul_left W r x y := (B.mul i j).map_smul_left W.unop r x y
      map_smul_right W r x y := (B.mul i j).map_smul_right W.unop r x y
      naturality f x y := (B.mul i j).naturality (leOfHom f.unop) x y }
  one := PresheafOfModules.sectionsMk (fun W => B.one W.unop)
    fun {_ _} f => B.one_res (leOfHom f.unop)
  mul_assoc i j k W := B.mul_assoc i j k W.unop
  one_mul i W := B.one_mul i W.unop
  mul_one i W := B.mul_one i W.unop

/-- The graded pieces of `ofSheafGradedAlgebra B` are the graded pieces of `B`. -/
@[simp] theorem ofSheafGradedAlgebra_piece (B : SheafGradedAlgebra S) (n : ℤ) :
    (ofSheafGradedAlgebra B).piece n = B.piece n := rfl

/-- Commutativity survives the conversion back. -/
theorem isCommutative_ofSheafGradedAlgebra (B : SheafGradedAlgebra S) :
    IsCommutative (ofSheafGradedAlgebra B) :=
  fun i j U a b => B.mul_comm i j U.unop a b

end DCAG.AlgebraicGeometry.SheafSymmetricAlgebra

/-! ### The truncated direct image of a homomorphism -/

namespace DCAG.AlgebraicGeometry.NonnegTruncation

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {X S : Scheme.{u}} (p : X ⟶ S)
  (B C : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)
  (hcB : IsCommutative B)
  (hqB : ∀ n : ℤ, (((Scheme.Modules.pushforward p).obj (B.piece n) : S.Modules)).IsQuasicoherent)
  (hcC : IsCommutative C)
  (hqC : ∀ n : ℤ, (((Scheme.Modules.pushforward p).obj (C.piece n) : S.Modules)).IsQuasicoherent)
  (φ : ∀ n : ℕ, B.piece (n : ℤ) ⟶ C.piece (n : ℤ))

/-- The degree-`n` component of the truncated direct image of a nonnegative family of morphisms:
the direct image of the `n`-th member in a nonnegative degree, and the zero morphism between two
zero objects in a negative one. -/
def pushNonnegHomApp : ∀ n : ℤ,
    (pushforwardNonnegSheafGradedAlgebra p B hcB hqB).piece n ⟶
      (pushforwardNonnegSheafGradedAlgebra p C hcC hqC).piece n
  | .ofNat n => (Scheme.Modules.pushforward p).map (φ n)
  | .negSucc _ => 0

/-- A product of local sections of `(p_*B)_{≥0}` in which the left degree is negative vanishes. -/
private theorem push_zero_left (a : ℕ) (j : ℤ) (U : S.Opens)
    (x : Γ((pushforwardNonnegSheafGradedAlgebra p B hcB hqB).piece (.negSucc a), U))
    (y : Γ((pushforwardNonnegSheafGradedAlgebra p B hcB hqB).piece j, U)) :
    ((pushforwardNonnegSheafGradedAlgebra p B hcB hqB).mul (.negSucc a) j).app U x y = 0 :=
  mul_app_apply_eq_zero_of_neg_left (pushforwardGradedAlgebra p B) a j (op U) x y

/-- A product of local sections of `(p_*B)_{≥0}` in which the right degree is negative
vanishes. -/
private theorem push_zero_right (i : ℤ) (b : ℕ) (U : S.Opens)
    (x : Γ((pushforwardNonnegSheafGradedAlgebra p B hcB hqB).piece i, U))
    (y : Γ((pushforwardNonnegSheafGradedAlgebra p B hcB hqB).piece (.negSucc b), U)) :
    ((pushforwardNonnegSheafGradedAlgebra p B hcB hqB).mul i (.negSucc b)).app U x y = 0 :=
  mul_app_apply_eq_zero_of_neg_right (pushforwardGradedAlgebra p B) i b (op U) x y

/-- The homomorphism of graded `𝒪_S`-algebras `(p_*B)_{≥0} ⟶ (p_*C)_{≥0}` induced by a
multiplicative family of morphisms in the nonnegative degrees. -/
def pushforwardNonnegHom
    (hmul : ∀ (i j : ℕ) (W : X.Opens) (a : (B.piece (i : ℤ)).val.obj (op W))
        (b : (B.piece (j : ℤ)).val.obj (op W)),
      (φ (i + j)).val.app (op W) ((B.mul (i : ℤ) (j : ℤ)).app (op W) a b) =
        (C.mul (i : ℤ) (j : ℤ)).app (op W) ((φ i).val.app (op W) a) ((φ j).val.app (op W) b))
    (hone : ∀ W : X.Opens, (φ 0).val.app (op W) (B.one.eval (op W)) = C.one.eval (op W)) :
    SheafGradedAlgebraHom (pushforwardNonnegSheafGradedAlgebra p B hcB hqB)
      (pushforwardNonnegSheafGradedAlgebra p C hcC hqC) where
  app := pushNonnegHomApp p B C hcB hqB hcC hqC φ
  app_mul i j U a b := by
    rcases i with m | m
    · rcases j with n | n
      · exact hmul m n (p ⁻¹ᵁ U) a b
      · rw [push_zero_right p B hcB hqB _ n U a b, map_zero]
        exact (push_zero_right p C hcC hqC _ n U _ _).symm
    · rw [push_zero_left p B hcB hqB m j U a b, map_zero]
      exact (push_zero_left p C hcC hqC m j U _ _).symm
  app_one U := hone (p ⁻¹ᵁ U)

end DCAG.AlgebraicGeometry.NonnegTruncation

/-! ### The twists of a relative Proj as data of Situation 01NN -/

namespace DCAG.AlgebraicGeometry.RelativeProjTwists

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

open DCAG.AlgebraicGeometry.RelativeProjGradedIdeal

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S} (D : TwistData A)

/-- The graded algebra `⨁_{d ≥ 0} 𝒪(d)` on `Proj_S(𝒜)`. -/
def twistSheafGradedAlgebra : SheafGradedAlgebra (relativeProj A).scheme :=
  nonnegSheafGradedAlgebra D.algebra D.mul_comm D.isQuasicoherent

/-! ### Quasi-coherence of the direct images, from quasi-compactness alone -/

/-- The structure morphism of a relative Proj is quasi-separated: it is separated. -/
instance quasiSeparated_toBase : QuasiSeparated (relativeProj A).toBase :=
  have : IsSeparated (relativeProj A).toBase :=
    DCAG.AlgebraicGeometry.RelativeProjSeparated.isSeparated_toBase A (relativeProj A)
  inferInstance

/-- The direct images of the twists of a quasi-compact relative `Proj` are quasi-coherent. -/
@[ega "II 3.3.4" "special case"]
theorem isQuasicoherent_pushforward_twist [QuasiCompact (relativeProj A).toBase] (n : ℤ) :
    (((Scheme.Modules.pushforward (relativeProj A).toBase).obj
      (D.algebra.piece n) : S.Modules)).IsQuasicoherent :=
  have := D.isQuasicoherent n
  AlgebraicGeometry.pushforward_isQuasicoherent _ _

/-- The direct images of the homogeneous pieces of a quasi-coherent graded algebra on a
quasi-compact relative `Proj` are quasi-coherent. -/
theorem isQuasicoherent_pushforward_piece [QuasiCompact (relativeProj A).toBase]
    (B : SheafGradedAlgebra (relativeProj A).scheme) (n : ℤ) :
    (((Scheme.Modules.pushforward (relativeProj A).toBase).obj
      (B.piece n) : S.Modules)).IsQuasicoherent :=
  AlgebraicGeometry.pushforward_isQuasicoherent _ _

/-! ### The ideal sheaf of a closed subscheme, in the degree-zero twist -/

section ClosedSubscheme

variable {Z : Scheme.{u}} (i : Z ⟶ (relativeProj A).scheme)

/-- The restriction of a module on `Proj_S(𝒜)` to a closed subscheme, `M ⟶ i_*i^*M`. -/
abbrev restrictionToClosed (M : (relativeProj A).scheme.Modules) :
    M ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M

/-- For a closed immersion `i` and a quasi-coherent module `M`, the module `i_*i^*M` is
quasi-coherent. -/
theorem isQuasicoherent_pushforward_pullback [IsClosedImmersion i]
    (M : (relativeProj A).scheme.Modules) [M.IsQuasicoherent] :
    (((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M) :
      (relativeProj A).scheme.Modules)).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom i _

/-- The ideal sheaf `ℐ_Z` of the closed subscheme as a submodule of `𝒪(0)`: the local sections that
restrict to zero on `Z`. -/
def closedIdealDegreeZero : ((twistSheafGradedAlgebra D).piece 0).Submodule :=
  DCAG.Algebraization.kernelSubmodule
    (restrictionToClosed i ((twistSheafGradedAlgebra D).piece 0))

/-- `ℐ_Z` is quasi-coherent: it is the sectionwise kernel of a morphism of quasi-coherent modules.
-/
theorem isQuasicoherent_closedIdealDegreeZero [IsClosedImmersion i] :
    (((closedIdealDegreeZero D i).toSheafOfModules :
      (relativeProj A).scheme.Modules)).IsQuasicoherent :=
  DCAG.Duality.isQuasicoherent_kernelSubmodule _ ((twistSheafGradedAlgebra D).isQuasicoherent 0)
    (isQuasicoherent_pushforward_pullback i _)

end ClosedSubscheme

/-! ### The graded ideal generated in degree zero by the ideal sheaf of a closed subscheme -/

variable (ℐ : ((twistSheafGradedAlgebra D).piece 0).Submodule)

/-- The graded ideal `d ↦ ℐ · 𝒪(d)` of the twists generated in degree `0` by an `𝒪`-submodule `ℐ` of
`𝒪(0)`. -/
def closedGradedIdeal : GradedIdeal (twistSheafGradedAlgebra D) :=
  gradedIdealGeneratedByDegree (twistSheafGradedAlgebra D) ℐ

/-- If `ℐ` is quasi-coherent, then `𝒪(d) / ℐ · 𝒪(d)` is quasi-coherent in every degree. -/
theorem isQuasicoherentQuotPieces_closedGradedIdeal
    (hqc : (((ℐ.toSheafOfModules : (relativeProj A).scheme.Modules))).IsQuasicoherent) :
    IsQuasicoherentQuotPieces (twistSheafGradedAlgebra D) (closedGradedIdeal D ℐ) :=
  isQuasicoherentQuotPieces_gradedIdealGeneratedByDegree (twistSheafGradedAlgebra D) ℐ hqc

/-- For the ideal sheaf `ℐ_Z` of a closed subscheme, `𝒪(d) / ℐ_Z · 𝒪(d)` is quasi-coherent in every
degree. -/
theorem isQuasicoherentQuotPieces_closedGradedIdeal_closedIdealDegreeZero
    {Z : Scheme.{u}} (i : Z ⟶ (relativeProj A).scheme) [IsClosedImmersion i] :
    IsQuasicoherentQuotPieces (twistSheafGradedAlgebra D)
      (closedGradedIdeal D (closedIdealDegreeZero D i)) :=
  isQuasicoherentQuotPieces_closedGradedIdeal D _ (isQuasicoherent_closedIdealDegreeZero D i)

variable (hqcZ : IsQuasicoherentQuotPieces (twistSheafGradedAlgebra D) (closedGradedIdeal D ℐ))

/-- The graded algebra `d ↦ (i_*𝒪_Z)(d)` on `Proj_S(𝒜)`: the degreewise quotient of the twists by
the graded ideal generated in degree `0` by the ideal sheaf of `Z`. -/
def restrictedTwistAlgebra : SheafGradedAlgebra (relativeProj A).scheme :=
  quotSheafGradedAlgebra (twistSheafGradedAlgebra D) (closedGradedIdeal D ℐ) hqcZ

/-- The quotient homomorphism `q : ⨁_d 𝒪(d) ⟶ ⨁_d (i_*𝒪_Z)(d)`. -/
def restrictionHom :
    SheafGradedAlgebraHom (twistSheafGradedAlgebra D) (restrictedTwistAlgebra D ℐ hqcZ) :=
  quotMk (twistSheafGradedAlgebra D) (closedGradedIdeal D ℐ) hqcZ

/-- A homogeneous local section of the twists dies in `(i_*𝒪_Z)(n)` exactly when it lies in `ℐ_Z ·
𝒪(n)`. -/
theorem restrictionHom_app_eq_zero_iff (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (a : Γ((twistSheafGradedAlgebra D).piece n, V)) :
    ((restrictionHom D ℐ hqcZ).app n).app V a = 0 ↔
      a ∈ ((closedGradedIdeal D ℐ).piece n).toSubmodule.obj (op V) :=
  quotMkApp_app_eq_zero_iff (twistSheafGradedAlgebra D) (closedGradedIdeal D ℐ) n V a

/-! ### The vanishing ideal of a closed subscheme -/

section QuasiCompact

variable [QuasiCompact (relativeProj A).toBase]

/-- The graded `𝒪_S`-algebra `⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))` ([Stacks, Tag 0801]). -/
def closedTwistTarget : SheafGradedAlgebra S :=
  pushforwardNonnegSheafGradedAlgebra (relativeProj A).toBase
    (ofSheafGradedAlgebra (restrictedTwistAlgebra D ℐ hqcZ))
    (isCommutative_ofSheafGradedAlgebra _)
    (isQuasicoherent_pushforward_piece (restrictedTwistAlgebra D ℐ hqcZ))

/-- The truncated direct image of the quotient homomorphism, `⨁_{d ≥ 0} p_*(𝒪(d)) ⟶ ⨁_{d ≥ 0}
p_*((i_*𝒪_Z)(d))`. -/
def pushforwardRestrictionHom :
    SheafGradedAlgebraHom (twistTarget D (isQuasicoherent_pushforward_twist D))
      (closedTwistTarget D ℐ hqcZ) :=
  pushforwardNonnegHom (relativeProj A).toBase D.algebra
    (ofSheafGradedAlgebra (restrictedTwistAlgebra D ℐ hqcZ)) D.mul_comm
    (isQuasicoherent_pushforward_twist D)
    (isCommutative_ofSheafGradedAlgebra _)
    (isQuasicoherent_pushforward_piece (restrictedTwistAlgebra D ℐ hqcZ))
    (fun n => (restrictionHom D ℐ hqcZ).app (n : ℤ))
    (fun i j W a b => (restrictionHom D ℐ hqcZ).app_mul (i : ℤ) (j : ℤ) W a b)
    (fun W => (restrictionHom D ℐ hqcZ).app_one W)

/-- The homomorphism `𝒜 ⟶ ⨁_{d ≥ 0} p_*((i_*𝒪_Z)(d))`: the homogeneous-section map of the relative
`Proj` followed by the restriction to the closed subscheme ([Stacks, Tag 0801]). -/
def psiClosedHom : SheafGradedAlgebraHom A (closedTwistTarget D ℐ hqcZ) :=
  (pushforwardRestrictionHom D ℐ hqcZ).comp (psiHom D (isQuasicoherent_pushforward_twist D))

/-- The graded ideal of the homogeneous local sections of `𝒜` that vanish on the closed subscheme
([Stacks, Tag 0801]). -/
def closedVanishingIdeal : GradedIdeal A :=
  kernelGradedIdeal (psiClosedHom D ℐ hqcZ)

/-- A homogeneous local section of `𝒜` lies in `ℐ` exactly when its image in `p_*((i_*𝒪_Z)(n))`
vanishes ([Stacks, Tag 0801]). -/
theorem mem_closedVanishingIdeal_iff (n : ℤ) (U : S.Opens) (a : Γ(A.piece n, U)) :
    a ∈ ((closedVanishingIdeal D ℐ hqcZ).piece n).toSubmodule.obj (op U) ↔
      ((psiClosedHom D ℐ hqcZ).app n).app U a = 0 :=
  mem_kernelGradedIdeal_iff (psiClosedHom D ℐ hqcZ) n U a

end QuasiCompact

end DCAG.AlgebraicGeometry.RelativeProjTwists

end
