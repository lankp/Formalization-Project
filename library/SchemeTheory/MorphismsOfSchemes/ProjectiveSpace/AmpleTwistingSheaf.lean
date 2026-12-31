/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/AmpleTwistingSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.ConstructionsOfSchemes.SegreChartProduct.Covers
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.ModuleTwistIso.Basic
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Basic
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjQuasiCompact
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCharts
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleProjOpenImmersion
public import SchemeTheory.ConstructionsOfSchemes.SegreChartProduct.TargetCover
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Polynomial
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Immersion
public import SchemeTheory.ConstructionsOfSchemes.TwistInvertibleOverBase.Basic
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The module `𝒪(1)` on projective space is ample

## Main definitions

* `DCAG.ProjectiveSpace.commonDegreeCoverTop`: the covering of `Proj R[T₀, …, Tₙ]` by the standard
  opens of the variables.

## Main results

* `DCAG.ProjectiveSpace.isAmple_twistingSheaf_of_commonDegreeCover`: `𝒪(d)` is ample on `Proj S` if
  finitely many standard opens of degree `d` cover it.
* `DCAG.ProjectiveSpace.isInvertibleModule_twistingSheaf_homogeneousSubmodule`: the modules `𝒪(d)`
  on `Proj R[T₀, …, Tₙ]` are invertible.
* `DCAG.ProjectiveSpace.isAmple_twistingSheaf_one`: `𝒪(1)` is ample on `Proj R[T₀, …, Tₙ]`.
* `DCAG.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf`: `𝒪(1)` is ample on `ℙⁿ_S` for an
  affine scheme `S`.
* `DCAG.ProjectiveSpace.isRelativelyAmple_of_exists_hasImmersionTwistOver`: over an affine base, a
  module with a positive tensor power that is the pullback of `𝒪(1)` under an immersion into a
  projective space is relatively ample.

## References

* [Stacks Project, Tag 01Q2](https://stacks.math.columbia.edu/tag/01Q2)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
* [Stacks Project, Tag 01VT](https://stacks.math.columbia.edu/tag/01VT)
* [Stacks Project, Tag 02NN](https://stacks.math.columbia.edu/tag/02NN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.Ample DCAG.AlgebraicGeometry.CommonDegreeTwist

universe u v

namespace DCAG.ProjectiveSpace

/-! ### Ampleness of a twist on `Proj` -/

section Proj

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Let `Proj S` be quasi-compact with `𝒪(d)` invertible. If finitely many standard opens of degree
`d` cover `Proj S`, then `𝒪(d)` is ample. -/
theorem isAmple_twistingSheaf_of_commonDegreeCover
    (C : AlgebraicGeometry.Proj.CommonDegreeCover 𝒜 ⊤) {c : ℤ} (hc : c = (C.degree : ℤ))
    [CompactSpace (AlgebraicGeometry.Proj 𝒜)]
    [IsInvertibleModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 c)] :
    IsAmple (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 c) := by
  subst hc
  have : IsInvertibleModule ((⊤ : (AlgebraicGeometry.Proj 𝒜).Opens) : Scheme.{u})
      (restrictedTwist 𝒜 ⊤ (C.degree : ℤ)) :=
    DCAG.AlgebraicGeometry.ProjAmpleTwist.isInvertibleModule_restrictedTwist 𝒜 ⊤ C 1 (by ring)
  exact DCAG.HProjective.isAmple_of_isAmple_restrictTop _
    (DCAG.AlgebraicGeometry.ProjAmpleTwist.isAmple_restrictedTwist 𝒜 ⊤ C
      (isCompact_iff_compactSpace.mp isCompact_univ))

end Proj

/-! ### The degree-one cover of `Proj` of a polynomial ring -/

section Polynomial

variable (R : Type u) [CommRing R] (n : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The covering of `Proj R[T₀, …, Tₙ]` by the standard opens of the variables. -/
def commonDegreeCoverTop :
    AlgebraicGeometry.Proj.CommonDegreeCover
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ⊤ :=
  letI : DecidableEq (MvPolynomial (Fin (n + 1)) R) := Classical.decEq _
  { degree := 1
    degree_pos := Nat.one_pos
    sections := Finset.univ.image (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R)
    sections_mem := fun f hf => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hf
      exact DCAG.SymmetricAway.X_mem_homogeneousSubmodule_one i
    iSup_basicOpen_inf_eq :=
      le_antisymm le_top
        ((DCAG.ProjectiveSpace.iSup_basicOpen_X_eq_top R (Fin (n + 1))).ge.trans
          (iSup_le fun i => le_iSup_of_le (MvPolynomial.X i)
            (le_iSup_of_le (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
              (le_inf le_rfl le_top)))) }

/-- The covering of `Proj R[T₀, …, Tₙ]` by the standard opens of the variables has degree one. -/
@[simp]
theorem commonDegreeCoverTop_degree : (commonDegreeCoverTop R n).degree = 1 := rfl

/-- The modules `𝒪(d)` on `Proj R[T₀, …, Tₙ]` are invertible. -/
@[ega "II 3.2.5" "special case"]
instance isInvertibleModule_twistingSheaf_homogeneousSubmodule (d : ℤ) :
    IsInvertibleModule (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d) :=
  DCAG.AlgebraicGeometry.TwistMapsInvertible.isInvertibleModule_twistingSheaf_of_adjoin _
    (by
      rw [← DCAG.AlgebraicGeometry.ProjTwistMono.range_coe_degree_one
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)]
      exact DCAG.AlgebraicGeometry.TwistFlatness.adjoin_degree_one_homogeneousSubmodule
        (Fin (n + 1)) R) d

/-- The module `𝒪(1)` on `Proj R[T₀, …, Tₙ]` is ample. -/
theorem isAmple_twistingSheaf_one :
    IsAmple (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1) :=
  isAmple_twistingSheaf_of_commonDegreeCover _ (commonDegreeCoverTop R n) (by norm_num)

end Polynomial

/-! ### The hyperplane sheaf on projective space over an affine base -/

section AffineBase

open DCAG.AmpleProjectiveImmersion

variable (n : ℕ) (S : Scheme.{u})

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For an affine scheme `S`, the module `𝒪(1)` on `ℙⁿ_S` is ample. -/
theorem isAmple_projectiveSpaceTwistingSheaf [IsAffine S] :
    IsAmple (projectiveSpaceOver n S) (projectiveSpaceTwistingSheaf n S) :=
  DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom
    (projectiveSpaceOver.toIntegralAtUniverse n S) (twistingSheafAtUniverse.{u} n)
    (isAmple_twistingSheaf_one (ULift.{u} ℤ) n)

end AffineBase

/-! ### Immersions into projective space over an affine base -/

section Immersion

open DCAG.AmpleProjectiveImmersion

variable {X S : Scheme.{u}}

/-- If `M` is the pullback of `𝒪(1)` under an immersion into a projective space over an affine base,
it is the pullback of a relatively ample module under an immersion over the base. -/
theorem hasRelativeTwistImmersion_of_hasImmersionTwistOver [IsAffine S] (f : X ⟶ S)
    (M : X.Modules) [IsInvertibleModule X M] (h : HasImmersionTwistOver f M) :
    DCAG.RelativeVeryAmple.HasRelativeTwistImmersion f M := by
  obtain ⟨n, i, hi, hover, ⟨e⟩⟩ := h
  exact ⟨projectiveSpaceOver n S, pullback.fst (terminal.from S) (terminal.from _),
    projectiveSpaceTwistingSheaf n S, inferInstance,
    i, hi, hover, (DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple _ _).mpr
      (isAmple_projectiveSpaceTwistingSheaf n S), ⟨e⟩⟩

/-- Let `f : X ⟶ S` be quasi-compact with `S` affine. If a positive tensor power of `L` is the
pullback of `𝒪(1)` under an immersion into a projective space over `S`, then `L` is ample relative
to `f` (Stacks 01VT, (5) ⇒ (2)). -/
theorem isRelativelyAmple_of_exists_hasImmersionTwistOver [IsAffine S] (f : X ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] (hf : QuasiCompact f)
    (h : ∃ d : ℕ, 1 ≤ d ∧ HasImmersionTwistOver f (tensorPowModule X L (d : ℤ))) :
    DCAG.RelativeAmple.IsRelativelyAmple f L := by
  obtain ⟨d, hd, hd'⟩ := h
  exact DCAG.RelativeVeryAmple.isRelativelyAmple_of_exists_hasRelativeTwistImmersion_tensorPowModule
    f L hf ⟨d, hd, hasRelativeTwistImmersion_of_hasImmersionTwistOver f _ hd'⟩

end Immersion

end DCAG.ProjectiveSpace

end
