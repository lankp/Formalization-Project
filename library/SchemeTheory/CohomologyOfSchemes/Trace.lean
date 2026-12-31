/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/Trace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.StructureSheafPushforward
public import SchemeTheory.CohomologyOfSchemes.TwistAcyclicRange

/-!
# The trace isomorphism on projective space

For the structure morphism `f : ℙⁿ_S ⟶ S` with `n ≥ 1` over a scheme `S` one has
`Rⁿf_* 𝒪(-n-1) ≅ 𝒪_S`.

The terms of the Koszul complex `0 ⟶ 𝒪(-n-1) ⟶ ⋯ ⟶ 𝒪 ⟶ 0` between the first and the last have no
higher direct images.  So the exact sequences of its cycles give isomorphisms
`f_* 𝒪 ≅ R¹f_* Zⁿ ≅ ⋯ ≅ Rⁿf_* 𝒪(-n-1)`.

## Main definitions

* `koszulDualizing`: this Koszul complex.
* `shiftChain`: the composite of the isomorphisms.
* `trace`: the isomorphism `Rⁿf_* 𝒪(-n-1) ≅ 𝒪_S`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XW
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

open DCAG.AlgebraicGeometry.ProjKoszulComplex (koszulFamily koszulIndex)
open DCAG.AlgebraicGeometry.ProjKoszulOverBase (koszulOver)
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] HasDerivedCategory.standard

variable (m : ℕ) (S : Scheme.{u})

/-- There is one subset of the `n + 1` coordinates with `n + 1` elements. -/
instance uniqueKoszulIndexTop (n : ℕ) : Unique (koszulIndex (n + 1) ((n : ℤ) + 1)) where
  default := ⟨Finset.univ, by simp⟩
  uniq a := Subtype.ext (Finset.eq_univ_of_card _ (by
    have := a.2
    simp only [Fintype.card_fin]
    lia))

/-- The Koszul complex on `ℙⁿ_S` that starts with `𝒪(-n-1)`. -/
abbrev koszulDualizing : CochainComplex (projectiveSpaceOver (m + 1) S).Modules ℤ :=
  koszulOver (m + 1) S (-((m + 1 : ℕ) : ℤ) - 1)

/-- For `-n ≤ d < 0` the module `𝒪(d)` has no direct images. -/
theorem isZero_push_twistOver_of_acyclic (q : ℕ) {d : ℤ} (hd₁ : -((m + 1 : ℕ) : ℤ) ≤ d)
    (hd₂ : d < 0) : IsZero ((push m S q).obj (twistOver (m + 1) S d)) :=
  IsZero.of_iso (isZero_rightDerivedPlus_pushforward_twistOver_of_acyclic m S hd₁ hd₂ (q : ℤ))
    ((DCAG.DerivedIndexing.rightDerivedIso
      (Scheme.Modules.pushforward (projectiveSpaceOver (m + 1) S ↘ S)) q).app _)

/-- The terms of the Koszul complex in the degrees `1, …, n` have no direct images. -/
theorem isZero_push_koszulDualizing_X (q : ℕ) (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ ((m + 1 : ℕ) : ℤ)) :
    IsZero ((push m S q).obj ((koszulDualizing m S).X i)) :=
  Functor.isZero_obj_biproduct (pullPush m S q)
    (koszulFamily (ULift.{u} ℤ) (m + 1) (-((m + 1 : ℕ) : ℤ) - 1) i)
    fun _ ↦ isZero_push_twistOver_of_acyclic m S q (by lia) (by lia)

/-- The isomorphism `R^q f_* Zᵏ⁺¹ ≅ R^{q+k} f_* Z¹` of the direct images of the cycles. -/
def shiftChain (k : ℕ) :
    ∀ (_ : k ≤ m + 1) (q r : ℕ) (i : ℤ), q + k = r → (k : ℤ) + 1 = i →
      ((push m S q).obj ((koszulDualizing m S).cycles i) ≅
        (push m S r).obj ((koszulDualizing m S).cycles 1)) := by
  induction k with
  | zero =>
    intro _ q r i hqr hi
    obtain rfl : q = r := by lia
    obtain rfl : i = 1 := by push_cast at hi; lia
    exact Iso.refl _
  | succ k ih =>
    intro hk q r i hqr hi
    have hrel : (ComplexShape.up ℤ).Rel ((k : ℤ) + 1) i := by
      change (k : ℤ) + 1 + 1 = i
      push_cast at hi
      lia
    refine HigherDirectImage.rightDerivedShiftIso (projectiveSpaceOver (m + 1) S ↘ S)
      ((koszulDualizing m S).cyclesShortComplex_shortExact hrel
        (ProjKoszulOverBase.acyclic_koszulOver (m + 1) S _ i)) q ?_ ?_ ≪≫
      ih (by lia) (q + 1) r ((k : ℤ) + 1) (by lia) rfl
    · exact isZero_push_koszulDualizing_X m S q ((k : ℤ) + 1) (by lia) (by push_cast; lia)
    · exact isZero_push_koszulDualizing_X m S (q + 1) ((k : ℤ) + 1) (by lia)
        (by push_cast; lia)

/-- The cycles in degree `0` are zero. -/
theorem isZero_cycles_zero : IsZero ((koszulDualizing m S).cycles 0) := by
  have hS := (koszulDualizing m S).cyclesShortComplex_shortExact
    (show (ComplexShape.up ℤ).Rel (-1) 0 from by change (-1 : ℤ) + 1 = 0; ring)
    (ProjKoszulOverBase.acyclic_koszulOver (m + 1) S _ 0)
  have he : Epi ((koszulDualizing m S).toCycles (-1) 0) := hS.epi_g
  exact IsZero.of_epi ((koszulDualizing m S).toCycles (-1) 0)
    (ProjKoszulOverBase.isZero_koszulOver_X (m + 1) S _ (-1) (Or.inl (by norm_num)))

/-- The term of degree `0` is the module of cycles in degree `1`. -/
def cyclesOneIso : (koszulDualizing m S).X 0 ≅ (koszulDualizing m S).cycles 1 := by
  have hS := (koszulDualizing m S).cyclesShortComplex_shortExact
    (show (ComplexShape.up ℤ).Rel 0 1 from by change (0 : ℤ) + 1 = 1; ring)
    (ProjKoszulOverBase.acyclic_koszulOver (m + 1) S _ 1)
  haveI hm : Mono ((koszulDualizing m S).toCycles 0 1) :=
    hS.exact.mono_g ((isZero_cycles_zero m S).eq_of_src _ _)
  haveI he : Epi ((koszulDualizing m S).toCycles 0 1) := hS.epi_g
  haveI : IsIso ((koszulDualizing m S).toCycles 0 1) :=
    isIso_of_mono_of_epi ((koszulDualizing m S).toCycles 0 1)
  exact asIso ((koszulDualizing m S).toCycles 0 1)

/-- The cycles in the last degree are the whole term. -/
def cyclesTopIso :
    (koszulDualizing m S).cycles (((m + 1 : ℕ) : ℤ) + 1) ≅
      (koszulDualizing m S).X (((m + 1 : ℕ) : ℤ) + 1) :=
  (koszulDualizing m S).iCyclesIso (((m + 1 : ℕ) : ℤ) + 1) (((m + 1 : ℕ) : ℤ) + 2)
    ((ComplexShape.up ℤ).next_eq' (by
      change ((m + 1 : ℕ) : ℤ) + 1 + 1 = ((m + 1 : ℕ) : ℤ) + 2; ring))
    ((ProjKoszulOverBase.isZero_koszulOver_X (m + 1) S _ (((m + 1 : ℕ) : ℤ) + 2)
      (Or.inr (by push_cast; lia))).eq_of_tgt _ _)

/-- The summands of the term of degree `i` of the Koszul complex on `ℙⁿ_ℤ`. -/
abbrev koszulFamilyOver (a i : ℤ) :
    koszulIndex (m + 1 + 1) i →
      (AlgebraicGeometry.Proj (ProjPolyChart.polyGrading (ULift.{u} ℤ) (m + 1))).Modules :=
  koszulFamily (ULift.{u} ℤ) (m + 1) a i

/-- The direct images of a term with one summand are those of the twist. -/
def pushKoszulXUniqueIso (q : ℕ) (a : ℤ) (i : ℤ) [Unique (koszulIndex (m + 1 + 1) i)] :
    (push m S q).obj ((koszulOver (m + 1) S a).X i) ≅
      (push m S q).obj (twistOver (m + 1) S (a + i)) :=
  Functor.mapBiproduct (pullPush m S q) (koszulFamilyOver m a i) ≪≫ biproductUniqueIso _

/-- The isomorphism `Rⁿf_* 𝒪(-n-1) ≅ 𝒪_S` for `f : ℙⁿ_S ⟶ S` with `n ≥ 1`. -/
def trace :
    (push m S (m + 1)).obj (twistOver (m + 1) S (-((m + 1 : ℕ) : ℤ) - 1)) ≅
      Scheme.unitModule S :=
  (push m S (m + 1)).mapIso (eqToIso (congrArg (twistOver (m + 1) S)
      (show -((m + 1 : ℕ) : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) - 1 + 0 from by ring))) ≪≫
    (pushKoszulXUniqueIso m S (m + 1) (-((m + 1 : ℕ) : ℤ) - 1) 0).symm ≪≫
    (push m S (m + 1)).mapIso (cyclesOneIso m S) ≪≫
    (shiftChain m S (m + 1) le_rfl 0 (m + 1) (((m + 1 : ℕ) : ℤ) + 1) (by lia) rfl).symm ≪≫
    (push m S 0).mapIso (cyclesTopIso m S) ≪≫
    pushKoszulXUniqueIso m S 0 (-((m + 1 : ℕ) : ℤ) - 1) (((m + 1 : ℕ) : ℤ) + 1) ≪≫
    (push m S 0).mapIso (eqToIso (congrArg (twistOver (m + 1) S)
      (show -((m + 1 : ℕ) : ℤ) - 1 + (((m + 1 : ℕ) : ℤ) + 1) = 0 from by ring))) ≪≫
    pushZeroTwistIso m S

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
