/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeAmple.AcyclicPushforward
public import Preliminaries.Tags.Attribute
public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.DerivedTwistHypercohomology
public import SchemeTheory.CohomologyOfSchemes.AmpleNonvanishing.TwistHomology
public import SchemeTheory.CohomologyOfSchemes.RelativeAmple.TwistDetection

/-!
# Derived direct images of high twists

Let `q : X ⟶ Y` be a proper morphism of schemes with `Y` Noetherian, `ℒ` an invertible
`𝒪_X`-module ample relative to `q` and `D` in `D^-_coh(X)`. Fix an integer `m`. For all large `l`
and all `i ≥ m` there is an isomorphism `H^i(Rq_*(D ⊗^L ℒ^l)) ≅ q_*(H^i(D) ⊗ ℒ^l)`, and
`H^i(Rq_*(D ⊗^L ℒ^l)) = 0` if and only if `H^i(D) = 0`.

## Main definitions

* `AlgebraicGeometry.twistedPushforward`: the object `Rq_*(D ⊗^L ℒ^l)`.

## Main results

* `AlgebraicGeometry.exists_nonempty_homology_twistedPushforward_iso`: the isomorphism.
* `AlgebraicGeometry.exists_isZero_homology_twistedPushforward_iff`: the criterion for vanishing.

## References

* [Bal09, Lemma 6.5]
* [Stacks Project, Tag 02O1](https://stacks.math.columbia.edu/tag/02O1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.DerivedTensor.RingedSite
open DCAG.Ample DCAG.RelativeVeryAmple
open DCAG.AlgebraicGeometry.AmpleTwistAcyclicity
  (exists_isZero_rightDerivedPlus_pushforward_tensorPowModule)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- `H^i(D ⊗^L ℒ[0]) ≅ H^i(D) ⊗ ℒ` for an invertible module `ℒ`. -/
theorem nonempty_homology_derivedTensor_singleFunctor_iso {X : Scheme.{u}}
    (D : DerivedCategory X.Modules) (L : X.Modules) [IsInvertibleModule X L] (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules i).obj
      (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj D).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj L)) ≅
      DCAG.RelativeVeryAmple.tensorModules X
        ((DerivedCategory.homologyFunctor X.Modules i).obj D) L) := by
  obtain ⟨K, ⟨e⟩⟩ : ∃ K : CochainComplex X.Modules ℤ, Nonempty (DerivedCategory.Q.obj K ≅ D) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso D⟩⟩
  let eH : K.homology i ≅ (DerivedCategory.homologyFunctor X.Modules i).obj D :=
    ((DerivedCategory.homologyFunctorFactors X.Modules i).app K).symm ≪≫
      (DerivedCategory.homologyFunctor X.Modules i).mapIso e
  let e₁ : ((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj D).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj L) ≅
      ((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj (DerivedCategory.Q.obj K)).obj
        (DerivedCategory.Q.obj
          ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).obj L)) :=
    ((derivedTensorProductFunctor X.toRingedSpace.sheaf).mapIso e.symm).app _ ≪≫
      ((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj (DerivedCategory.Q.obj K)).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app L)
  exact ⟨(DerivedCategory.homologyFunctor X.Modules i).mapIso
      (e₁ ≪≫ DCAG.AmpleNonvanishing.derivedTensorSingleInvertibleTermwiseIsoStandard X L K) ≪≫
    (DerivedCategory.homologyFunctorFactors X.Modules i).app _ ≪≫
    DCAG.AmpleNonvanishing.termwiseTwistHomologyIso X L K i ≪≫
    tensorModulesMapIso X eH (Iso.refl L)⟩

variable {X Y : Scheme.{u}} (q : X ⟶ Y) (L : X.Modules) [IsInvertibleModule X L]

/-- The object `Rq_*(D ⊗^L ℒ^l)` of `D(𝒪_Y)`. -/
noncomputable def twistedPushforward (l : ℤ) (D : DerivedCategory X.Modules) :
    DerivedCategory Y.Modules :=
  (derivedPushforwardModules q).obj
    (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj D).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L l)))

/-- The value of `twistedPushforward`, as an isomorphism. -/
noncomputable def twistedPushforwardIso (l : ℤ) (D : DerivedCategory X.Modules) :
    twistedPushforward q L l D ≅ (derivedPushforwardModules q).obj
      (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj D).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L l))) :=
  Iso.refl _

/-- If the cohomology of `D` vanishes below `a`, so does that of `Rq_*(D ⊗^L ℒ^l)`. -/
theorem isGE_twistedPushforward (l : ℤ) (D : DerivedCategory X.Modules) (a : ℤ) (hD : D.IsGE a) :
    (twistedPushforward q L l D).IsGE a := by
  refine DCAG.AlgebraicGeometry.ProperSupportCoherent.isGE_derivedPushforward q _ a
    ((DerivedCategory.isGE_iff _ _).2 fun i hi ↦ ?_)
  obtain ⟨e⟩ := nonempty_homology_derivedTensor_singleFunctor_iso D (tensorPowModule X L l) i
  exact ((isZero_tensorModules_tensorPowModule_iff _ L l).2 (D.isZero_of_isGE a i hi)).of_iso e

/-- If the cohomology sheaves of `D` are coherent, those of `Rq_*(D ⊗^L ℒ^l)` are
quasi-coherent. -/
theorem isQuasicoherent_homology_twistedPushforward [QuasiCompact q] [QuasiSeparated q] (l : ℤ)
    (D : DerivedCategory X.Modules)
    (hD : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj D).IsCoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      (twistedPushforward q L l D)).IsQuasicoherent := by
  refine isQuasicoherent_derivedPushforward q ⟨_, fun j ↦ ?_⟩ i
  obtain ⟨e⟩ := nonempty_homology_derivedTensor_singleFunctor_iso D (tensorPowModule X L l) j
  have := hD j
  have := DCAG.AlgebraicGeometry.RelativeAmpleTwistVanishing.isQuasicoherent_tensorPowTwist
    ((DerivedCategory.homologyFunctor X.Modules j).obj D) L l
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm this

variable [IsNoetherian Y] [IsProper q] (hL : DCAG.RelativeAmple.IsRelativelyAmple q L)
  (D : DerivedCategory X.Modules)
  (hD : DerivedCategoryB.derivedCategoryBMinus (fun M : X.Modules ↦ M.IsCoherent) D) (m : ℤ)

include hL hD

/-- Let `q : X ⟶ Y` be proper with `Y` Noetherian, `ℒ` ample relative to `q` and `D` in
`D^-_coh(X)`. For every integer `m` there is an `N` with
`H^i(Rq_*(D ⊗^L ℒ^l)) ≅ q_*(H^i(D) ⊗ ℒ^l)` for all `l ≥ N` and `i ≥ m`. -/
theorem exists_nonempty_homology_twistedPushforward_iso :
    ∃ N : ℕ, ∀ l : ℕ, N ≤ l → ∀ i : ℤ, m ≤ i →
      Nonempty ((DerivedCategory.homologyFunctor Y.Modules i).obj (twistedPushforward q L l D) ≅
        (Scheme.Modules.pushforward q).obj (DCAG.RelativeVeryAmple.tensorModules X
          ((DerivedCategory.homologyFunctor X.Modules i).obj D) (tensorPowModule X L l))) := by
  obtain ⟨d, -, hd⟩ := exists_nonempty_homology_derivedPushforward_iso q
  obtain ⟨⟨b, hb⟩, hcoh⟩ := hD
  have hcoh (j : ℤ) : ((DerivedCategory.homologyFunctor X.Modules j).obj D).IsCoherent := hcoh j
  have key (j : ℤ) := by
    have := hcoh j
    exact exists_isZero_rightDerivedPlus_pushforward_tensorPowModule q
      ((DerivedCategory.homologyFunctor X.Modules j).obj D) L hL
  choose N hN using key
  refine ⟨(Finset.Icc (m - d) b).sup N, fun l hl i hi ↦ ?_⟩
  have hH (j : ℤ) := nonempty_homology_derivedTensor_singleFunctor_iso D (tensorPowModule X L l) j
  obtain ⟨e⟩ := hd (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj D).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L l)))
    (fun j ↦ by
      obtain ⟨e⟩ := hH j
      have := hcoh j
      have := DCAG.AlgebraicGeometry.RelativeAmpleTwistVanishing.isQuasicoherent_tensorPowTwist
        ((DerivedCategory.homologyFunctor X.Modules j).obj D) L l
      exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm this) m
    (fun j hj p hp ↦ by
      obtain ⟨e⟩ := hH j
      refine IsZero.of_iso ?_ (((Scheme.Modules.pushforward q).rightDerivedPlus (p : ℤ)).mapIso e)
      by_cases hjb : j ≤ b
      · exact hN j l p ((Finset.le_sup (Finset.mem_Icc.2 ⟨hj, hjb⟩)).trans hl) hp
      · exact DCAG.AlgebraicGeometry.ProperSupportCoherent.isZero_rightDerivedPlus_of_isZero q
          ((isZero_tensorModules_tensorPowModule_iff _ L l).2 (hb j (by lia))) p) i hi
  obtain ⟨e'⟩ := hH i
  exact ⟨e ≪≫ (Scheme.Modules.pushforward q).mapIso e'⟩

/-- **[Bal09, Lemma 6.5] for a proper morphism.** Let `q : X ⟶ Y` be proper with `Y` Noetherian,
`ℒ` ample relative to `q` and `D` in `D^-_coh(X)`. For every integer `m` there is an `N` such that,
for all `l ≥ N` and `i ≥ m`, `H^i(Rq_*(D ⊗^L ℒ^l)) = 0` if and only if `H^i(D) = 0`.

Source statement: "Let $f\colon X\to Y$ be a quasi-projective morphism with $L$ the corresponding
ample sheaf. Assume that large tensor powers of $L$ have trivial higher cohomology. If $D$ is a
bounded above complex of coherent sheaves on $X$ with $H^{m_0}(D)$ nonzero, then there exists an
integer $N$ so that, for all $k>N$, $H^{m_0}(f_*(D\otimes L^k))$ is nonzero."  Here the morphism is
proper, the condition on the powers of `ℒ` is Serre vanishing, and the converse holds too. -/
@[paper Bal09 "6.5" "proper morphisms"]
theorem exists_isZero_homology_twistedPushforward_iff :
    ∃ N : ℕ, ∀ l : ℕ, N ≤ l → ∀ i : ℤ, m ≤ i →
      (IsZero ((DerivedCategory.homologyFunctor Y.Modules i).obj (twistedPushforward q L l D)) ↔
        IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj D)) := by
  obtain ⟨N₁, h₁⟩ := exists_nonempty_homology_twistedPushforward_iso q L hL D hD m
  obtain ⟨⟨b, hb⟩, hcoh⟩ := hD
  have hcoh (j : ℤ) : ((DerivedCategory.homologyFunctor X.Modules j).obj D).IsCoherent := hcoh j
  have key (j : ℤ) := by
    have := hcoh j
    have : ((DerivedCategory.homologyFunctor X.Modules j).obj D).IsQuasicoherent :=
      SheafOfModules.isQuasicoherent_of_isCoherent _
    have : SheafOfModules.IsFiniteType.{u, u, u}
        ((DerivedCategory.homologyFunctor X.Modules j).obj D) :=
      SheafOfModules.IsCoherent.isFiniteType
    exact hL.exists_isZero_of_isZero_pushforward
      ((DerivedCategory.homologyFunctor X.Modules j).obj D)
  choose N hN using key
  refine ⟨max N₁ ((Finset.Icc m b).sup N), fun l hl i hi ↦ ?_⟩
  obtain ⟨e⟩ := h₁ l ((le_max_left _ _).trans hl) i hi
  refine ⟨fun h ↦ ?_, fun h ↦ IsZero.of_iso (Functor.map_isZero _
    ((isZero_tensorModules_tensorPowModule_iff _ L l).2 h)) e⟩
  by_cases hib : i ≤ b
  · exact hN i l ((Finset.le_sup (Finset.mem_Icc.2 ⟨hi, hib⟩)).trans
      ((le_max_right _ _).trans hl)) (h.of_iso e.symm)
  · exact hb i (by lia)

end AlgebraicGeometry
