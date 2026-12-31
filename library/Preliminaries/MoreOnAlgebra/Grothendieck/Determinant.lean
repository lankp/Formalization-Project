/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/KTheory/Grothendieck/Determinant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.CommutativeAlgebra.Grothendieck.Defs
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Det
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Invertible
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.RankStrata
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.Construction
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.ProdDeterminant
public import Preliminaries.Tags.StacksAttribute

/-!
# The determinant map from `K₀` to the Picard group

The determinant line of a finite projective module is invertible and multiplicative in short exact
sequences.  So it defines a homomorphism from `K₀(R)` to the Picard group of `R`.

## Main results

* `K0.exists_determinant_hom`: the homomorphism from `K₀(R)` to the Picard group; it sends the class
  of a module of constant rank `n` to the class of the `n`-th exterior power.

## References

* [Stacks Project, Tag 0AFX](https://stacks.math.columbia.edu/tag/0AFX)
-/

universe u v

open ProjectiveDeterminant

/-- The idempotents of the rank decomposition of a module of constant rank `n`. -/
private lemma rankIdempotent_eq_of_rank
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (n k : ℕ)
    (h : Module.rankAtStalk M = Function.const (PrimeSpectrum R) n) :
    rankIdempotent (R := R) (M := M) k = if k = n then 1 else 0 := by
  have key (j : ℕ) (e : R) (he : IsIdempotentElem e)
      (hj : rankLocus (R := R) M j = (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R))) :
      rankIdempotent (R := R) (M := M) j = e :=
    ((Classical.choose_spec
      (PrimeSpectrum.existsUnique_idempotent_basicOpen_eq_of_isClopen
        (rankLocus_isClopen (R := R) (M := M) j))).2 e ⟨he, hj⟩).symm
  split_ifs with hk
  · subst k
    refine key _ _ IsIdempotentElem.one ?_
    ext p
    simp [rankLocus, congrFun h p]
  · refine key _ _ IsIdempotentElem.zero ?_
    ext p
    simp [rankLocus, congrFun h p, Ne.symm hk]

/-- The determinant line of a module of constant rank `n` is the `n`-th exterior power. -/
private lemma submodule_eq_exteriorPower
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (n : ℕ)
    (h : Module.rankAtStalk M = Function.const (PrimeSpectrum R) n) :
    submodule (R := R) (M := M) = (⋀[R]^n M) := by
  rw [submodule]
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rw [component, rankIdempotent_eq_of_rank n k h]
    split_ifs with hk
    · subst k
      simp
    · simp
  · refine le_trans ?_ (le_iSup (fun k : ℕ ↦ component (R := R) (M := M) k) n)
    rw [component, rankIdempotent_eq_of_rank n n h]
    simp

/-- The determinant line of a direct sum is the tensor product of the determinant lines. -/
@[sga "6 X 6.2.7" "special case"]
private noncomputable def detModuleEquivDirectSum
    {R : Type u} [CommRing R] (M N : FGProj R) :
    TensorProduct R (module (R := R) (M := M.carrier))
      (module (R := R) (M := N.carrier)) ≃ₗ[R]
        module (R := R) (M := (M.directSum N).carrier) := by
  let eM := LinearEquiv.ofEq _ _
    (ProjectiveDeterminant.determinant_submodule_eq_annihilator R M.carrier)
  let eN := LinearEquiv.ofEq _ _
    (ProjectiveDeterminant.determinant_submodule_eq_annihilator R N.carrier)
  let eMN := LinearEquiv.ofEq _ _
    (ProjectiveDeterminant.determinant_submodule_eq_annihilator R (M.directSum N).carrier)
  exact (TensorProduct.congr eM eN).trans
    ((ProjectiveDeterminant.determinantTensorDeterminantEquivOfExact (LinearMap.inl R _ _)
      (LinearMap.snd R _ _) LinearMap.inl_injective Function.Exact.inl_snd
      LinearMap.snd_surjective).1.trans eMN.symm)

/-- The class of the determinant line in the Picard group. -/
private noncomputable def detClass {R : Type u} [CommRing R] (M : FGProj R) :
    Additive (CommRing.Pic R) := by
  letI := ProjectiveDeterminant.invertible (R := R) (M := M.carrier)
  exact Additive.ofMul (CommRing.Pic.mk R (module (R := R) (M := M.carrier)))

@[sga "6 X 6.2.7" "partial"]
private lemma detClass_directSum {R : Type u} [CommRing R] (M N : FGProj R) :
    detClass (M.directSum N) = detClass M + detClass N := by
  let := ProjectiveDeterminant.invertible (R := R) (M := M.carrier)
  let := ProjectiveDeterminant.invertible (R := R) (M := N.carrier)
  let := ProjectiveDeterminant.invertible (R := R) (M := (M.directSum N).carrier)
  change CommRing.Pic.mk R (module (R := R) (M := (M.directSum N).carrier)) =
    CommRing.Pic.mk R (module (R := R) (M := M.carrier)) *
      CommRing.Pic.mk R (module (R := R) (M := N.carrier))
  rw [← CommRing.Pic.mk_tensor]
  exact CommRing.Pic.mk_eq_mk_iff.mpr ⟨(detModuleEquivDirectSum M N).symm⟩

/-- An isomorphism from the determinant line of `M` to an invertible module `N` identifies the
class of `M` with the class of `N`. -/
private lemma detClass_eq_of_linearEquiv {R : Type u} [CommRing R] (M : FGProj R) (N : Type u)
    [AddCommGroup N] [Module R N] [Module.Invertible R N]
    (e : module (R := R) (M := M.carrier) ≃ₗ[R] N) :
    detClass M = Additive.ofMul (CommRing.Pic.mk R N) := by
  let := ProjectiveDeterminant.invertible (R := R) (M := M.carrier)
  exact Additive.toMul.injective (CommRing.Pic.mk_eq_mk_iff.mpr ⟨e⟩)

private lemma detClass_eq_of_iso {R : Type u} [CommRing R] (M N : FGProj R)
    (e : M.carrier ≃ₗ[R] N.carrier) : detClass M = detClass N :=
  let := ProjectiveDeterminant.invertible (R := R) (M := N.carrier)
  detClass_eq_of_linearEquiv M _ (ProjectiveDeterminant.mapEquiv e)

/-- The homomorphism from `K₀(R)` to the Picard group given by determinant lines. -/
private noncomputable def determinantHom {R : Type u} [CommRing R] :
    K0 R →+ Additive (CommRing.Pic R) :=
  QuotientAddGroup.lift (K0.rels R) (FreeAbelianGroup.lift detClass) fun x hx ↦ by
    refine (AddSubgroup.closure_le (K := (FreeAbelianGroup.lift detClass).ker)).mpr ?_ hx
    rintro y (⟨M, N, rfl⟩ | ⟨M, N, ⟨e⟩, rfl⟩)
    · simp [AddMonoidHom.mem_ker, detClass_directSum]
    · simp [AddMonoidHom.mem_ker, detClass_eq_of_iso M N e]

private lemma determinantHom_mk {R : Type u} [CommRing R] (M : FGProj R) :
    determinantHom (R := R) (K0.mk M) = detClass M :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The determinant gives a homomorphism from `K₀(R)` to the Picard group.  It sends the class of a
module of constant rank `n` to the class of its `n`-th exterior power. -/
@[stacks 0AFX, sga "6 X 5.1" "affine case"]
public theorem K0.exists_determinant_hom (R : Type u) [CommRing R] :
    ∃ det : K0 R →+ Additive (CommRing.Pic R),
      ∀ (M : FGProj R) (n : ℕ),
        Module.rankAtStalk M.carrier = Function.const (PrimeSpectrum R) n →
          ∃ h : Module.Invertible R (⋀[R]^n M.carrier),
            det (K0.mk M) =
              Additive.ofMul (@CommRing.Pic.mk R (⋀[R]^n M.carrier) inferInstance
                inferInstance inferInstance h) := by
  refine ⟨determinantHom, fun M n hn ↦ ?_⟩
  have e : module (R := R) (M := M.carrier) ≃ₗ[R] ↥(⋀[R]^n M.carrier) :=
    LinearEquiv.ofEq _ _ (submodule_eq_exteriorPower n hn)
  let := ProjectiveDeterminant.invertible (R := R) (M := M.carrier)
  let h : Module.Invertible R (⋀[R]^n M.carrier) := Module.Invertible.congr e
  refine ⟨h, ?_⟩
  rw [determinantHom_mk]
  exact detClass_eq_of_linearEquiv M _ e
