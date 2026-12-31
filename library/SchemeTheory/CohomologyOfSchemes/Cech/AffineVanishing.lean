/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Cech/AffineVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.EpiMono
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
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
public import Preliminaries.Categories.CechReindex
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing

/-!
# Cohomology of quasi-coherent modules on affine opens

`DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen`: the cohomology of a quasi-coherent module on
an affine open of a scheme vanishes in positive degrees.

## References

* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex

universe t t' v u

namespace DCAG.Cohomology.Cech

open DCAG.Cohomology.Basis DCAG.CategoryTheory

variable {X : Scheme.{u}}

/-- A finite intersection of basic opens of an affine open is affine. -/
private theorem iInf_basicOpen_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U) {n m : ℕ}
    (g : Fin n → Γ(X, U)) (s : Fin (m + 1) → Fin n) :
    IsAffineOpen (⨅ k, X.basicOpen (g (s k))) := by
  rw [← basicOpen_tupleProd g s]
  exact hU.basicOpen _

variable (X)

/-- The coverings of an affine open `U` by the basic opens of a finite family of sections over `U`
that generates the unit ideal. -/
private def standardCovers : Set (OpenCover ↥X) :=
  {W | IsAffineOpen W.carrier ∧ ∃ (n : ℕ) (g : Fin n → Γ(X, W.carrier)) (e : W.ι ≃ Fin n),
    PrimeSpectrum.IsStandardOpenCoverOfSpectrum g ∧ W.obj = fun i ↦ X.basicOpen (g (e i))}

variable {X} in
/-- The finite intersections of members of a standard covering are affine. -/
private theorem affineOpens_of_mem_standardCovers (C : OpenCover X) (hC : C ∈ standardCovers X) :
    C.carrier ∈ X.affineOpens ∧ (∀ i, C.obj i ∈ X.affineOpens) ∧
      ∀ (q : ℕ) (s : Fin (q + 1) → C.ι), (⨅ k, C.obj (s k)) ∈ X.affineOpens := by
  obtain ⟨hV, n, g, e, hg, hobj⟩ := hC
  rw [hobj]
  exact ⟨hV, fun i => hV.basicOpen _, fun q s => iInf_basicOpen_isAffineOpen hV g fun k => e (s k)⟩

/-- Every open covering of an affine open is refined by a standard one. -/
private theorem exists_standardCover_refines (U : X.Opens) (hU : IsAffineOpen U)
    (V : OpenCover ↥X) (hV : V.carrier = U) :
    ∃ W ∈ standardCovers X, W.carrier = U ∧ W.Refines V := by
  classical
  set S : Set Γ(X, U) := {f | ∃ j, X.basicOpen f ≤ V.obj j}
  have hcover : U ≤ ⨆ f : S, X.basicOpen (f : Γ(X, U)) := by
    intro x hx
    have hxV : x ∈ ⨆ j, V.obj j := by rw [V.iSup_eq, hV]; exact hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxV
    obtain ⟨f, hf₁, hf₂⟩ := hU.exists_basicOpen_le (⟨x, hj⟩ : V.obj j) hx
    exact Opens.mem_iSup.mpr ⟨⟨f, ⟨j, hf₁⟩⟩, hf₂⟩
  obtain ⟨t, htS, ht⟩ :=
    (Ideal.span_eq_top_iff_finite S).mp (hU.self_le_iSup_basicOpen_iff.mp hcover)
  set g : Fin t.card → Γ(X, U) := fun i ↦ (t.equivFin.symm i : Γ(X, U))
  have hmem : ∀ i, g i ∈ t := fun i ↦ (t.equivFin.symm i).2
  have hrange : Set.range g = (t : Set Γ(X, U)) :=
    (EquivLike.range_comp (Subtype.val : t → Γ(X, U)) t.equivFin.symm).trans Subtype.range_coe
  have hgstd : PrimeSpectrum.IsStandardOpenCoverOfSpectrum g :=
    show ⨆ i, PrimeSpectrum.basicOpen (g i) = PrimeSpectrum.basicOpen (1 : Γ(X, U)) from
      (PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (hrange ▸ ht)).trans
        PrimeSpectrum.basicOpen_one.symm
  refine ⟨{ ι := ULift.{u} (Fin t.card)
            carrier := U
            obj := fun i ↦ X.basicOpen (g i.down)
            iSup_eq := ?_ },
          ⟨hU, t.card, g, Equiv.ulift, hgstd, rfl⟩, rfl, hV.symm, fun i ↦ ?_⟩
  · refine le_antisymm (iSup_le fun i ↦ X.basicOpen_le _) ?_
    refine le_trans (hU.self_le_iSup_basicOpen_iff.mpr (hrange ▸ ht)) (iSup_le ?_)
    rintro ⟨f, hf⟩
    obtain ⟨i, rfl⟩ : ∃ i, g i = f := hf
    exact le_iSup_of_le (ULift.up i) le_rfl
  · exact htS (hmem i.down)

/-- The Čech cohomology of a quasi-coherent module for a standard covering of an affine open
vanishes in positive degrees. -/
private theorem cechCohomologyIsZero_of_mem_standardCovers (F : X.Modules) [F.IsQuasicoherent]
    {W : OpenCover ↥X} (hW : W ∈ standardCovers X) (p : ℕ) (hp : 0 < p) :
    CechCohomologyIsZero.{u, u, u} X.ringCatSheaf F W p := by
  obtain ⟨hU, n, g, e, hgstd, hobj⟩ := hW
  change IsZero (((cechComplexFunctor W.obj).obj
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj).homology p)
  rw [hobj]
  exact CechReindex.isZero_homology_of_reindex (fun i : Fin n ↦ X.basicOpen (g i)) _ e p
    (Cech.isZero_cechCohomology_of_isStandardOpenCover X F W.carrier hU g hgstd p hp)

/-- **Stacks 01XB.** The cohomology of a quasi-coherent module on an affine open of a scheme
vanishes in positive degrees. -/
@[stacks 01XB, ega "III 1.3.1" "more general", ega "I 5.1.9.2" "more general", ega "II 5.2.4"]
theorem isZero_hgroup_of_isAffineOpen (X : Scheme.{u}) (F : X.Modules)
    [F.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) (p : ℕ) (hp : 0 < p) :
    IsZero (Hgroup X.ringCatSheaf U p F) :=
  DCAG.Cohomology.BasisCycles.isZero_hgroup_of_cech_isZero_on_basis X.ringCatSheaf F
    X.affineOpens X.isBasis_affineOpens (standardCovers X)
    affineOpens_of_mem_standardCovers
    (fun V hV W hWV => exists_standardCover_refines X V hV W hWV)
    (fun _ hC => cechCohomologyIsZero_of_mem_standardCovers X F hC) U hU p hp

/-- The cohomology of a quasi-coherent module on an affine scheme vanishes in positive degrees. -/
theorem isZero_hgroup_of_isAffine (X : Scheme.{u}) [IsAffine X] (F : X.Modules)
    [F.IsQuasicoherent] (p : ℕ) (hp : 0 < p) : IsZero (Hgroup X.ringCatSheaf ⊤ p F) :=
  isZero_hgroup_of_isAffineOpen X F ⊤ (isAffineOpen_top X) p hp

end DCAG.Cohomology.Cech

end
