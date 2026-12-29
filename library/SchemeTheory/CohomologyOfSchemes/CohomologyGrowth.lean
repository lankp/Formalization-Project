/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CohomologyOfSheaves.AmpleDegreeCriterion.CohomologyBridge
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CompatibilityWithRestriction
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces
public import Preliminaries.CohomologyOnSites.CohomologyGlobalSectionScalar.Basic
public import Preliminaries.CommutativeAlgebra.PolynomialGrowth.ForwardDifference
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.SitesAndSheaves.GlobalSections.CohomologyAtTheTerminalObject
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.GenusZeroPositiveDegree.PlaneConic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import SchemeTheory.CohomologyOfSchemes.CohomologyShortExact
public import SchemeTheory.CohomologyOfSchemes.ConfinedDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.CurveTensorEulerUnit.IntegralDevissage
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.FieldExtension
public import SchemeTheory.CohomologyOfSchemes.FullSupport.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IdealPushforwardCriterion
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.Coproduct
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericIdealCoproduct
public import SchemeTheory.CohomologyOfSchemes.IrreducibleSupportCriterion
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowTwist
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.CohomologyOfSchemes.SchemeOpenRestriction.Basic
public import SchemeTheory.CohomologyOfSchemes.Segre.ChartSurjective
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.CartierDivisorTensor
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.Divisors.TorsionFreeCoherent
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleCohomology.ProperCohomologicalDimension.Dimension
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.FreeMap
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import SchemeTheory.MorphismsOfSchemes.HProjectiveProper.Basic
public import SchemeTheory.MorphismsOfSchemes.Integral.PreimageDimension
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.DenseOpen
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.MorphismsOfSchemes.Support.Functoriality
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationExtension
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import SchemeTheory.PropertiesOfSchemes.PowerFamilyBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Varieties.ComponentDegreeReduction.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Reduced
public import SchemeTheory.Varieties.Curve.ProjectiveCompletion
public import SchemeTheory.Varieties.Defs.Dimension.Zero
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.NumericalIntersections.PositivityZeroDim
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport

/-!
# Growth of the cohomology of the twists of a coherent module

Let $X$ be a proper scheme over a field $k$, $L$ an invertible module and $F$ a coherent module
whose support has dimension at most $d$.  Then $\dim_k H^p(X, F \otimes L^{\otimes m}) = O(m^d)$
as $m \to \infty$, for every $p$: the coherent case of [Lan26l, Lemma 5.4].

## Main definitions

* `AlgebraicGeometry.finrankCohomologyTwist`: the dimension $h^p(X, G \otimes L^{\otimes m})$,
  for AxiomMath's `AlgebraicGeometry.twistedSheaf`.
* `AlgebraicGeometry.twistedSheafIsoTensorPowModule`: the comparison of that twist with the
  tensor product with `DCAG.Ample.tensorPowModule X L m`.

## Main results

* `AlgebraicGeometry.isBigO_finrank_cohomologyOverField_tensorPow`: the bound, for the twists
  $F \otimes L^{\otimes m}$ written with `DCAG.Ample.tensorPowModule`.
* `AlgebraicGeometry.isBigO_finrankCohomologyTwist`: the same for `twistedSheaf`.

## Implementation notes

The filtration of a coherent module with quotients $i_*\mathcal{I}$, for nonzero ideal sheaves on
integral closed subschemes, is Stacks, Tag 01YF. On an integral proper scheme $Z$ the bound is
[Deb01, Proposition 1.31 (a)], in two steps.

* Let $F$ be a torsion-free coherent module, for instance $\mathcal{I}$.  It is free of some rank
  $r$ over a dense open subset, hence embeds in $\mathcal{K}_Z^r$, and $G = F \cap \mathcal{O}_Z^r$
  has exact sequences $0 \to G \to F \to G_1 \to 0$ and $0 \to G \to \mathcal{O}_Z^r \to G_2 \to 0$,
  where $G_1$ and $G_2$ have support of smaller dimension
  (`AlgebraicGeometry.exists_mono_mono_free_of_isTorsionFree`).
* A regular meromorphic section of the invertible module (Tag 02OZ) gives ideals $\mathcal{I}_1$,
  $\mathcal{I}_2$ with $\mathcal{I}_1 \otimes L \cong \mathcal{I}_2$ and the two exact sequences of
  Tag 02P2, whose cokernels have support of smaller dimension, whence
  $h^p(L^{\otimes (m+1)}) \leq h^p(L^{\otimes m}) + O(m^{d-1})$, and the bound by summation.

For $d = 0$ the twists of a module are isomorphic to it (Tag 0AYT).

The statement for $X$ is that for its base change to an algebraic closure of $k$ (Tag 02KH).

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 5.4.
* [Deb01] O. Debarre, *Higher-dimensional algebraic geometry*, Theorem 1.5 and Proposition 1.31.
* [GW20] U. Görtz, T. Wedhorn, *Algebraic geometry I*, Proposition 11.27.
* [Laz04] R. Lazarsfeld, *Positivity in algebraic geometry I*, Example 1.2.33, Remarks 1.2.37
  and 1.2.38.
* [Stacks Project, Tags 01YF, 02KH, 02OZ, 02P2, 0AYT](https://stacks.math.columbia.edu)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Asymptotics Filter
open DCAG.AlgebraicGeometry.IrreducibleDevissage DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : Fin 1 → X.Modules) [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- The dimension $h^p(X, G \otimes L^{\otimes m})$ of the cohomology of the `m`-th twist of a
module `G` by an invertible module, the twist being AxiomMath's `AlgebraicGeometry.twistedSheaf`
for a family of one invertible module.  An abbreviation: the statements about it are statements
about `Module.finrank`, and unfold to them. -/
noncomputable abbrev finrankCohomologyTwist (G : X.Modules) (p m : ℕ) : ℕ :=
  Module.finrank k (cohomologyOverField k f (twistedSheaf G L fun _ ↦ (m : ℤ)) p)

/-- Isomorphic modules have twists with cohomology of the same dimension. -/
theorem finrankCohomologyTwist_eq_of_iso {G G' : X.Modules} (e : G ≅ G') (p m : ℕ) :
    finrankCohomologyTwist k f L G p m = finrankCohomologyTwist k f L G' p m :=
  finrank_cohomologyOverField_eq_of_iso k f (twistedSheafIsoOfIso L e _) p

/-- Raising the exponent of the twist by one is twisting the module once:
$h^p(G \otimes L^{\otimes (m+1)}) = h^p((G \otimes L) \otimes L^{\otimes m})$. -/
theorem finrankCohomologyTwist_succ (G : X.Modules) (p m : ℕ) :
    finrankCohomologyTwist k f L G p (m + 1) =
      finrankCohomologyTwist k f L
        (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
          Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
            X.ringCatSheaf.2⟩).obj G).obj (L 0)) p m := by
  have hupd : (fun _ : Fin 1 ↦ ((m + 1 : ℕ) : ℤ)) =
      Function.update (fun _ : Fin 1 ↦ (m : ℤ)) 0 ((m : ℤ) + 1) := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
    exact Nat.cast_succ m
  unfold finrankCohomologyTwist
  rw [hupd]
  exact finrank_cohomologyOverField_eq_of_iso k f
    (twistedSheafUpdateIso G L _ 0 ≪≫ (twistedSheafTensorIso L G _ 0).symm) p

section ShortExact

variable {S : ShortComplex X.Modules}

/-- The twist of a coherent module, as the value of the twisting functor, is coherent. -/
private theorem isCoherent_twistedSheafFunctor_obj (G : X.Modules) [G.IsCoherent]
    (n : Fin 1 → ℤ) : SheafOfModules.IsCoherent ((twistedSheafFunctor L n).obj G) := by
  rw [twistedSheafFunctor_obj]
  exact twistedSheaf_isCoherent G L n

/-- The dimension of the cohomology of a twist, with the twist written as the value of the
twisting functor. -/
private theorem finrank_twistedSheafFunctor_obj (G : X.Modules) (p m : ℕ) :
    Module.finrank k (cohomologyOverField k f ((twistedSheafFunctor L fun _ ↦ (m : ℤ)).obj G) p) =
      finrankCohomologyTwist k f L G p m :=
  finrank_cohomologyOverField_eq_of_iso k f (twistedSheafFunctorObjIso L _ G) p

variable [IsProper f]

/-- For a short exact sequence of coherent modules on a proper `k`-scheme,
$h^p(F_2 \otimes L^{\otimes m}) \leq h^p(F_1 \otimes L^{\otimes m}) +
h^p(F_3 \otimes L^{\otimes m})$. -/
theorem finrankCohomologyTwist_le_add_of_shortExact (hS : S.ShortExact) [S.X₁.IsCoherent]
    [S.X₃.IsCoherent] (p m : ℕ) :
    finrankCohomologyTwist k f L S.X₂ p m ≤
      finrankCohomologyTwist k f L S.X₁ p m + finrankCohomologyTwist k f L S.X₃ p m := by
  set T := S.map (twistedSheafFunctor L fun _ ↦ (m : ℤ))
  have : SheafOfModules.IsCoherent T.X₁ :=
    isCoherent_twistedSheafFunctor_obj L S.X₁ fun _ ↦ (m : ℤ)
  have : SheafOfModules.IsCoherent T.X₃ :=
    isCoherent_twistedSheafFunctor_obj L S.X₃ fun _ ↦ (m : ℤ)
  have h := finrank_cohomologyOverField_le_add_of_shortExact k f
    (shortExact_map_twistedSheafFunctor L hS fun _ ↦ (m : ℤ)) p
  exact (finrank_twistedSheafFunctor_obj k f L S.X₂ p m).ge.trans (h.trans (add_le_add
    (finrank_twistedSheafFunctor_obj k f L S.X₁ p m).le
    (finrank_twistedSheafFunctor_obj k f L S.X₃ p m).le))

/-- For a short exact sequence of coherent modules on a proper `k`-scheme,
$h^0(F_1 \otimes L^{\otimes m}) \leq h^0(F_2 \otimes L^{\otimes m})$. -/
theorem finrankCohomologyTwist_zero_le_of_shortExact (hS : S.ShortExact) [S.X₂.IsCoherent]
    (m : ℕ) :
    finrankCohomologyTwist k f L S.X₁ 0 m ≤ finrankCohomologyTwist k f L S.X₂ 0 m := by
  set T := S.map (twistedSheafFunctor L fun _ ↦ (m : ℤ))
  have : SheafOfModules.IsCoherent T.X₂ :=
    isCoherent_twistedSheafFunctor_obj L S.X₂ fun _ ↦ (m : ℤ)
  have h := finrank_cohomologyOverField_X₁_zero_le_of_shortExact k f
    (shortExact_map_twistedSheafFunctor L hS fun _ ↦ (m : ℤ))
  exact (finrank_twistedSheafFunctor_obj k f L S.X₁ 0 m).ge.trans
    (h.trans (finrank_twistedSheafFunctor_obj k f L S.X₂ 0 m).le)

/-- For a short exact sequence of coherent modules on a proper `k`-scheme,
$h^{p+1}(F_1 \otimes L^{\otimes m}) \leq h^p(F_3 \otimes L^{\otimes m}) +
h^{p+1}(F_2 \otimes L^{\otimes m})$. -/
theorem finrankCohomologyTwist_succ_le_add_of_shortExact (hS : S.ShortExact) [S.X₂.IsCoherent]
    [S.X₃.IsCoherent] (p m : ℕ) :
    finrankCohomologyTwist k f L S.X₁ (p + 1) m ≤
      finrankCohomologyTwist k f L S.X₃ p m + finrankCohomologyTwist k f L S.X₂ (p + 1) m := by
  set T := S.map (twistedSheafFunctor L fun _ ↦ (m : ℤ))
  have : SheafOfModules.IsCoherent T.X₂ :=
    isCoherent_twistedSheafFunctor_obj L S.X₂ fun _ ↦ (m : ℤ)
  have : SheafOfModules.IsCoherent T.X₃ :=
    isCoherent_twistedSheafFunctor_obj L S.X₃ fun _ ↦ (m : ℤ)
  have h := finrank_cohomologyOverField_succ_le_add_of_shortExact k f
    (shortExact_map_twistedSheafFunctor L hS fun _ ↦ (m : ℤ)) p
  exact (finrank_twistedSheafFunctor_obj k f L S.X₁ (p + 1) m).ge.trans (h.trans (add_le_add
    (finrank_twistedSheafFunctor_obj k f L S.X₃ p m).le
    (finrank_twistedSheafFunctor_obj k f L S.X₂ (p + 1) m).le))

end ShortExact

/-- The cohomology of the twists of a module pushed forward along a closed immersion `i` is that
of the twists by the pulled back invertible module: $h^p(X, i_*N \otimes L^{\otimes m}) =
h^p(Z, N \otimes (i^*L)^{\otimes m})$. -/
theorem finrankCohomologyTwist_pushforward {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [∀ j, SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj (L j))] (N : Z.Modules) (p m : ℕ) :
    finrankCohomologyTwist k f L ((Scheme.Modules.pushforward i).obj N) p m =
      finrankCohomologyTwist k (i ≫ f) (fun j ↦ (Scheme.Modules.pullback i).obj (L j)) N p m :=
  (finrank_cohomologyOverField_eq_of_iso k f (pushforwardTwistedSheafIso i L N _) p).trans
    (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i f _ p).symm

/-- If the support of a coherent module `G` on a proper `k`-scheme has dimension zero, the
dimension of the cohomology of its twists does not depend on the twist. -/
theorem finrankCohomologyTwist_eq_twist_zero_of_natDimSupp_eq_zero [IsProper f] (G : X.Modules)
    [G.IsCoherent] (hG : natDimSupp G = 0) (p m : ℕ) :
    finrankCohomologyTwist k f L G p m = finrankCohomologyTwist k f L G p 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [finrankCohomologyTwist_succ, ← ih]
    exact finrankCohomologyTwist_eq_of_iso k f L
      (tensorInvertibleIso_of_natDimSupp k f G ‹_› hG (L 0) inferInstance) p m

section Growth

variable [IsProper f]

/-- **The difference inequality.**  Given short exact sequences $0 \to P \to G \to C \to 0$ and
$0 \to P \to G \otimes L \to C' \to 0$ of coherent modules on a proper `k`-scheme,
$h^p(G \otimes L^{\otimes (m+1)}) \leq h^p(G \otimes L^{\otimes m}) +
h^p(C' \otimes L^{\otimes m}) + h^{p-1}(C \otimes L^{\otimes m})$, the last term being absent
for $p = 0$. -/
private theorem finrankCohomologyTwist_succ_le_of_differenceSequences (G : X.Modules)
    {S T : ShortComplex X.Modules} (hS : S.ShortExact) (hT : T.ShortExact) [S.X₂.IsCoherent]
    [S.X₃.IsCoherent] [T.X₁.IsCoherent] [T.X₃.IsCoherent] (eS : S.X₂ ≅ G)
    (eT : T.X₂ ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        X.ringCatSheaf.2⟩).obj G).obj (L 0)) (e : S.X₁ ≅ T.X₁) (p m : ℕ) :
    finrankCohomologyTwist k f L G p (m + 1) ≤ finrankCohomologyTwist k f L G p m +
      (finrankCohomologyTwist k f L T.X₃ p m +
        p.casesOn 0 fun q ↦ finrankCohomologyTwist k f L S.X₃ q m) := by
  have h₁ := finrankCohomologyTwist_le_add_of_shortExact k f L hT p m
  rw [finrankCohomologyTwist_eq_of_iso k f L eT, ← finrankCohomologyTwist_succ,
    ← finrankCohomologyTwist_eq_of_iso k f L e] at h₁
  cases p with
  | zero =>
    have h₂ := finrankCohomologyTwist_zero_le_of_shortExact k f L hS m
    rw [finrankCohomologyTwist_eq_of_iso k f L eS] at h₂
    lia
  | succ q =>
    have h₂ := finrankCohomologyTwist_succ_le_add_of_shortExact k f L hS q m
    rw [finrankCohomologyTwist_eq_of_iso k f L eS] at h₂
    lia

/-- The statement of the induction on the dimension: on every proper `k`-scheme, the cohomology
of the twists of a coherent module with support of dimension at most `d` grows like $O(m^d)$. -/
private def TwistGrowthBound (d : ℕ) : Prop :=
  ∀ {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsProper g] (M : Fin 1 → Y.Modules)
    [∀ i, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (M i)] (N : Y.Modules)
    [N.IsCoherent], natDimSupp N ≤ d → ∀ p : ℕ,
      (fun m : ℕ ↦ (finrankCohomologyTwist k g M N p m : ℝ)) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ d

/-- The value of `AlgebraicGeometry.natDimSupp`: the Krull dimension of the support, with the value
$0$ for the empty support. -/
private theorem natDimSupp_eq_toNat (F : X.Modules) :
    natDimSupp F = ((topologicalKrullDim (SheafOfModules.supp F)).unbotD 0).toNat := rfl

/-- `AlgebraicGeometry.natDimSupp` depends only on the support. -/
private theorem natDimSupp_eq_of_supp_eq {F G : X.Modules}
    (h : SheafOfModules.supp F = SheafOfModules.supp G) : natDimSupp F = natDimSupp G := by
  rw [natDimSupp_eq_toNat, natDimSupp_eq_toNat, h]

/-- `AlgebraicGeometry.natDimSupp` vanishes on a module with empty support. -/
private theorem natDimSupp_eq_zero_of_supp_eq_empty {F : X.Modules}
    (h : SheafOfModules.supp F = ∅) : natDimSupp F = 0 := by
  rw [natDimSupp_eq_toNat, (topologicalKrullDim_supp_eq_bot_iff F).2 h]
  simp

include k f in
/-- On a proper `k`-scheme, `AlgebraicGeometry.natDimSupp` is monotone in the support. -/
private theorem natDimSupp_le_of_supp_subset {F G : X.Modules}
    (h : SheafOfModules.supp F ⊆ SheafOfModules.supp G) : natDimSupp F ≤ natDimSupp G := by
  by_cases hF : SheafOfModules.supp F = ∅
  · rw [natDimSupp_eq_zero_of_supp_eq_empty hF]
    exact Nat.zero_le _
  · have hG : SheafOfModules.supp G ≠ ∅ := fun hG ↦ hF (Set.subset_empty_iff.1 (hG ▸ h))
    have key := topologicalKrullDim_le_of_subset h
    rw [← coe_natDimSupp_eq k f F hF, ← coe_natDimSupp_eq k f G hG] at key
    exact_mod_cast key

variable {d : ℕ}

/-- The step of the induction from two difference sequences whose third terms have support of
dimension at most `d`. -/
private theorem isBigO_finrankCohomologyTwist_of_differenceSequences
    (ih : TwistGrowthBound k d) (G : X.Modules) {S T : ShortComplex X.Modules}
    (hS : S.ShortExact) (hT : T.ShortExact) [S.X₂.IsCoherent] [S.X₃.IsCoherent]
    [T.X₁.IsCoherent] [T.X₃.IsCoherent] (eS : S.X₂ ≅ G)
    (eT : T.X₂ ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        X.ringCatSheaf.2⟩).obj G).obj (L 0)) (e : S.X₁ ≅ T.X₁) (hS₃ : natDimSupp S.X₃ ≤ d)
    (hT₃ : natDimSupp T.X₃ ≤ d) (p : ℕ) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L G p m : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  refine isBigO_pow_succ_of_le_add (c := fun m ↦ ((finrankCohomologyTwist k f L T.X₃ p m +
    p.casesOn 0 fun q ↦ finrankCohomologyTwist k f L S.X₃ q m : ℕ) : ℝ))
    (fun m ↦ Nat.cast_nonneg _) ?_ fun m ↦ ?_
  · cases p with
    | zero => simpa using ih f L T.X₃ hT₃ 0
    | succ q =>
      simp only [Nat.cast_add]
      exact (ih f L T.X₃ hT₃ (q + 1)).add (ih f L S.X₃ hS₃ q)
  · exact_mod_cast finrankCohomologyTwist_succ_le_of_differenceSequences k f L G hS hT eS eT e p m

/-- **[Deb01, Proposition 1.31 (a)], the structure sheaf of an integral scheme.**  Assume the bound
in dimension at most `d` (`TwistGrowthBound k d`).  On an integral proper `k`-scheme `X` of nonzero
dimension at most `d + 1`, $h^p(X, L^{\otimes m}) = O(m^{d+1})$: a regular meromorphic section of
`L` (Stacks, Tag 02OZ) gives the two exact sequences of Tag 02P2, with third terms of support of
dimension at most `d`. -/
private theorem isBigO_finrankCohomologyTwist_unit_of_isIntegral (ih : TwistGrowthBound k d)
    [IsIntegral X] (h₀ : natDimSupp (SheafOfModules.unit X.ringCatSheaf) ≠ 0)
    (hd : natDimSupp (SheafOfModules.unit X.ringCatSheaf) ≤ d + 1) (p : ℕ) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L (SheafOfModules.unit X.ringCatSheaf) p m : ℝ))
      =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hX : HasNoEmbeddedPoints X := PlaneConic.hasNoEmbeddedPoints_of_isIntegral X
  have hcoh : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsCoherent :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isCoherent_unit X
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_hasNoEmbeddedPoints X hX (L 0)
  obtain ⟨S, T, hS, hT, -, cS₂, cS₃, cT₁, -, cT₃, ⟨eS⟩, ⟨eT⟩, ⟨e⟩, -, -, hdS, hdT⟩ :=
    exists_differenceSequences_of_supp_eq_univ k f (L 0) _ hcoh h₀ hX (supp_unit_eq_univ X) s hs
  have : S.X₂.IsCoherent := cS₂
  have : S.X₃.IsCoherent := cS₃
  have : T.X₁.IsCoherent := cT₁
  have : T.X₃.IsCoherent := cT₃
  exact isBigO_finrankCohomologyTwist_of_differenceSequences k f L ih _ hS hT eS eT e
    (by lia) (by lia) p

/-- **[Deb01, proof of Theorem 1.5, reduction to the structure sheaf]**: assume the bound in
dimension at most `d` (`TwistGrowthBound k d`).  On an integral proper `k`-scheme of nonzero
dimension at most `d + 1`, the cohomology of the twists of a finite free module grows like
$O(m^{d+1})$. -/
private theorem isBigO_finrankCohomologyTwist_free (ih : TwistGrowthBound k d) [IsIntegral X]
    (h₀ : natDimSupp (SheafOfModules.unit X.ringCatSheaf) ≠ 0)
    (hd : natDimSupp (SheafOfModules.unit X.ringCatSheaf) ≤ d + 1) (r p : ℕ) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L
      (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r))) p m : ℝ)) =O[atTop]
        fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  induction r with
  | zero =>
    let E : X.Modules := SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin 0))
    have : E.IsCoherent := isCoherent_free_ulift 0
    have hE := natDimSupp_eq_zero_of_supp_eq_empty (F := E)
      (_root_.SheafOfModules.supp_eq_empty_of_isZero
        (SheafOfModules.isZero_free_of_isEmpty (ULift.{u} (Fin 0))))
    exact (ih f L E (hE.le.trans (Nat.zero_le d)) p).trans (isBigO_natCast_pow_pow_succ d)
  | succ r hr =>
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let E : X.Modules := SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r))
    let S : ShortComplex X.Modules := .mk (biprod.inl : O ⟶ O ⊞ E) biprod.snd (by simp)
    have : S.X₁.IsCoherent := DCAG.AlgebraicGeometry.CoherentTFAE.isCoherent_unit X
    have : S.X₃.IsCoherent := isCoherent_free_ulift r
    exact (IsBigO.natCast_of_le_add (fun m ↦ finrankCohomologyTwist_le_add_of_shortExact k f L
      (ShortComplex.Splitting.ofHasBinaryBiproduct O E).shortExact p m)
        (isBigO_finrankCohomologyTwist_unit_of_isIntegral k f L ih h₀ hd p) hr).congr_left fun m ↦
          congrArg Nat.cast (finrankCohomologyTwist_eq_of_iso k f L (freeSuccIso X r) p m).symm

include k f in
/-- Let $g \colon M \to N$ be a morphism of coherent modules on an integral proper `k`-scheme of
nonzero dimension at most `d + 1`.  If the support of its cokernel does not meet a dense open
subset, the cokernel is coherent (AxiomMath's `SheafOfModules.cokernel_isCoherent`, Stacks, Tag
01BY) with support of dimension at most `d`. -/
private theorem isCoherent_cokernel_and_natDimSupp_le_of_disjoint [IsIntegral X]
    {M N : X.Modules} [M.IsCoherent] [N.IsCoherent] (g : M ⟶ N) {U : X.Opens}
    (hU : genericPoint X ∈ U) (hg : Disjoint (SheafOfModules.supp (cokernel g)) U)
    (h₀ : natDimSupp (SheafOfModules.unit X.ringCatSheaf) ≠ 0)
    (hd : natDimSupp (SheafOfModules.unit X.ringCatSheaf) ≤ d + 1) :
    (cokernel g).IsCoherent ∧ natDimSupp (cokernel g) ≤ d := by
  have hC : (cokernel g).IsCoherent := SheafOfModules.cokernel_isCoherent g
  have := hC.isFiniteType
  exact ⟨hC, Nat.lt_succ_iff.1 <|
    (natDimSupp_lt_natDimSupp_of_isNowhereDense_of_supp_eq_univ k f
      (SheafOfModules.unit X.ringCatSheaf) (cokernel g) hC (supp_unit_eq_univ X)
      (DCAG.EtaleCohomology.isNowhereDense_of_isClosed_of_ne_univ
        (SheafOfModules.isClosed_supp _) fun h ↦
          Set.disjoint_left.1 hg (h ▸ Set.mem_univ (genericPoint X)) hU) h₀).trans_le hd⟩

/-- **[Deb01, Proposition 1.31 (a)], a torsion-free sheaf on an integral scheme.**  Assume the bound
in dimension at most `d` (`TwistGrowthBound k d`).  On an integral proper `k`-scheme `X` of nonzero
dimension at most `d + 1`, the cohomology of the twists of a torsion-free coherent module `F` grows
like $O(m^{d+1})$: in the exact sequences $0 \to G \to F \to G_1 \to 0$ and $0 \to G \to
\mathcal{O}_X^r \to G_2 \to 0$ of [Deb01, (1.1)] (`exists_mono_mono_free_of_isTorsionFree`) the
supports of $G_1$ and $G_2$ have dimension at most `d`, and the bound holds for $\mathcal{O}_X^r$.
-/
private theorem isBigO_finrankCohomologyTwist_of_isTorsionFree (ih : TwistGrowthBound k d)
    [IsIntegral X] (F : X.Modules) [F.IsCoherent] (hF : IsTorsionFree F)
    (h₀ : natDimSupp (SheafOfModules.unit X.ringCatSheaf) ≠ 0)
    (hd : natDimSupp (SheafOfModules.unit X.ringCatSheaf) ≤ d + 1) (p : ℕ) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L F p m : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨r, G, hG, i, j, U, hU, hi, hj, h₁, h₂⟩ := exists_mono_mono_free_of_isTorsionFree F hF
  let E : X.Modules := SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r))
  have hE : E.IsCoherent := isCoherent_free_ulift r
  obtain ⟨_, hd₁⟩ := isCoherent_cokernel_and_natDimSupp_le_of_disjoint k f i hU h₁ h₀ hd
  obtain ⟨_, hd₂⟩ := isCoherent_cokernel_and_natDimSupp_le_of_disjoint k f j hU h₂ h₀ hd
  have hS₁ := ShortComplex.shortExact_mk_cokernel_π i
  have hS₂ := ShortComplex.shortExact_mk_cokernel_π j
  have hO := isBigO_finrankCohomologyTwist_free k f L ih h₀ hd r
  have hGrowth : (fun m : ℕ ↦ (finrankCohomologyTwist k f L G p m : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
    cases p with
    | zero =>
      exact (IsBigO.of_bound 1 (Eventually.of_forall fun m ↦ by
        simpa using finrankCohomologyTwist_zero_le_of_shortExact k f L hS₂ m)).trans (hO 0)
    | succ q =>
      exact IsBigO.natCast_of_le_add
        (fun m ↦ finrankCohomologyTwist_succ_le_add_of_shortExact k f L hS₂ q m)
        ((ih f L (cokernel j) hd₂ q).trans (isBigO_natCast_pow_pow_succ d)) (hO (q + 1))
  exact IsBigO.natCast_of_le_add (fun m ↦ finrankCohomologyTwist_le_add_of_shortExact k f L hS₁ p m)
    hGrowth ((ih f L (cokernel i) hd₁ p).trans (isBigO_natCast_pow_pow_succ d))

/-- The bound in dimension at most `d` (`TwistGrowthBound k d`) implies the bound
$O(m^{d+1})$ for a nonzero coherent ideal sheaf `I` on an integral proper `k`-scheme, with support
of nonzero dimension at most `d + 1`: an ideal sheaf on an integral scheme is torsion free, and
`isBigO_finrankCohomologyTwist_of_isTorsionFree` applies. -/
private theorem isBigO_finrankCohomologyTwist_ideal_of_isIntegral (ih : TwistGrowthBound k d)
    [IsIntegral X] (I : (SheafOfModules.unit X.ringCatSheaf).Submodule)
    [(I.toSheafOfModules : X.Modules).IsCoherent]
    (hne : ¬ IsZero (I.toSheafOfModules : X.Modules))
    (h₀ : natDimSupp (I.toSheafOfModules : X.Modules) ≠ 0)
    (hd : natDimSupp (I.toSheafOfModules : X.Modules) ≤ d + 1) (p : ℕ) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L (I.toSheafOfModules : X.Modules) p m : ℝ))
      =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  have hq : (I.toSheafOfModules : X.Modules).IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have hdim := natDimSupp_eq_of_supp_eq
    ((DCAG.AlgebraicGeometry.FullSupport.supp_eq_univ_of_not_isZero I hq hne).trans
      (supp_unit_eq_univ X).symm)
  exact isBigO_finrankCohomologyTwist_of_isTorsionFree k f L ih _
    (isTorsionFree_toSheafOfModules isTorsionFree_unit I) (fun h ↦ h₀ (hdim.trans h))
    (hdim.symm.le.trans hd) p

omit [IsProper f] in
/-- If the invertible module $L$ on an integral scheme embeds in $\mathcal{K}_X$ with divisor $D$,
so that $L \cong \mathcal{O}_X(D)$, then
$G \otimes L^{\otimes m} \cong G \otimes \mathcal{O}_X(mD)$. -/
private theorem nonempty_twistedSheaf_iso_divisor [IsIntegral X] {D : X.CartierDivisor}
    {j : L 0 ⟶ (totalQuotientSheafAsModule X : X.Modules)} (hj : IsDivisorEmbedding j D)
    (G : X.Modules) (m : ℕ) :
    Nonempty (twistedSheaf G L (fun _ ↦ (m : ℤ)) ≅ Scheme.Modules.tensorObj G (m • D).sheaf) := by
  obtain ⟨_, h⟩ := hj.exists_tensorPower m
  obtain ⟨e⟩ := h.nonempty_iso
  exact ⟨((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
    Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
      X.ringCatSheaf.2⟩).obj G).mapIso e⟩

/-- **[Laz04, Example 1.2.33, Remarks 1.2.37 and 1.2.38].**  Assume the bound in dimension at
most `d` (`TwistGrowthBound k d`).  Let `I` be a nonzero coherent ideal sheaf on an integral proper
`k`-scheme `X`, with support of dimension at most `d + 1`, and `D` a Cartier divisor.
Then $\dim_k H^p(X, I \otimes \mathcal{O}_X(mD)) = O(m^{d+1})$ for every `p`. -/
private theorem isBigO_finrank_cohomologyOverField_divisor (ih : TwistGrowthBound k d)
    [IsIntegral X] (D : X.CartierDivisor) (I : (SheafOfModules.unit X.ringCatSheaf).Submodule)
    [(I.toSheafOfModules : X.Modules).IsCoherent]
    (hne : ¬ IsZero (I.toSheafOfModules : X.Modules))
    (hd : natDimSupp (I.toSheafOfModules : X.Modules) ≤ d + 1) (p : ℕ) :
    (fun m : ℕ ↦ (Module.finrank k (cohomologyOverField k f (Scheme.Modules.tensorObj
      (I.toSheafOfModules : X.Modules) (m • D).sheaf) p) : ℝ)) =O[atTop]
        fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  have (_ : Fin 1) : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 D.sheaf :=
    (isDivisorEmbedding_ι D).isInvertible.toAlgebraicGeometry
  have h : (fun m : ℕ ↦ (finrankCohomologyTwist k f (fun _ ↦ D.sheaf)
      (I.toSheafOfModules : X.Modules) p m : ℝ)) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
    by_cases h : natDimSupp (I.toSheafOfModules : X.Modules) ≤ d
    · exact (ih f _ _ h p).trans (isBigO_natCast_pow_pow_succ d)
    · exact isBigO_finrankCohomologyTwist_ideal_of_isIntegral k f _ ih I hne (by lia) hd p
  refine h.congr_left fun m ↦ congrArg Nat.cast ?_
  obtain ⟨e⟩ := nonempty_twistedSheaf_iso_divisor (fun _ ↦ D.sheaf) (isDivisorEmbedding_ι D)
    (I.toSheafOfModules : X.Modules) m
  exact finrank_cohomologyOverField_eq_of_iso k f e p

/-- The bound in dimension at most `d` (`TwistGrowthBound k d`) implies the bound $O(m^{d+1})$ for
the pushforward of a nonzero coherent ideal sheaf on an integral closed subscheme $i \colon Z \to
X$, if its support has dimension at most `d + 1`: there is a Cartier divisor $D$ on $Z$ with $i^*L
\cong \mathcal{O}_Z(D)$ ([GW20, Proposition 11.27]), and by the projection formula $H^p(X, i_*I
\otimes L^{\otimes m}) \cong H^p(Z, I \otimes \mathcal{O}_Z(mD))$. -/
private theorem isBigO_finrankCohomologyTwist_pushforward_ideal (ih : TwistGrowthBound k d)
    {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    [(I.toSheafOfModules : Z.Modules).IsCoherent]
    (hne : ¬ IsZero (I.toSheafOfModules : Z.Modules))
    (hd : natDimSupp ((Scheme.Modules.pushforward i).obj I.toSheafOfModules) ≤ d + 1) (p : ℕ) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L
      ((Scheme.Modules.pushforward i).obj I.toSheafOfModules) p m : ℝ)) =O[atTop]
        fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  have (j : Fin 1) : SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj (L j)) := SheafOfModules.isInvertible_pullback _ (L j)
  have hd := (natDimSupp_pushforward_of_isClosedImmersion i
    (I.toSheafOfModules : Z.Modules)).ge.trans hd
  obtain ⟨D, j, hj⟩ := exists_isDivisorEmbedding ((Scheme.Modules.pullback i).obj (L 0))
  refine (isBigO_finrank_cohomologyOverField_divisor k (i ≫ f) ih D I hne hd p).congr_left
    fun m ↦ congrArg Nat.cast ?_
  obtain ⟨e⟩ := nonempty_twistedSheaf_iso_divisor (fun a ↦ (Scheme.Modules.pullback i).obj (L a))
    hj (I.toSheafOfModules : Z.Modules) m
  exact (finrank_cohomologyOverField_eq_of_iso k (i ≫ f) e p).symm.trans
    (finrankCohomologyTwist_pushforward k f L i I.toSheafOfModules p m).symm

open DCAG.AlgebraicGeometry.CoherentDevissage DCAG.AlgebraicGeometry.CoherentSubquotients in
/-- The step along a filtration: if the cokernel of a monomorphism $g \colon M \to N$ of modules,
with $M$ coherent, is the pushforward of a nonzero ideal sheaf on an integral closed subscheme, and
the support of $N$ has dimension at most `d + 1`, the bound for $M$, with the bound in dimension
at most `d` (`TwistGrowthBound k d`), implies that for $N$. -/
private theorem isBigO_finrankCohomologyTwist_of_cokernel_iso (ih : TwistGrowthBound k d)
    {M N : X.Modules} [M.IsCoherent] (g : M ⟶ N) [Mono g] (hN : natDimSupp N ≤ d + 1)
    {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule)
    [(I.toSheafOfModules : Z.Modules).IsCoherent]
    (hne : ¬ IsZero (I.toSheafOfModules : Z.Modules))
    (e : cokernel g ≅ (Scheme.Modules.pushforward i).obj I.toSheafOfModules) (p : ℕ)
    (hM : (fun m : ℕ ↦ (finrankCohomologyTwist k f L M p m : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (d + 1)) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L N p m : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hC : (cokernel g).IsCoherent :=
    have := isCoherent_pushforward_of_isClosedImmersion i (I.toSheafOfModules : Z.Modules)
    isCoherent_of_iso e
  have hd : natDimSupp ((Scheme.Modules.pushforward i).obj I.toSheafOfModules) ≤ d + 1 := by
    rw [← natDimSupp_eq_of_supp_eq (SheafOfModules.supp_eq_of_iso e)]
    exact (natDimSupp_le_of_supp_subset k f
      (Scheme.Modules.supp_cokernel_subset_supp _)).trans hN
  exact IsBigO.natCast_of_le_add (fun m ↦ finrankCohomologyTwist_le_add_of_shortExact k f L
    (ShortComplex.shortExact_mk_cokernel_π g) p m) hM
    ((isBigO_finrankCohomologyTwist_pushforward_ideal k f L ih i I hne hd p).congr_left
      fun m ↦ congrArg Nat.cast (finrankCohomologyTwist_eq_of_iso k f L e p m).symm)

open DCAG.AlgebraicGeometry.CoherentDevissage in
/-- The step of the induction, from the bound in dimension at most `d` (`TwistGrowthBound k d`) to
supports of dimension at most `d + 1`: a coherent module has a finite filtration whose quotients are
pushforwards of nonzero ideal sheaves on integral closed subschemes (Stacks, Tag 01YF), and the
bound passes along the filtration by the long exact sequences of cohomology. -/
private theorem isBigO_finrankCohomologyTwist_of_twistGrowthBound (ih : TwistGrowthBound k d)
    (G : X.Modules) [G.IsCoherent] (hGd : natDimSupp G ≤ d + 1) (p : ℕ) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L G p m : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := IsNoetherian.mk
  obtain ⟨n, F, hF, h₀, hn, hcoh, hquot⟩ := exists_filtration_by_integral_ideal_pushforwards X G
  have key (j : Fin (n + 1)) : (fun m : ℕ ↦ (finrankCohomologyTwist k f L (F j : X.Modules) p m :
      ℝ)) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
    induction j using Fin.induction with
    | zero =>
      have := hcoh 0
      have hz : IsZero (F 0 : X.Modules) := h₀ ▸ (isZero_zero _).of_iso Subobject.botCoeIsoZero
      have hd := natDimSupp_eq_zero_of_supp_eq_empty
        (_root_.SheafOfModules.supp_eq_empty_of_isZero hz)
      exact (ih f L (F 0 : X.Modules) (hd.le.trans (Nat.zero_le d)) p).trans
        (isBigO_natCast_pow_pow_succ d)
    | succ j hj =>
      have := hcoh j.castSucc
      have := hcoh j.succ
      obtain ⟨Z, i, _, _, I, hI, hne, ⟨e⟩⟩ := hquot j
      exact isBigO_finrankCohomologyTwist_of_cokernel_iso k f L ih
        (Subobject.ofLE (F j.castSucc) (F j.succ) (hF j.castSucc_le_succ))
        ((natDimSupp_le_of_supp_subset k f (supp_subset_of_mono (F j.succ).arrow)).trans hGd)
        i I hne e p hj
  have : IsIso (F (Fin.last n)).arrow := by
    rw [hn]
    infer_instance
  exact (key (Fin.last n)).congr_left fun m ↦ congrArg Nat.cast
    (finrankCohomologyTwist_eq_of_iso k f L (asIso (F (Fin.last n)).arrow) p m)

omit [IsProper f] in
/-- On every proper `k`-scheme, the cohomology of the twists of a coherent module with support
of dimension at most `d` grows like $O(m^d)$. -/
private theorem twistGrowthBound (d : ℕ) : TwistGrowthBound k d := by
  induction d with
  | zero =>
    intro Y g _ M _ N _ hN p
    refine (isBigO_const_const (finrankCohomologyTwist k g M N p 0 : ℝ) one_ne_zero atTop).congr
      (fun m ↦ ?_) fun m ↦ (pow_zero _).symm
    rw [finrankCohomologyTwist_eq_twist_zero_of_natDimSupp_eq_zero k g M N (Nat.le_zero.1 hN) p m]
  | succ d ih =>
    intro Y g _ M _ N _ hN p
    exact isBigO_finrankCohomologyTwist_of_twistGrowthBound k g M ih N hN p

/-! ### Extension of scalars to an algebraic closure -/

/-- The inverse image of a twist is the twist of the inverse image by the inverse image of the
invertible module. -/
noncomputable def pullbackTwistedSheafIso {Y : Scheme.{u}} (g : Y ⟶ X)
    [∀ i, SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      ((Scheme.Modules.pullback g).obj (L i))] (G : X.Modules) (n : Fin 1 → ℤ) :
    (Scheme.Modules.pullback g).obj (twistedSheaf G L n) ≅
      twistedSheaf ((Scheme.Modules.pullback g).obj G)
        (fun i ↦ (Scheme.Modules.pullback g).obj (L i)) n :=
  (DCAG.PullbackTensorIso.pullbackTensorIso g.toLRSHom.toShHom).app (G, _) ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ Y.presheaf (forget₂ CommRingCat RingCat)
        Y.ringCatSheaf.2⟩).obj ((Scheme.Modules.pullback g).obj G)).mapIso
      (Scheme.Modules.pullbackTensorPowerIntIso g (L 0) (n 0))

/-- **The dimensions of the cohomology groups of the twists are unchanged by extension of the base
field**, by flat base change (Stacks, Tag 02KH). -/
theorem finrankCohomologyTwist_baseChange (K : Type u) [Field K] [Algebra k K]
    (G : X.Modules) [G.IsCoherent] (p m : ℕ) :
    haveI (i : Fin 1) := SheafOfModules.isInvertible_pullback
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (L i)
    finrankCohomologyTwist K (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (fun i ↦ (Scheme.Modules.pullback (pullback.fst f _)).obj (L i))
        ((Scheme.Modules.pullback (pullback.fst f _)).obj G) p m =
      finrankCohomologyTwist k f L G p m := by
  have (i : Fin 1) := SheafOfModules.isInvertible_pullback
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) (L i)
  have : (twistedSheaf G L fun _ ↦ (m : ℤ)).IsCoherent := twistedSheaf_isCoherent G L _
  have : (twistedSheaf G L fun _ ↦ (m : ℤ)).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  exact (finrank_cohomologyOverField_eq_of_iso K _ (pullbackTwistedSheafIso L _ G _) p).symm.trans
    (finrank_cohomologyOverField_baseChange_field k K _ _ f (IsPullback.of_hasPullback f _) _ p)

omit [IsProper f] in
/-- **The dimension of the support is not increased by an algebraic extension of the base field**:
the support of the inverse image is the inverse image of the support (Stacks, Tag 056J), and the
projection $X_K \to X$ is integral. -/
theorem topologicalKrullDim_supp_pullback_le (K : Type u) [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] (G : X.Modules) [G.IsCoherent] :
    topologicalKrullDim (SheafOfModules.supp ((Scheme.Modules.pullback
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))))).obj G)) ≤
        topologicalKrullDim (SheafOfModules.supp G) := by
  have : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
  have : G.IsFiniteType :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).2
  rw [DCAG.Modules.supp_pullback]
  exact topologicalKrullDim_preimage_le_of_isIntegralHom _ (SheafOfModules.isClosed_supp G)

/-- **The coherent case of [Lan26l, Lemma 5.4], for AxiomMath's twists.**  Let `X` be a proper
scheme over a field `k`, `L` an invertible module and `G` a coherent module whose support has
dimension at most `d`.  Then, for every `p`,
$\dim_k H^p(X, G \otimes L^{\otimes m}) = O(m^d)$ as $m \to \infty$.  By flat base change the
statement for `X` follows from the one for the base change of `X` to an algebraic closure of `k`. -/
theorem isBigO_finrankCohomologyTwist (G : X.Modules) [G.IsCoherent] (d : ℕ)
    (hd : topologicalKrullDim (SheafOfModules.supp G) ≤ (d : WithBot ℕ∞)) (p : ℕ) :
    (fun m : ℕ ↦ (finrankCohomologyTwist k f L G p m : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ d := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  let G' := (Scheme.Modules.pullback (pullback.fst f q)).obj G
  have : IsLocallyNoetherian (pullback f q) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f q)
  have : G'.IsCoherent := isCoherent_pullback (pullback.fst f q) G
  have (i : Fin 1) := SheafOfModules.isInvertible_pullback (pullback.fst f q) (L i)
  have hd' := (topologicalKrullDim_supp_pullback_le k f (AlgebraicClosure k) G).trans hd
  refine (twistGrowthBound (AlgebraicClosure k) d (pullback.snd f q)
    (fun i ↦ (Scheme.Modules.pullback (pullback.fst f q)).obj (L i)) G' ?_ p).congr_left fun m ↦
      congrArg Nat.cast (finrankCohomologyTwist_baseChange k f L (AlgebraicClosure k) G p m)
  by_cases h : SheafOfModules.supp G' = ∅
  · rw [natDimSupp_eq_zero_of_supp_eq_empty h]
    exact Nat.zero_le d
  · rw [← coe_natDimSupp_eq (AlgebraicClosure k) (pullback.snd f q) G' h] at hd'
    exact_mod_cast hd'

end Growth

section TensorPow

variable {k} (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- The twist of `F` by the `m`-th power of one invertible module `L`, in AxiomMath's two
spellings: `AlgebraicGeometry.twistedSheaf` for the family consisting of `L`, and the tensor
product of `F` with `DCAG.Ample.tensorPowModule X L m`. -/
noncomputable def twistedSheafIsoTensorPowModule (F : X.Modules) (m : ℤ) :
    twistedSheaf F (fun _ : Fin 1 ↦ L) (fun _ ↦ m) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          X.ringCatSheaf.2⟩).obj F).obj (DCAG.Ample.tensorPowModule X L m) :=
  DCAG.SheafOfModules.Invertible.tensorProductIso X.presheaf X.ringCatSheaf.2 (Iso.refl F)
    (DCAG.PowerFamilyBridge.tensorPowerIsoTensorPow X.presheaf X.ringCatSheaf.2 L m)

variable (k)

/-- **The coherent case of [Lan26l, Lemma 5.4].**  Let `X` be a proper scheme over a field `k`,
`L` an invertible `𝒪_X`-module and `F` a coherent `𝒪_X`-module with
$\dim\operatorname{Supp}(F) \leq d$.  Then, for every `p`,
$\dim_k H^p(X, F \otimes L^{\otimes m}) = O(m^d)$ as $m \to \infty$.

This is the first half of the proof of [Lan26l, Lemma 5.4]: extension of scalars to an algebraic
closure of `k` by flat base change (Stacks, Tag 02KH), the filtration of Stacks, Tag 01YF,
Cartier divisors on its integral subschemes ([GW20, Proposition 11.27]), the estimate
[Laz04, Example 1.2.33, Remarks 1.2.37 and 1.2.38] for them, proved as [Deb01, Proposition
1.31 (a)], the projection formula for the closed immersions, and the long exact sequences of
cohomology. -/
theorem isBigO_finrank_cohomologyOverField_tensorPow [IsProper f] (F : X.Modules)
    [F.IsCoherent] (d : ℕ)
    (hd : topologicalKrullDim (SheafOfModules.supp F) ≤ (d : WithBot ℕ∞)) (p : ℕ) :
    (fun m : ℕ ↦ (Module.finrank k (cohomologyOverField k f
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          X.ringCatSheaf.2⟩).obj F).obj (DCAG.Ample.tensorPowModule X L m)) p) : ℝ)) =O[atTop]
      fun m : ℕ ↦ (m : ℝ) ^ d :=
  (isBigO_finrankCohomologyTwist k f (fun _ ↦ L) F d hd p).congr_left fun m ↦
    congrArg Nat.cast (finrank_cohomologyOverField_eq_of_iso k f
      (twistedSheafIsoTensorPowModule L F m) p)

end TensorPow

end AlgebraicGeometry
