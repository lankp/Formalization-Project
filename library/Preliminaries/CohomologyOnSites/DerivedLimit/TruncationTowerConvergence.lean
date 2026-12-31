/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationTowerConvergence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Mathlib
public import Preliminaries.CohomologyOnSites.DerivedLimit.OlssonLaszloSituation
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Tower

/-!
# Convergence of the truncation tower on a site with a sheaf of rings

Let `(C, O)` be a site with a sheaf of rings and `E` an object of `D(O)`.  The truncations
`τ_{≥ -n} E` form an inverse system.

## Main results

* `DCAG.Cohomology.isIso_to_isDerivedLimit_truncationGETower`: the canonical map from `E` to a
  derived limit of its truncations is an isomorphism if the cohomology of the sheaves `H^q(E)`
  vanishes above certain bounds on enough coverings.

## References

* [Stacks Project, Tag 0D6M](https://stacks.math.columbia.edu/tag/0D6M)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Cohomology.HypercohomologyEdge DCAG.KInjectiveTower

universe v u wRing wModule

namespace DCAG.Cohomology

attribute [local instance] HasDerivedCategory.standard evaluation_additive

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing}) [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]

omit [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}] in
/-- Countable products of modules are exact. -/
private lemma hasExactLimitsOfShape_nat (R : Type wRing) [Ring R] :
    HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{wModule, wRing} R) :=
  have : PreservesFiniteColimits (forget₂ (ModuleCat.{wModule, wRing} R) AddCommGrpCat.{wModule}) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : HasExactLimitsOfShape (Discrete ℕ) AddCommGrpCat.{wModule} := inferInstance
  have : HasLimitsOfShape (Discrete ℕ) AddCommGrpCat.{wModule} := inferInstance
  HasExactLimitsOfShape.domain_of_functor (Discrete ℕ)
    (forget₂ (ModuleCat.{wModule, wRing} R) AddCommGrpCat.{wModule})

/-- Isomorphic functors send the same morphisms to monomorphisms. -/
private lemma mono_map_iff_of_iso {A B : Type*} [Category* A] [Category* B] {F G : A ⥤ B}
    (i : F ≅ G) {X Y : A} (f : X ⟶ Y) : Mono (F.map f) ↔ Mono (G.map f) :=
  (MorphismProperty.monomorphisms B).arrow_mk_iso_iff
    (Arrow.isoMk (i.app X) (i.app Y) (i.hom.naturality f).symm)

omit [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}] in
/-- A map of sheaves of `O`-modules is an isomorphism if it is so on the sections over the objects
of a class `B` and every object of the site has a covering by objects of `B`. -/
private lemma isIso_of_isIso_evaluation {M N : SheafOfModules.{wModule} O} (f : M ⟶ N) (B : Set C)
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i))
    (hf : ∀ V, B V → IsIso ((SheafOfModules.evaluation O (.op V)).map f)) : IsIso f := by
  let G := ObjectProperty.ι (fun V : C ↦ B V)
  have : G.IsCoverDense J := by
    refine ⟨fun U ↦ ?_⟩
    obtain ⟨𝒰, h𝒰, hB𝒰⟩ := hB U
    refine J.superset_covering ?_ h𝒰
    rintro W _ ⟨_, a, _, ⟨i⟩, rfl⟩
    exact ⟨⟨⟨𝒰.X i, hB𝒰 i⟩, a, 𝒰.f i, rfl⟩⟩
  have (V : (ObjectProperty.FullSubcategory fun V : C ↦ B V)ᵒᵖ) :
      IsIso ((Functor.whiskerLeft G.op ((SheafOfModules.toSheaf O).map f).hom).app V) := by
    have := hf V.unop.obj V.unop.property
    exact (forget₂ (ModuleCat.{wModule} (O.obj.obj (.op V.unop.obj))) AddCommGrpCat).map_isIso
      ((SheafOfModules.evaluation O (.op V.unop.obj)).map f)
  have := Functor.IsCoverDense.iso_of_restrict_iso (G := G) ((SheafOfModules.toSheaf O).map f)
    (NatIso.isIso_of_isIso_app _)
  exact isIso_of_reflects_iso f (SheafOfModules.toSheaf O)

variable [EnoughInjectives (SheafOfModules.{wModule} O)]

section

variable {E : DerivedCategory (SheafOfModules.{wModule} O)}
  {I : ℕ → CochainComplex (SheafOfModules.{wModule} O) ℤ} (hI : ∀ n, (I n).IsKInjective)
  {t : ∀ n, homotopySequence I (n + 1) ⟶ homotopySequence I n}
  {e : ∀ n, DerivedCategory.Qh.obj (homotopySequence I n) ≅
    (DCAG.DerivedLimit.truncGETower _ E).obj ⟨n⟩}
  (he : ∀ n, DerivedCategory.Qh.map (t n) ≫ (e n).hom =
    (e (n + 1)).hom ≫ (DCAG.DerivedLimit.truncGETower _ E).map (homOfLE (Nat.le_succ n)).op)
  {M : HomotopyCategory (SheafOfModules.{wModule} O) (ComplexShape.up ℤ)}
  {p : M ⟶ ∏ᶜ homotopySequence I} {d : ∏ᶜ homotopySequence I ⟶ M⟦(1 : ℤ)⟧}
  (hM : Triangle.mk p (Pi.lift fun n ↦ Pi.π _ n - Pi.π _ (n + 1) ≫ t n) d ∈ distTriang _)
include hI he hM

/-- Let `Iₙ` be K-injective complexes that represent the truncations `τ_{≥ -n} E`, and `M` a derived
limit of them in `K(O)`.  If the sheaves `H^{-n-1}(E)` with `n ≥ N` have no cohomology over `U` in
the degrees from `m + n` to `m + n + 2`, then `H^m(M(U)) ⟶ H^m(I_N(U))` is injective. -/
private lemma mono_homologyPresheaf_map_app (m : ℤ) (N : ℕ) (hN : 0 ≤ m + N) (U : C)
    (hU : ∀ n, N ≤ n → ∀ k : ℕ, m + n ≤ k → k ≤ m + n + 2 → IsZero (moduleCohomology O U k
      ((DerivedCategory.homologyFunctor _ (-((n + 1 : ℕ) : ℤ))).obj E))) :
    Mono (((homotopySectionsPresheaf O ⋙ DerivedCategory.homologyFunctor _ m).map
      (p ≫ Pi.π _ N)).app (.op U)) := by
  let F : SheafOfModules.{wModule} O ⥤ _ := SheafOfModules.evaluation O (.op U)
  have := hasExactLimitsOfShape_nat.{wRing, wModule} (O.obj.obj (.op U))
  have h := mono_homology_map_comp_π I F hM m N fun r hr hr' n hn ↦ by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r + n + 1 = k := ⟨(r + n + 1).toNat, by lia⟩
    exact isIso_homology_map_of_truncGETower F E hI n (he n) r k hk
      (hU n hn k (by lia) (by lia)) (hU n hn (k + 1) (by lia) (by lia))
  let i := homotopySectionsEvaluationIso O U m ≪≫
    Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctorFactorsh _ m)
  exact (mono_map_iff_of_iso i _).2 h

end

/-- Let `L` be a derived limit of the truncations `τ_{≥ -n} E` and let `V` have a cofinal system of
coverings.  If the sheaves `H^{-n-1}(E)` with `n ≥ N` have no cohomology over the members of these
coverings in the degrees from `m + n` to `m + n + 2`, then the map
`H^m(L)(V) ⟶ H^m(τ_{≥ -N} E)(V)` is injective. -/
private lemma mono_evaluation_homologyFunctor_map
    {E : DerivedCategory (SheafOfModules.{wModule} O)}
    [HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ E).obj ⟨n⟩]
    {L : DerivedCategory (SheafOfModules.{wModule} O)}
    {q : L ⟶ ∏ᶜ fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ E).obj ⟨n⟩}
    {δ : (∏ᶜ fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧}
    (hL : Triangle.mk q (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ E).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ E).obj ⟨n⟩) (n + 1) ≫
          (DCAG.DerivedLimit.truncGETower _ E).map (homOfLE (Nat.le_succ n)).op) δ ∈ distTriang _)
    (m : ℤ) (N : ℕ) (hN : 0 ≤ m + N) (V : C) (S : CofinalCoveringSystem J V)
    (hS : ∀ 𝒰, S.cov 𝒰 → ∀ (i : 𝒰.I₀) (n : ℕ), N ≤ n → ∀ k : ℕ, m + n ≤ k → k ≤ m + n + 2 →
      IsZero (moduleCohomology O (𝒰.X i) k
        ((DerivedCategory.homologyFunctor _ (-((n + 1 : ℕ) : ℤ))).obj E))) :
    Mono ((DerivedCategory.homologyFunctor _ m ⋙ SheafOfModules.evaluation O (.op V)).map
      (q ≫ Pi.π _ N)) := by
  obtain ⟨I, t, e, hI, he⟩ := exists_isKInjective_tower (DCAG.DerivedLimit.truncGETower _ E)
    fun n ↦ ⟨-(n : ℤ), inferInstanceAs
      (((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj E).IsGE (-(n : ℤ)))⟩
  obtain ⟨M, p, d, a, hM, ha⟩ := exists_distTriang_homotopySequence I hI t e he hL
  have h := sheafification_eval_mono O V S
    ((homotopySectionsPresheaf O ⋙ DerivedCategory.homologyFunctor _ m).map (p ≫ Pi.π _ N))
    fun 𝒰 h𝒰 i ↦ mono_homologyPresheaf_map_app O hI he hM m N hN (𝒰.X i) (hS 𝒰 h𝒰 i)
  let i := homotopySheafificationHomologyIso O m ≪≫
    (DerivedCategory.homologyFunctorFactorsh _ m).symm
  let H := DerivedCategory.homologyFunctor _ m ⋙ SheafOfModules.evaluation O (.op V)
  have h' : Mono (H.map (DerivedCategory.Qh.map (p ≫ Pi.π _ N) ≫ (e N).hom)) := by
    have := (mono_map_iff_of_iso (Functor.isoWhiskerRight i (SheafOfModules.evaluation O (.op V)))
      (p ≫ Pi.π _ N)).1 h
    have : Mono (H.map (DerivedCategory.Qh.map (p ≫ Pi.π _ N))) := this
    rw [H.map_comp]
    infer_instance
  rw [ha, H.map_comp] at h'
  exact (mono_comp_iff_of_isIso _ _).1 h'

/-- Let `E` be an object of `D(O)`.  Suppose that every object of the site has a covering by members
of a class `B`, and that every `V ∈ B` has a cofinal system of coverings and bounds `p(V, m)` such
that `H^p(Vᵢ, H^{m-p}(E)) = 0` for `p > p(V, m)` and every member `Vᵢ` of one of these coverings.
Then the canonical map from `E` to every derived limit of its truncations `τ_{≥ -n} E` is an
isomorphism. -/
@[stacks 0D6M,
  stacks 0D6N "the constant-bound case, by taking the degree bound at V to be max d_V m"]
theorem isIso_to_isDerivedLimit_truncationGETower
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J RingCat.{wRing})
    [HasSheafify J AddCommGrpCat.{wModule}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
    [EnoughInjectives (SheafOfModules.{wModule} O)]
    (E : DerivedCategory (SheafOfModules.{wModule} O))
    (B : Set C)
    (basisCover : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U,
      𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i))
    (degreeBound : ∀ V : C, B V → ℤ → ℤ)
    (Cov : ∀ V : C, B V → Set (PreZeroHypercover.{max u v} V))
    (Cov_isCover : ∀ (V : C) (hV : B V) (𝒰 : PreZeroHypercover.{max u v} V),
      Cov V hV 𝒰 → 𝒰.sieve₀ ∈ J V)
    (Cov_cofinal : ∀ (V : C) (hV : B V) (𝒰 : PreZeroHypercover.{max u v} V),
      𝒰.sieve₀ ∈ J V →
        ∃ 𝒱 : PreZeroHypercover.{max u v} V, Cov V hV 𝒱 ∧ Nonempty (𝒱.Hom 𝒰))
    (vanishing : ∀ (V : C) (hV : B V) (𝒰 : PreZeroHypercover.{max u v} V),
      Cov V hV 𝒰 → ∀ (i : 𝒰.I₀) (p : ℕ) (m : ℤ),
        degreeBound V hV m < (p : ℤ) →
          IsZero (moduleCohomology O (𝒰.X i) p
            ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O)
              (m - (p : ℤ))).obj E)))
    [HasProduct fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩]
    (L : DerivedCategory (SheafOfModules.{wModule} O))
    (c : E ⟶ L)
    (q : L ⟶ ∏ᶜ fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧)
    (hL : Triangle.mk q (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦
        (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦
          (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) (n + 1) ≫
          (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).map
            (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory (SheafOfModules.{wModule} O)))
    (hc : ∀ n : ℕ, c ≫ q ≫
      Pi.π (fun n : ℕ ↦
        (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c := by
  rw [DerivedCategory.isIso_iff]
  refine fun m ↦ isIso_of_isIso_evaluation O _ B basisCover fun V hV ↦ ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (max (-m) (max (degreeBound V hV (m - 1) - m)
    (max (degreeBound V hV m - m) (degreeBound V hV (m + 1) - m)))).toNat + 1 := ⟨_, rfl⟩
  let H := DerivedCategory.homologyFunctor _ m ⋙ SheafOfModules.evaluation O (.op V)
  have : Mono (H.map (q ≫ Pi.π _ N)) := by
    refine mono_evaluation_homologyFunctor_map O hL m N (by lia) V
      ⟨Cov V hV, Cov_isCover V hV, Cov_cofinal V hV⟩ fun 𝒰 h𝒰 i n hn k hk hk' ↦ ?_
    obtain ⟨m', hm'⟩ : ∃ m' : ℤ, m' = k - ((n + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    have h := vanishing V hV 𝒰 h𝒰 i k m' (by
      obtain rfl | rfl | rfl : m' = m - 1 ∨ m' = m ∨ m' = m + 1 := by lia
      all_goals lia)
    rwa [show m' - (k : ℤ) = -((n + 1 : ℕ) : ℤ) by lia] at h
  have := DerivedCategory.isIso_homologyMap_truncGEπ_app (-(N : ℤ)) m (by lia) E
  have hc' : IsIso (H.map c ≫ H.map (q ≫ Pi.π _ N)) := by
    rw [← H.map_comp, hc N]
    exact inferInstanceAs (IsIso ((SheafOfModules.evaluation O (.op V)).map
      ((DerivedCategory.homologyFunctor _ m).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(N : ℤ))).app E))))
  have : Epi (H.map (q ≫ Pi.π _ N)) := epi_of_epi (H.map c) _
  have : IsIso (H.map (q ≫ Pi.π _ N)) := isIso_of_mono_of_epi _
  exact (isIso_comp_right_iff (H.map c) (H.map (q ≫ Pi.π _ N))).1 hc'

end DCAG.Cohomology
