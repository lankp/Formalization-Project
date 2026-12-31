/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.BaseSpace.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
public import Preliminaries.Topology.KrullDimension
public import SchemeTheory.AlgebraicCurves.ProperFlatModel
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.EtaleLocalStructure
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalMorphismIrreducibleOpen
public import SchemeTheory.Schemes.Fiber
public import SchemeTheory.Schemes.SpecInt
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.IdealSheafResults
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.TrivialDualizingSheaf
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.FourierMukaiLocus
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.UnboundedCounterexample
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.FlatFibres

/-!
# Families of curves whose generic fibre is an elliptic curve

Let `S` be a quasi-compact regular integral scheme of dimension one with generic point `η`, and `C`
a smooth proper geometrically connected curve of genus one over `κ(η)`.  Then `C` is the generic
fibre of a proper flat morphism `f : Y ⟶ S` with `Y` of dimension two.  For every such `f`, the
fibre at `η` of the transform `Φ` with kernel the ideal sheaf of the diagonal of `f` is an
autoequivalence.  The Fourier–Mukai locus of this kernel is therefore an open subset of `|S|`
containing `η`, and it contains all but finitely many closed points.  Over `Spec ℤ`, the reduction
of `Φ` modulo all but finitely many primes is an autoequivalence.

## Main results

* `isGenusOneCurve_of_smooth`: a smooth proper geometrically connected curve of genus one is
  geometrically integral.
* `isEquivalenceOn_fibreTransform_idealSheaf`: at a point whose fibre is a smooth curve of genus
  one, the fibre of `Φ` is an autoequivalence.
* `isOpen_FMLocus_idealSheaf_of_genericFibre`: the Fourier–Mukai locus is open, and contains the
  generic point and all but finitely many closed points.
* `finite_setOf_not_isEquivalenceOn_fibreTransform`: the reductions modulo primes, over `Spec ℤ`.
* `exists_model_isOpen_FMLocus_idealSheaf`: the existence of the model, with these properties.

## References

* [GL26, Example 1.8]
* [Liu02, Section 10.1.1]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.IntegralTransform.Elliptic

open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform DCAG.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

/-- A smooth proper geometrically connected curve of genus one over a field is a geometrically
integral curve of genus one. -/
theorem isGenusOneCurve_of_smooth {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
    [Smooth c] [IsProper c] [GeometricallyConnected c] (hd : topologicalKrullDim C = 1)
    (hg : genus c = 1) : IsGenusOneCurve c := by
  exact isGenusOneCurve_iff.2 ⟨geometricallyIntegral_of_geometricallyConnected_of_isNormal c
    fun _ _ q ↦ isNormal_of_isRegular _
      (isRegular_of_smooth_over_field (Limits.pullback.snd c q)), hd, hg⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The morphism of algebraic spaces given by a field-valued point of a scheme is the one induced
by the morphism of schemes. -/
theorem hom_eq_schemeSpaceMap {X : BigFppfOver B S hS} (x : Representative (schemeSpace X)) :
    x.hom = schemeSpaceMap (U := x.siteObject B S hS _) (V := X) x.value :=
  InducedCategory.hom_ext (yonedaEquiv.injective (by
    rw [Representative.hom, ObjectProperty.homMk_hom, Equiv.apply_symm_apply]
    exact (yonedaEquiv_yoneda_map _).symm))

/-- For equal morphisms `ρ`, `ρ'` to the base, the fibre of a transform at `ρ` is an equivalence on
`D_qc` and on `D^b_coh` if and only if the fibre at `ρ'` is. -/
theorem isEquivalenceOn_fibreTransform_congr {X Y T : AlgebraicSpaces B S hS} (F : Y ⟶ X)
    (K : D B S hS (pullback F F)) {ρ ρ' : T ⟶ X} (hρ : ρ = ρ') :
    (IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform F F ρ K) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform F F ρ K)) ↔
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform F F ρ' K) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform F F ρ' K) := by
  subst hρ
  rfl

section Fibre

variable {X Y : BigFppfOver B S hS} (p : Y ⟶ X)
  {s : (BigFppfOver.toScheme B S hS).obj X} {C : Scheme.{u}}
  {q : C ⟶ (BigFppfOver.toScheme B S hS).obj Y}
  {c : C ⟶ Spec (.of (((BigFppfOver.toScheme B S hS).obj X).residueField s))}
  [Smooth c] [IsProper c]

/-- The fibre at a point with a smooth fibre of genus one is an elliptic fibration. -/
theorem isEllipticFibration_pullback_snd_hom
    (sq : IsPullback q c ((BigFppfOver.toScheme B S hS).map p)
      (((BigFppfOver.toScheme B S hS).obj X).fromSpecResidueField s))
    (hc : IsGenusOneCurve c) (x : Representative (schemeSpace X))
    (hx : schemePointsHomeomorph B S hS X x.point = s) :
    IsEllipticFibration (pullback.snd (schemeSpaceMap p) x.hom) := by
  let T := x.siteObject B S hS (yoneda.obj X)
  let ξ : T ⟶ X := x.value
  have sqW : IsPullback (pullback.fst p ξ) (pullback.snd p ξ) p ξ := .of_hasPullback p ξ
  obtain ⟨φ, b, sqb⟩ := exists_isPullback_specMap_of_fromSpecResidueField sq (L := x.carrier)
    (ξ := (BigFppfOver.toScheme B S hS).map ξ) hx (sqW.map (BigFppfOver.toScheme B S hS))
  let : Algebra (((BigFppfOver.toScheme B S hS).obj X).residueField s) x.carrier := φ.hom.toAlgebra
  let π : (BigFppfOver.toScheme B S hS).obj (pullback p ξ) ⟶ Spec (.of x.carrier) :=
    (BigFppfOver.toScheme B S hS).map (pullback.snd p ξ)
  have : Smooth π := MorphismProperty.of_isPullback (P := @Smooth) sqb ‹_›
  have : IsProper π := isProper_of_isPullback c x.carrier _ _ sqb
  have hπ : IsGenusOneCurve π := hc.of_isPullback c x.carrier _ _ sqb
  have : GeometricallyIntegral π := hπ.geometricallyIntegral
  have := (geometricallyIntegral_and_isGorenstein_of_smooth π).2
  have h := isEllipticFibration_schemeSpaceMap (hS := hS) (hk := x.contained)
    (σ := x.toBase) (pullback.snd p ξ) hπ
  have sqS := isPullback_schemeSpaceMap_iff.2 sqW
  rw [hom_eq_schemeSpaceMap]
  refine h.of_isPullback (q := sqS.isoPullback.inv) (g := 𝟙 _)
    (.of_horiz_isIso ⟨?_⟩) h.isNoetherian_base
  exact sqS.isoPullback_inv_snd.trans (Category.comp_id _).symm

variable [IsProper ((BigFppfOver.toScheme B S hS).map p)]
  [Flat ((BigFppfOver.toScheme B S hS).map p)]

/-- For the kernel `𝓘_Δ` of a proper flat morphism of schemes, the fibre at
a field-valued point is an equivalence on `D_qc` if and only if it is one on `D^b_coh`. -/
theorem isEquivalenceOn_fibreTransform_idealSheaf_iff (x : Representative (schemeSpace X)) :
    IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform (schemeSpaceMap p)
      (schemeSpaceMap p) x.hom
        (idealSheaf (schemeSpaceMap p))) ↔
      IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform (schemeSpaceMap p)
        (schemeSpaceMap p)
        x.hom (idealSheaf (schemeSpaceMap p))) := by
  have hp : IsProperHom (schemeSpaceMap p) := (isProper_yoneda_map_iff p).2 ‹_›
  have hfl : IsFlatHom (schemeSpaceMap p) := isFlat_yoneda_map B S hS p ‹_›
  have hp' : IsProperHom (pullback.snd (schemeSpaceMap p) x.hom) := BaseChange.isProperHom_snd hp
  have hx : IsNoetherianSpace x.space := BaseChange.isNoetherianSpace_space x
  have hY := BaseChange.isNoetherianSpace_of_isProperHom _ hx hp'
  obtain ⟨e⟩ := nonempty_baseChangeKernel_idealSheaf_iso (schemeSpaceMap p) x.hom hp hfl
  obtain ⟨i⟩ := nonempty_diagIdeal_iso _ hp'
  have hK : DbCoh _ (IntegralTransform.baseChangeKernel (schemeSpaceMap p) (schemeSpaceMap p) x.hom
      (idealSheaf (schemeSpaceMap p))) :=
    (DbCoh _).prop_of_iso (i ≪≫ e.symm) (dbCoh_diagIdeal _ hx hp')
  have hW := BaseChange.isNoetherianSpace_of_isProperHom _ hY
    (BaseChange.isProperHom_fst (f₁ := pullback.snd (schemeSpaceMap p) x.hom) hp')
  rw [IntegralTransform.fibreTransform_eq]
  exact (Invariance.isEquivalenceOn_transformOver_tfae _ _ hY hY hp' hp'
    (BaseChange.dminusCoh_of_isPseudoCoherent hW hK.dqc hK.isPseudoCoherent)).out 1 3

/-- The fibre of `Φ_{𝓘_Δ}` at a point with a smooth genus one fibre is an autoequivalence of
`D_qc` and of `D^b_coh`. -/
theorem isEquivalenceOn_fibreTransform_idealSheaf
    (sq : IsPullback q c ((BigFppfOver.toScheme B S hS).map p)
      (((BigFppfOver.toScheme B S hS).obj X).fromSpecResidueField s))
    (hc : IsGenusOneCurve c) (x : Representative (schemeSpace X))
    (hx : schemePointsHomeomorph B S hS X x.point = s) :
    IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform (schemeSpaceMap p)
      (schemeSpaceMap p) x.hom
        (idealSheaf (schemeSpaceMap p))) ∧
      IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform (schemeSpaceMap p)
        (schemeSpaceMap p)
        x.hom (idealSheaf (schemeSpaceMap p))) := by
  have hp : IsProperHom (schemeSpaceMap p) := (isProper_yoneda_map_iff p).2 ‹_›
  have hfl : IsFlatHom (schemeSpaceMap p) := isFlat_yoneda_map B S hS p ‹_›
  have hf := isEllipticFibration_pullback_snd_hom p sq hc x hx
  obtain ⟨e⟩ := nonempty_baseChangeKernel_idealSheaf_iso (schemeSpaceMap p) x.hom hp hfl
  have h := isEquivalenceOn_transformOver_of_iso _ _ e.symm
    (isEquivalenceOn_transformOver_idealSheaf _ hf)
  rw [← IntegralTransform.fibreTransform_eq] at h
  exact ⟨(isEquivalenceOn_fibreTransform_idealSheaf_iff p x).2 h, h⟩

end Fibre

section Locus

variable {X Y : BigFppfOver B S hS} (p : Y ⟶ X) [IsIntegral ((BigFppfOver.toScheme B S hS).obj X)]
  [IsNoetherian ((BigFppfOver.toScheme B S hS).obj X)]
  [IsProper ((BigFppfOver.toScheme B S hS).map p)] [Flat ((BigFppfOver.toScheme B S hS).map p)]
  {C : Scheme.{u}} {q : C ⟶ (BigFppfOver.toScheme B S hS).obj Y}
  {c : C ⟶ Spec (.of (((BigFppfOver.toScheme B S hS).obj X).residueField (genericPoint _)))}
  [Smooth c] [IsProper c] [GeometricallyConnected c]

/-- **Example 1.8** (`ex:generic_elliptic_fibration`), the locus: let `f : Y ⟶ X` be a proper flat
morphism to an integral Noetherian scheme of dimension at most one, whose fibre over the generic
point `η` is a smooth proper geometrically connected curve of genus one over `κ(η)`.  Then the
fibre at `η` of the transform with kernel the ideal sheaf of the diagonal is an autoequivalence of
`D_qc` and of `D^b_coh`.  The Fourier–Mukai locus is an open subset of `|X|` that contains `η` and
all but finitely many closed points.

Source statement: "Denote by $\mathcal{I}_{\Delta_f}$ the ideal sheaf of the diagonal
$\Delta_f\colon Y \to Y\times_S Y$.  By [Theorem 1.7, Proposition 11.4], the fiber of
$\Phi_{\mathcal{I}_{\Delta_f}}$ at $\eta$ induces an autoequivalence.  Hence, by [Theorem 1.2],
$\operatorname{FM}(\mathcal{I}_{\Delta_f})$ is an open subset of $|S|$ containing $\eta$, and so it
contains all but finitely many closed points of $S$." -/
@[paper GL26 "ex:generic_elliptic_fibration" "locus"]
theorem isOpen_FMLocus_idealSheaf_of_genericFibre
    (hX : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj X) ≤ 1)
    (hd : topologicalKrullDim C = 1) (hg : genus c = 1)
    (sq : IsPullback q c ((BigFppfOver.toScheme B S hS).map p)
      (((BigFppfOver.toScheme B S hS).obj X).fromSpecResidueField (genericPoint _))) :
    let F := schemeSpaceMap p
    let η := (schemePointsHomeomorph B S hS X).symm (genericPoint _)
    (∀ x : Representative (schemeSpace X), x.Represents η →
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform F F x.hom (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform F F x.hom
          (idealSheaf F))) ∧
      IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
        {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  intro F η
  let h := schemePointsHomeomorph B S hS X
  have hF : IsProperHom F := (isProper_yoneda_map_iff p).2 ‹_›
  have hfl : IsFlatHom F := isFlat_yoneda_map B S hS p ‹_›
  have hN : IsNoetherianSpace (schemeSpace X) :=
    AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian X
  have hK : DbCoh _ (idealSheaf F) :=
    (DbCoh _).prop_of_iso (nonempty_diagIdeal_iso F hF).some (dbCoh_diagIdeal F hN hF)
  have hfib (x : Representative (schemeSpace X)) (hx : x.Represents η) :=
    isEquivalenceOn_fibreTransform_idealSheaf p sq (isGenusOneCurve_of_smooth c hd hg)
      x ((congrArg h hx).trans (h.apply_symm_apply _))
  have hopen : IsOpen (FMLocus F F (idealSheaf F)) :=
    (Openness.isOpen_FMLocus_fmLocus_and_preimage_eq F F hN hF hfl hF hfl _ hK).1.1
  have hη : η ∈ FMLocus F F (idealSheaf F) := by
    obtain ⟨x, hx⟩ := Representative.exists_represents (X := schemeSpace X) η
    exact Openness.mem_FMLocus_iff.2 ⟨x, hx, (hfib x hx).1⟩
  refine ⟨hfib, hopen, hη, ?_⟩
  refine ((TopologicalSpace.NoetherianSpace.finite_setOf_isClosed_singleton_notMem hX
    (h.isOpenMap _ hopen) ⟨_, _, hη, rfl⟩).preimage h.injective.injOn).subset fun s hs ↦ ?_
  refine ⟨?_, fun ⟨t, ht, hts⟩ ↦ hs.2 (h.injective hts ▸ ht)⟩
  exact Set.image_singleton (f := h) ▸ h.isClosedMap _ hs.1

end Locus

section Int

open DCAG.BaseChange

/-- The point `(ℓ)` of `|Spec ℤ|` determines the prime number `ℓ`. -/
theorem primeFieldPoint_injective (B : BigFppfSite.{u}) :
    Function.Injective fun ℓ : Nat.Primes ↦
      have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
      primeFieldPoint B (ℓ : ℕ) := by
  intro ℓ m h
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have : Fact (m : ℕ).Prime := ⟨m.2⟩
  obtain ⟨x, hx⟩ := Representative.exists_represents (primeFieldPoint B (ℓ : ℕ))
  have h₁ : ((ℓ : ℕ) : x.carrier) = 0 := (represents_primeFieldPoint_iff B _ x).1 hx
  have h₂ : ((m : ℕ) : x.carrier) = 0 := (represents_primeFieldPoint_iff B _ x).1 (hx.trans h)
  by_contra hne
  have hc := (Nat.coprime_primes ℓ.2 m.2).2 fun e ↦ hne (Subtype.ext e)
  exact one_ne_zero (α := x.carrier) (by
    simpa [hc.gcd_eq_one, h₁, h₂] using
      congrArg (Int.cast : ℤ → x.carrier) (Nat.gcd_eq_gcd_ab ℓ m))

/-- The point `(ℓ)` of `|Spec ℤ|` is closed. -/
theorem isClosedPt_primeFieldPoint (B : BigFppfSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime] :
    IsClosedPt (primeFieldPoint B ℓ) := by
  let i := (BigFppfOver.toScheme B _ B.contains_terminal).map (primeFieldObjectHom B ℓ)
  have : IsClosedImmersion i := by
    rw [show i = terminal.from (Spec (.of (PrimeField.{u} ℓ))) from terminal.hom_ext _ _]
    exact isClosedImmersion_terminal_from_spec_zmod ℓ
  let h := schemePointsHomeomorph B _ B.contains_terminal
    (baseObject B _ B.contains_terminal)
  have hr : h '' {primeFieldPoint B ℓ} = Set.range i := by
    have : Subsingleton (Spec (.of (PrimeField.{u} ℓ))) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum (PrimeField.{u} ℓ)))
    rw [Set.image_singleton, BaseChange.primeFieldPoint_eq]
    exact (Set.range_eq_singleton_iff.2 fun y ↦
      congrArg i (Subsingleton.elim y (IsLocalRing.closedPoint _))).symm
  exact h.isClosed_image.1 (hr ▸ i.isClosedEmbedding.isClosed_range)

/-- Let `f : Y ⟶ Spec ℤ` be a proper flat morphism whose generic fibre is a smooth proper
geometrically connected curve of genus one.  The prime numbers `ℓ` for which `(ℓ)` is not in the
Fourier–Mukai locus of the ideal sheaf of the diagonal are finite in number. -/
theorem finite_setOf_primeFieldPoint_notMem_FMLocus
    {Y : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    (p : Y ⟶ baseObject B _ B.contains_terminal)
    [IsProper ((BigFppfOver.toScheme B _ B.contains_terminal).map p)]
    [Flat ((BigFppfOver.toScheme B _ B.contains_terminal).map p)]
    {C : Scheme.{u}} {q : C ⟶ (BigFppfOver.toScheme B _ B.contains_terminal).obj Y}
    {c : C ⟶ Spec (.of ((⊤_ Scheme.{u}).residueField (genericPoint _)))}
    [Smooth c] [IsProper c] [GeometricallyConnected c]
    (hd : topologicalKrullDim C = 1) (hg : genus c = 1)
    (sq : IsPullback q c ((BigFppfOver.toScheme B _ B.contains_terminal).map p)
      ((⊤_ Scheme.{u}).fromSpecResidueField (genericPoint _))) :
    {ℓ : Nat.Primes | have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
      primeFieldPoint B (ℓ : ℕ) ∉ FMLocus (schemeSpaceMap p) (schemeSpaceMap p)
        (idealSheaf (schemeSpaceMap p))}.Finite := by
  have : IsIntegral ((BigFppfOver.toScheme B _ B.contains_terminal).obj
    (baseObject B _ B.contains_terminal)) :=
    isIntegral_terminal
  have : IsNoetherian ((BigFppfOver.toScheme B _ B.contains_terminal).obj
    (baseObject B _ B.contains_terminal)) :=
    isNoetherian_terminal
  have h := isOpen_FMLocus_idealSheaf_of_genericFibre p topologicalKrullDim_terminal.le
    hd hg sq
  refine (h.2.2.2.preimage (primeFieldPoint_injective B).injOn).subset fun ℓ hℓ ↦ ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  exact ⟨isClosedPt_primeFieldPoint B ℓ, hℓ⟩

/-- **Example 1.8** (`ex:generic_elliptic_fibration`), the integers: let `f : Y ⟶ Spec ℤ` be a
proper flat morphism whose generic fibre is a smooth proper geometrically connected curve of genus
one.  For all but finitely many prime numbers `ℓ`, the base change to `𝔽_ℓ` of the transform with
kernel the ideal sheaf of the diagonal is an autoequivalence of `D_qc` and of `D^b_coh`.

Source statement: "For instance, if $S=\operatorname{Spec}(\mathbb{Z})$, then the fiber of
$\Phi_{\mathcal{I}_{\Delta_f}}$ is an autoequivalence for all but finitely many reductions modulo
primes." -/
@[paper GL26 "ex:generic_elliptic_fibration" "integers"]
theorem finite_setOf_not_isEquivalenceOn_fibreTransform
    {Y : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    (p : Y ⟶ baseObject B _ B.contains_terminal)
    [IsProper ((BigFppfOver.toScheme B _ B.contains_terminal).map p)]
    [Flat ((BigFppfOver.toScheme B _ B.contains_terminal).map p)]
    {C : Scheme.{u}} {q : C ⟶ (BigFppfOver.toScheme B _ B.contains_terminal).obj Y}
    {c : C ⟶ Spec (.of ((⊤_ Scheme.{u}).residueField (genericPoint _)))}
    [Smooth c] [IsProper c] [GeometricallyConnected c]
    (hd : topologicalKrullDim C = 1) (hg : genus c = 1)
    (sq : IsPullback q c ((BigFppfOver.toScheme B _ B.contains_terminal).map p)
      ((⊤_ Scheme.{u}).fromSpecResidueField (genericPoint _))) :
    let F := schemeSpaceMap p
    {ℓ : Nat.Primes | have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
      ¬ (IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform F F
        (BaseChange.primeFieldHom B ℓ) (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _)
          (IntegralTransform.fibreTransform F F (BaseChange.primeFieldHom B ℓ)
            (idealSheaf F)))}.Finite := by
  intro F
  refine (finite_setOf_primeFieldPoint_notMem_FMLocus p hd hg sq).subset fun ℓ hℓ hmem ↦ hℓ ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have : IsNoetherian ((BigFppfOver.toScheme B _ B.contains_terminal).obj
    (baseObject B _ B.contains_terminal)) :=
    isNoetherian_terminal
  have hF : IsProperHom F := (isProper_yoneda_map_iff p).2 ‹_›
  have hfl : IsFlatHom F := isFlat_yoneda_map B _ B.contains_terminal p ‹_›
  have hN : IsNoetherianSpace (BaseChange.specIntSpace B) :=
    AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian
      (baseObject B _
      B.contains_terminal)
  have hK : DbCoh _ (idealSheaf F) :=
    (DbCoh _).prop_of_iso (nonempty_diagIdeal_iso F hF).some (dbCoh_diagIdeal F hN hF)
  obtain ⟨x, hx, h⟩ := Openness.mem_FMLocus_iff.1 hmem
  rw [BaseChange.primeFieldPoint_eq] at hx
  have h' := (isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq F F hN hF
    hfl hF hfl hK).2.2 x (ofHom (BaseChange.primeFieldHom B ℓ)) hx h
  have h'' := (isEquivalenceOn_fibreTransform_idealSheaf_iff p
    (ofHom (BaseChange.primeFieldHom B ℓ))).1 h'
  exact (isEquivalenceOn_fibreTransform_congr F _ (hom_ofHom (BaseChange.primeFieldHom B ℓ))).1
    ⟨h', h''⟩

end Int

section Model

variable {S : Scheme.{u}} [IsIntegral S] [CompactSpace S] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of (S.residueField (genericPoint S)))) [Smooth c] [IsProper c]
  [GeometricallyConnected c]

/-- The morphism of algebraic spaces over `S` given by an `S`-scheme `f : Y ⟶ S` of the site.
It unfolds to `schemeSpaceMap`, so that the results on morphisms of that form apply to it. -/
abbrev structureSpaceMap (B : BigFppfSite.{u}) (hS : B.Contains S) {Y : Scheme.{u}}
    (hY : B.Contains Y) (f : Y ⟶ S) :
    schemeSpace (Over.mk (⟨f⟩ : B.obj hY ⟶ B.obj hS) : BigFppfOver B S hS) ⟶
      schemeSpace (Over.mk (𝟙 (B.obj hS)) : BigFppfOver B S hS) :=
  schemeSpaceMap (Over.homMk ⟨f⟩ (Category.comp_id _))

omit [CompactSpace S] in
/-- The locus of an `S`-scheme `f : Y ⟶ S` with generic fibre a smooth curve of genus one, on every
site containing `S` and `Y`. -/
theorem isOpen_FMLocus_idealSheaf_structureSpaceMap [IsNoetherian S]
    (hdS : topologicalKrullDim S ≤ 1) (hdC : topologicalKrullDim C = 1) (hg : genus c = 1)
    {Y : Scheme.{u}} (f : Y ⟶ S) [IsProper f] [Flat f] {q : C ⟶ Y}
    (sq : IsPullback q c f (S.fromSpecResidueField (genericPoint S)))
    (B : BigFppfSite.{u}) (hBS : B.Contains S)
    (hBY : B.Contains Y) :
    let F := structureSpaceMap B hBS hBY f
    let X : BigFppfOver B S hBS := Over.mk (𝟙 (B.obj hBS))
    let η := (schemePointsHomeomorph B S hBS X).symm (genericPoint S)
    (∀ x : Representative (schemeSpace X), x.Represents η →
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform F F x.hom (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform F F x.hom
          (idealSheaf F))) ∧
      IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
        {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  let X : BigFppfOver B S hBS := Over.mk (𝟙 (B.obj hBS))
  let p : (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj hBS) : BigFppfOver B S hBS) ⟶ X :=
    Over.homMk ⟨f⟩ (Category.comp_id _)
  have : IsIntegral ((BigFppfOver.toScheme B S hBS).obj X) := ‹IsIntegral S›
  have : IsNoetherian ((BigFppfOver.toScheme B S hBS).obj X) := ‹IsNoetherian S›
  have : IsProper ((BigFppfOver.toScheme B S hBS).map p) := ‹IsProper f›
  have : Flat ((BigFppfOver.toScheme B S hBS).map p) := ‹Flat f›
  let c' : C ⟶ Spec (.of (((BigFppfOver.toScheme B S hBS).obj X).residueField
    (genericPoint _))) := c
  have : Smooth c' := ‹Smooth c›
  have : IsProper c' := ‹IsProper c›
  have : GeometricallyConnected c' := ‹GeometricallyConnected c›
  have hg' : genus c' = 1 := hg
  have sq' : IsPullback q c' ((BigFppfOver.toScheme B S hBS).map p)
    (((BigFppfOver.toScheme B S hBS).obj X).fromSpecResidueField (genericPoint _)) := sq
  have h := isOpen_FMLocus_idealSheaf_of_genericFibre p hdS hdC hg' sq'
  have hη : (genericPoint ((BigFppfOver.toScheme B S hBS).obj X)) = genericPoint S := rfl
  rw [hη] at h
  exact h

/-- **Example 1.8** (`ex:generic_elliptic_fibration`).  Let `S` be a quasi-compact regular integral
scheme of dimension one with generic point `η`, and `C` a smooth proper geometrically connected
curve of genus one over `κ(η)`.  There is a proper flat morphism `f : Y ⟶ S` from a scheme of
dimension two with `Y ×_S Spec κ(η) ≅ C` ([Liu02, Section 10.1.1]).  The fibre at `η` of the
transform with kernel the ideal sheaf of the diagonal of `f` is an autoequivalence, and the
Fourier–Mukai locus of this kernel is an open subset of `|S|` that contains `η` and all but
finitely many closed points.

The curve `C` is not required to have a rational point, so the statement covers elliptic curves
with a chosen origin.  The assertions on the locus hold on every site that contains `S`.

Source statement: "Let $S$ be a quasi-compact regular scheme of Krull dimension one with generic
point $\eta$.  For any geometrically connected elliptic curve $C$ over $\kappa(\eta)$, there exists
a proper flat morphism $f\colon Y \to S$ from a scheme of Krull dimension two satisfying
$Y\times_S \operatorname{Spec}(\kappa(\eta))\cong C$ [Liu02, §10.1.1].  […] the fiber of
$\Phi_{\mathcal{I}_{\Delta_f}}$ at $\eta$ induces an autoequivalence.  Hence […]
$\operatorname{FM}(\mathcal{I}_{\Delta_f})$ is an open subset of $|S|$ containing $\eta$, and so it
contains all but finitely many closed points of $S$." -/
@[paper GL26 "ex:generic_elliptic_fibration"]
theorem exists_model_isOpen_FMLocus_idealSheaf (hS : IsRegular S)
    (hdS : topologicalKrullDim S = 1) (hdC : topologicalKrullDim C = 1) (hg : genus c = 1) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ S) (q : C ⟶ Y) (_ : IsProper f), Flat f ∧
      topologicalKrullDim Y = 2 ∧ IsPullback q c f (S.fromSpecResidueField (genericPoint S)) ∧
      ∀ (B : BigFppfSite.{u}) (hBS : B.Contains S),
        haveI hBY : B.Contains Y := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hBS
        let F := structureSpaceMap B hBS hBY f
        let X : BigFppfOver B S hBS := Over.mk (𝟙 (B.obj hBS))
        let η := (schemePointsHomeomorph B S hBS X).symm (genericPoint S)
        (∀ x : Representative (schemeSpace X), x.Represents η →
          IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform F F x.hom
            (idealSheaf F)) ∧
            IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform F F x.hom
              (idealSheaf F))) ∧
          IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
            {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  have hreg : IsLocallyNoetherian S ∧ ∀ x : S, IsRegularLocalRing (S.presheaf.stalk x) :=
    ((isRegular_tfae S).out 1 2).1 hS
  have := hreg.1
  have : IsNoetherian S := ⟨⟩
  have : IsIntegral C := (isGenusOneCurve_of_smooth c hdC hg).isIntegral
  obtain ⟨Y, f, q, _, _, _, hd, sq⟩ := exists_isProper_flat_isPullback_fromSpecResidueField
    (hS.isPrincipalIdealRing_stalk hdS.le) c hdC.le
  refine ⟨Y, f, q, ‹_›, ‹_›, ?_, sq, fun B hBS ↦ ?_⟩
  · rw [hd, hdS, hdC]
    norm_num
  · exact isOpen_FMLocus_idealSheaf_structureSpaceMap c hdS.le hdC hg f sq B hBS _

end Model

end DCAG.Examples.Elliptic
