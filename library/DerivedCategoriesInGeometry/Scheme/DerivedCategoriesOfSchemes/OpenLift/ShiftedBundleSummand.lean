/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/ShiftedBundleSummand.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.FiniteFreeComplex
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformExtVanishingLocallyFree
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Restriction
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.DerivedCategories.Generators
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Perfect objects on an open extend after adding a shifted finite locally free module

Let `X` be an affine scheme, `U ⊆ X` a quasi-compact open and `E` a perfect object of `D(𝒪_U)`.

## Main results

* `DCAG.DerivedQCoh.OpenLift.exists_finiteLocallyFree_biprod_iso_restrict_of_isPerfect`: there are
  an integer `r`, a finite locally free `𝒪_U`-module `ℱ` and a perfect complex `P` on `X` with
  `ℱ[-r] ⊕ E ≅ P|_U`.

## Implementation notes

The object `E` is the restriction to `U` of a bounded above complex `G` of finite free
`𝒪_X`-modules, and it has Tor amplitude in an interval `[a, b]`. For `c ≤ a` the terms of
`τ_{≥c}(G|_U)` are finite locally free. For small `c` every morphism from `E` to the term of degree
`c` vanishes, since `Ext` groups between finite locally free modules on `U` vanish in large degrees.
Then this term splits off, and `P` is the stupid truncation `σ_{≥c+1} G`.

## References

* [Stacks, Tag 08EG](https://stacks.math.columbia.edu/tag/08EG)
* [Stacks, Tag 08EE](https://stacks.math.columbia.edu/tag/08EE)
* [Stacks, Tag 08CQ](https://stacks.math.columbia.edu/tag/08CQ)
* [Stacks, Tag 08CH](https://stacks.math.columbia.edu/tag/08CH)
* [Stacks, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
* [Stacks, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks, Tag 08EF](https://stacks.math.columbia.edu/tag/08EF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect HomologicalComplex DCAG.StupidTruncation
open DCAG.Cohomology.PerfectComplexes DCAG.Cohomology.TorAmplitude

universe u

namespace DCAG.DerivedQCoh.OpenLift

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Stupid truncation and biproduct splittings -/

section Abstract

variable {C : Type*} [Category* C] [Abelian C]

/-- A complex concentrated in degrees `≥ n` is its own stupid truncation at `n`. -/
private lemma isIso_ιStupidTrunc (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    IsIso (ιStupidTrunc K (ComplexShape.embeddingUpIntGE n)) := by
  suffices h : ∀ i, IsIso ((ιStupidTrunc K (ComplexShape.embeddingUpIntGE n)).f i) by
    let _ := h
    exact HomologicalComplex.Hom.isIso_of_components _
  intro i
  by_cases hi : n ≤ i
  · rw [ιStupidTruncGE_f K n i hi]
    infer_instance
  · exact IsZero.isIso
      (CochainComplex.isZero_of_isStrictlyGE _ n i (by lia))
      (CochainComplex.isZero_of_isStrictlyGE K n i (by lia)) _

/-- Let `K` be a complex concentrated in degrees `≥ n`. If every morphism from `K` to `Kⁿ` in degree
`n` in the derived category vanishes, then `Kⁿ[-n-1] ⊕ K` is represented by the stupid truncation
`σ_{≥n+1} K`. -/
private lemma nonempty_biprod_iso_stupidTrunc [HasDerivedCategory.{u} C]
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n]
    [Subsingleton (DerivedCategory.Q.obj K ⟶
      (DerivedCategory.singleFunctor C n).obj (K.X n))] :
    Nonempty (((DerivedCategory.singleFunctor C (n + 1)).obj (K.X n) ⊞
      DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (K.stupidTrunc (ComplexShape.embeddingUpIntGE (n + 1)))) := by
  let _ := isIso_ιStupidTrunc K n
  let eK := DerivedCategory.Q.mapIso (asIso (ιStupidTrunc K (ComplexShape.embeddingUpIntGE n)))
  let T := DerivedCategory.triangleOfSES (stupidTruncGEShortComplex_shortExact K n)
  have hz : T.mor₂ = 0 := by
    change DerivedCategory.Q.map (stupidTruncGEπ K n) = 0
    have h : eK.inv ≫ DerivedCategory.Q.map (stupidTruncGEπ K n) = 0 := by
      change (eK.inv ≫ DerivedCategory.Q.map (stupidTruncGEπ K n) :
        DerivedCategory.Q.obj K ⟶ (DerivedCategory.singleFunctor C n).obj (K.X n)) = 0
      exact Subsingleton.elim _ _
    simpa using congrArg (fun f ↦ eK.hom ≫ f) h
  have hz' : T.invRotate.mor₃ = 0 := by
    dsimp only [Triangle.invRotate]
    rw [hz]
    exact zero_comp
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang T.invRotate
    (inv_rot_of_distTriang T (DerivedCategory.triangleOfSES_distinguished _)) hz'
  let es := ((DerivedCategory.singleFunctors C).shiftIso (-1) (n + 1) n (by lia)).app (K.X n)
  exact ⟨(biprod.mapIso es.symm eK.symm) ≪≫ e.symm⟩

/-- The map `K ⟶ τ_{≥n} K` is an isomorphism in the degrees `> n`. -/
private lemma isIso_πTruncGE_f (K : CochainComplex C ℤ) (n i : ℤ) (hi : n < i) :
    IsIso ((K.πTruncGE n).f i) := by
  let e := ComplexShape.embeddingUpIntGE n
  have he : e.f (i - n).toNat = i := by change n + ((i - n).toNat : ℤ) = i; lia
  have hn : ¬ e.BoundaryGE (i - n).toNat := by
    change ¬ (ComplexShape.embeddingUpIntGE n).BoundaryGE (i - n).toNat
    rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]
    lia
  exact K.isIso_πTruncGE_f e he hn

/-- A morphism of complexes that is an isomorphism in the degrees `≥ n` induces an isomorphism of
the stupid truncations at `n`. -/
private lemma isIso_stupidTruncMap (K L : CochainComplex C ℤ) (f : K ⟶ L) (n : ℤ)
    (hf : ∀ i : ℤ, n ≤ i → IsIso (f.f i)) :
    IsIso (HomologicalComplex.stupidTruncMap f (ComplexShape.embeddingUpIntGE n)) := by
  let e := ComplexShape.embeddingUpIntGE n
  suffices h : ∀ i, IsIso ((HomologicalComplex.stupidTruncMap f e).f i) by
    let _ := h
    exact HomologicalComplex.Hom.isIso_of_components _
  intro i
  by_cases hi : n ≤ i
  · have he : e.f (i - n).toNat = i := by change n + ((i - n).toNat : ℤ) = i; lia
    let _ := hf i hi
    have h : IsIso ((HomologicalComplex.stupidTruncMap f e).f i ≫
        (L.stupidTruncXIso e he).hom) := by
      rw [HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (L.stupidTruncXIso e he).hom
  · exact IsZero.isIso
      (CochainComplex.isZero_of_isStrictlyGE _ n i (by lia))
      (CochainComplex.isZero_of_isStrictlyGE _ n i (by lia)) _

/-- An additive functor commutes with stupid truncations. -/
private lemma nonempty_map_stupidTrunc_iso {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
    [F.Additive] (K : CochainComplex C ℤ) (n : ℤ) :
    Nonempty ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (K.stupidTrunc (ComplexShape.embeddingUpIntGE n)) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).stupidTrunc
        (ComplexShape.embeddingUpIntGE n)) := by
  let e := ComplexShape.embeddingUpIntGE n
  let P := K.stupidTrunc e
  let M := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let f := M.map (ιStupidTrunc K e)
  let _ : CochainComplex.IsStrictlyGE (M.obj P) n := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact F.map_isZero (CochainComplex.isZero_of_isStrictlyGE P n i hi)
  let g := liftStupidTrunc (M.obj K) e f
  have hcomp : g ≫ ιStupidTrunc (M.obj K) e = f := liftStupidTrunc_ι _ _ _
  have h (i : ℤ) : IsIso (g.f i) := by
    by_cases hi : n ≤ i
    · have hfi : IsIso (f.f i) := by
        change IsIso (F.map ((ιStupidTrunc K e).f i))
        rw [ιStupidTruncGE_f K n i hi]
        infer_instance
      have hg : IsIso (g.f i ≫ (ιStupidTrunc (M.obj K) e).f i) := by
        rw [← HomologicalComplex.comp_f, hcomp]
        exact hfi
      have hι : IsIso ((ιStupidTrunc (M.obj K) e).f i) := by
        rw [ιStupidTruncGE_f (M.obj K) n i hi]
        infer_instance
      exact IsIso.of_isIso_comp_right _ ((ιStupidTrunc (M.obj K) e).f i)
    · exact IsZero.isIso
        (CochainComplex.isZero_of_isStrictlyGE _ n i (by lia))
        (CochainComplex.isZero_of_isStrictlyGE _ n i (by lia)) _
  let _ := h
  let _ := HomologicalComplex.Hom.isIso_of_components g
  exact ⟨asIso g⟩

end Abstract

/-! ### Sheaves locally isomorphic to finite free sheaves -/

/-- A flat module of finite presentation is finite locally free. -/
@[ega "IV 2.1.12" "(a) ⇒ (b), special case"]
private theorem isFiniteLocallyFree_of_isFlat {X : Scheme.{u}} (M : X.Modules)
    (hflat : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) M)
    (hfp : M.IsFinitePresentation) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M := by
  have := hfp
  have hqc : M.IsQuasicoherent := by
    constructor
    exact ⟨(SheafOfModules.IsFinitePresentation.exists_quasicoherentData M).choose⟩
  have := hqc
  have hconj : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) M ∧
    M.IsFinitePresentation := ⟨hflat, hfp⟩
  exact ((DCAG.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae M).out 1 4).mp hconj

/-- A module isomorphic to a free module with a finite basis is finite locally free. -/
private theorem isFiniteLocallyFree_of_iso_free {X : Scheme.{u}} (M : X.Modules)
    (h : ∃ I : Type u, Finite I ∧ Nonempty (M ≅ SheafOfModules.free (R := X.ringCatSheaf) I)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} M := by
  obtain ⟨I, hI, ⟨e⟩⟩ := h
  have := hI
  exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e.symm
    (h := inferInstance)

/-- A module isomorphic to a free module with a finite basis is flat and of finite presentation. -/
private theorem isFlat_and_isFinitePresentation_of_iso_free {X : Scheme.{u}} (M : X.Modules)
    (h : ∃ I : Type u, Finite I ∧ Nonempty (M ≅ SheafOfModules.free (R := X.ringCatSheaf) I)) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) M ∧
      M.IsFinitePresentation := by
  have hM := isFiniteLocallyFree_of_iso_free M h
  have : M.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree M
  exact ((DCAG.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae M).out 4 1).mp hM

/-- A module isomorphic to a free module with a finite basis is a direct summand of `𝒪_X^n` for some
`n`. -/
private theorem isDirectSummandOfFiniteFree_of_iso_free {X : Scheme.{u}} (M : X.Modules)
    (h : ∃ I : Type u, Finite I ∧ Nonempty (M ≅ SheafOfModules.free (R := X.ringCatSheaf) I)) :
    IsDirectSummandOfFiniteFree (X := X.toRingedSpace) M := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := h
  have := hI
  let _ := Fintype.ofFinite I
  refine (isDirectSummandOfFiniteFree_iff_retract M).mpr ?_
  let e' : SheafOfModules.free (R := X.ringCatSheaf) I ≅
      finiteFree X.toRingedSpace (Fintype.card I) :=
    Sigma.reindex (Fintype.equivFin I) (fun _ ↦ SheafOfModules.unit X.ringCatSheaf) ≪≫
      (biproduct.isoCoproduct (fun _ : Fin (Fintype.card I) ↦
        structureModule X.toRingedSpace)).symm
  exact ⟨Fintype.card I, ⟨(e ≪≫ e').retract⟩⟩

/-- The restriction to an open of a module isomorphic to a free module with a finite basis is
isomorphic to such a module. -/
private theorem iso_free_restrict {X : Scheme.{u}} (V : X.Opens) (M : X.Modules)
    (h : ∃ I : Type u, Finite I ∧ Nonempty (M ≅ SheafOfModules.free (R := X.ringCatSheaf) I)) :
    ∃ I : Type u, Finite I ∧ Nonempty
      ((RingedSpace.restrictModules.{u, u, u} X.toRingedSpace V).obj M ≅
        SheafOfModules.free (R := V.toScheme.ringCatSheaf) I) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := h
  refine ⟨I, hI, ⟨?_⟩⟩
  exact (AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor X V).app M ≪≫
    (Scheme.Modules.restrictFunctor V.ι).mapIso e ≪≫
    (Scheme.Modules.restrictFreeIso V.ι I).symm

/-! ### Perfect truncations and Tor amplitude -/

/-- A stupid truncation of a bounded above complex of finite free modules is perfect. -/
private theorem isPerfectComplex_stupidTrunc (X : Scheme.{u}) (G : CochainComplex X.Modules ℤ)
    (r b : ℤ) (hb : ∀ i : ℤ, b < i → IsZero (G.X i))
    (hf : ∀ i : ℤ, ∃ I : Type u, Finite I ∧
      Nonempty (G.X i ≅ SheafOfModules.free (R := X.ringCatSheaf) I)) :
    IsPerfectComplex (G.stupidTrunc (ComplexShape.embeddingUpIntGE r)) := by
  let P := G.stupidTrunc (ComplexShape.embeddingUpIntGE r)
  let R := RingedSpace.restrictModules.{u, u, u} X.toRingedSpace ⊤
  let PT := (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hid : QuasiIso (𝟙 PT) := quasiIso_of_isIso _
  refine ⟨PUnit.{u + 1}, fun _ ↦ ⊤, by simp, fun _ ↦ ⟨PT, ⟨?_, ?_⟩, 𝟙 PT, hid⟩⟩
  · refine (Set.finite_Icc r b).subset fun i hi ↦ ?_
    by_contra h
    simp only [Set.mem_Icc, not_and_or, not_le] at h
    refine hi (R.map_isZero ?_)
    rcases h with h | h
    · exact CochainComplex.isZero_of_isStrictlyGE P r i h
    · by_cases hr : r ≤ i
      · exact (hb i h).of_iso (stupidTruncGEXIso G r i hr)
      · exact CochainComplex.isZero_of_isStrictlyGE P r i (by lia)
  · intro i
    by_cases hi : r ≤ i
    · refine isDirectSummandOfFiniteFree_of_iso_free (X := (⊤ : X.Opens).toScheme) _ ?_
      obtain ⟨I, hI, ⟨e⟩⟩ := iso_free_restrict (⊤ : X.Opens) (G.X i) (hf i)
      exact ⟨I, hI, ⟨R.mapIso (stupidTruncGEXIso G r i hi) ≪≫ e⟩⟩
    · exact StrictlyPerfect.isDirectSummandOfFiniteFree_of_isZero
        (R.map_isZero (CochainComplex.isZero_of_isStrictlyGE P r i (by lia)))

/-- On a quasi-compact scheme an object locally of finite Tor dimension has Tor amplitude in one
bounded interval. -/
private theorem exists_hasTorAmplitude_of_locallyHasFiniteTorDimension (Y : Scheme.{u})
    [CompactSpace Y.carrier] (E : DerivedCategory Y.Modules)
    (h : LocallyHasFiniteTorDimension Y.toRingedSpace E) :
    ∃ a b : ℤ, HasTorAmplitude Y.toRingedSpace E a b := by
  classical
  obtain ⟨J, W, hW, hTor⟩ := h
  choose a b hAmp using hTor
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (Set.univ : Set Y.carrier)).elim_finite_subcover
    (fun j ↦ (W j : Set Y.carrier)) (fun j ↦ (W j).isOpen) (by
      intro x _
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show x ∈ iSup W by rw [hW]; trivial)
      exact Set.mem_iUnion.2 ⟨j, hj⟩)
  obtain ⟨a₀, ha₀⟩ := Finite.bddBelow_range (fun j : {j // j ∈ s} ↦ a j.1)
  obtain ⟨b₀, hb₀⟩ := Finite.bddAbove_range (fun j : {j // j ∈ s} ↦ b j.1)
  refine ⟨a₀, b₀, hasTorAmplitude_of_iSup_eq_top E a₀ b₀
    (fun j : {j // j ∈ s} ↦ W j.1) ?_ fun j ↦ ?_⟩
  · refine top_unique fun x _ ↦ Opens.mem_iSup.mpr ?_
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨j, hj⟩, hx⟩
  · exact HasTorAmplitude.mono
      (X := Y.toRingedSpace.restrict (W j.1).isOpenEmbedding)
      (hAmp j.1) (ha₀ ⟨j, rfl⟩) (hb₀ ⟨j, rfl⟩)

/-- Let `K` be a bounded above complex of finite free modules with Tor amplitude in `[a, b]`. Then
the cokernel of `K^{a-1} ⟶ K^a` is finite locally free. -/
private theorem isFiniteLocallyFree_cokernel (Y : Scheme.{u}) (K : CochainComplex Y.Modules ℤ)
    (a b n : ℤ) (hn : ∀ i : ℤ, n < i → IsZero (K.X i))
    (hfree : ∀ i : ℤ, ∃ I : Type u, Finite I ∧
      Nonempty (K.X i ≅ SheafOfModules.free (R := Y.ringCatSheaf) I))
    (hamp : HasTorAmplitude Y.toRingedSpace (DerivedCategory.Q.obj K) a b) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (cokernel (K.d (a - 1) a)) := by
  have hbound : CochainComplex.IsStrictlyLE K n := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ hn i hi
  have hflat := DCAG.Cohomology.TorAmplitude.isFlat_cokernel_of_hasTorAmplitude
    (X := Y.toRingedSpace) K a b
    ⟨n, hbound⟩ (fun i ↦ (isFlat_and_isFinitePresentation_of_iso_free (K.X i) (hfree i)).1) hamp
  have hfp : (cokernel (K.d (a - 1) a)).IsFinitePresentation := by
    have := (isFlat_and_isFinitePresentation_of_iso_free (K.X a) (hfree a)).2
    have := isFiniteLocallyFree_of_iso_free (K.X (a - 1)) (hfree (a - 1))
    have := DCAG.AlgebraicGeometry.CoherenceCriteria.isFiniteType_of_isFiniteLocallyFree
      (K.X (a - 1))
    exact DCAG.SheafOfModules.isFinitePresentation_cokernel (K.d (a - 1) a)
  exact isFiniteLocallyFree_of_isFlat _ hflat hfp

/-! ### The truncations of a complex of finite free modules -/

section Truncation

variable {Y : Scheme.{u}} {K : CochainComplex Y.Modules ℤ} {a b n : ℤ}

/-- The term of degree `a` of `τ_{≥a} K` is the cokernel of `K^{a-1} ⟶ K^a`. -/
private theorem nonempty_truncGE_X_iso_cokernel (K : CochainComplex Y.Modules ℤ) (a : ℤ) :
    Nonempty ((K.truncGE a).X a ≅ cokernel (K.d (a - 1) a)) :=
  ⟨K.truncGEXIsoOpcycles a ≪≫
    (K.opcyclesIsCokernel (a - 1) a (by
      apply (ComplexShape.up ℤ).prev_eq'
      change a - 1 + 1 = a
      lia)).coconePointUniqueUpToIso (colimit.isColimit _)⟩

/-- A complex with Tor amplitude in `[a, b]` represents the same object as `τ_{≥a} K`. -/
private theorem isIso_Q_map_πTruncGE_of_hasTorAmplitude
    (hamp : HasTorAmplitude Y.toRingedSpace (DerivedCategory.Q.obj K) a b) :
    IsIso (DerivedCategory.Q.map (K.πTruncGE a)) := by
  have hE : (DerivedCategory.Q.obj K).IsGE a := by
    rw [DerivedCategory.isGE_iff]
    exact fun i hi ↦ DCAG.Cohomology.TorAmplitude.isZero_homology_of_hasTorAmplitude
      (X := Y.toRingedSpace) _ a b hamp i (by simp only [Set.mem_Icc]; lia)
  have : K.IsGE a := (DerivedCategory.isGE_Q_obj_iff K a).mp hE
  infer_instance

/-- Let `K` be a bounded above complex of finite free modules with Tor amplitude in `[a, b]`. Then
the terms of `τ_{≥a} K` in the degrees `≥ a` are finite locally free. -/
private theorem isFiniteLocallyFree_truncGE_X (hn : ∀ i : ℤ, n < i → IsZero (K.X i))
    (hfree : ∀ i : ℤ, ∃ I : Type u, Finite I ∧
      Nonempty (K.X i ≅ SheafOfModules.free (R := Y.ringCatSheaf) I))
    (hamp : HasTorAmplitude Y.toRingedSpace (DerivedCategory.Q.obj K) a b) (i : ℤ) (hi : a ≤ i) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((K.truncGE a).X i) := by
  rcases hi.eq_or_lt with rfl | hi
  · obtain ⟨e⟩ := nonempty_truncGE_X_iso_cokernel K a
    exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso e.symm
      (h := isFiniteLocallyFree_cokernel Y K a b n hn hfree hamp)
  · have := isIso_πTruncGE_f K a i hi
    exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso
      (asIso ((K.πTruncGE a).f i)) (h := isFiniteLocallyFree_of_iso_free (K.X i) (hfree i))

/-- If the terms of `K` vanish above the degree `n`, then `τ_{≥a} K` has finitely many nonzero
terms. -/
private theorem finite_setOf_not_isZero_truncGE_X (hn : ∀ i : ℤ, n < i → IsZero (K.X i)) :
    {i : ℤ | ¬ IsZero ((K.truncGE a).X i)}.Finite := by
  refine (Set.finite_Icc a (max n a)).subset fun i hi ↦ ⟨?_, ?_⟩ <;> by_contra hc
  · exact hi (CochainComplex.isZero_of_isStrictlyGE _ a i (by lia))
  · have := isIso_πTruncGE_f K a i (by lia)
    exact hi ((hn i (by lia)).of_iso (asIso ((K.πTruncGE a).f i)).symm)

/-- Let `K` be a bounded above complex of finite free modules with Tor amplitude in `[a, b]`, and
suppose that morphisms from finite locally free modules in degree `m` to finite locally free modules
in degree `k` vanish for `k + n₀ ≤ m`. Then every morphism from `K` to a finite locally free module
in degree `k` with `k + n₀ ≤ a` vanishes. -/
private theorem subsingleton_hom_singleFunctor_of_hasTorAmplitude
    (hn : ∀ i : ℤ, n < i → IsZero (K.X i))
    (hfree : ∀ i : ℤ, ∃ I : Type u, Finite I ∧
      Nonempty (K.X i ≅ SheafOfModules.free (R := Y.ringCatSheaf) I))
    (hamp : HasTorAmplitude Y.toRingedSpace (DerivedCategory.Q.obj K) a b) {n₀ : ℤ}
    (hExt : ∀ ℰ F : Y.Modules, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} ℰ →
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F → ∀ m k : ℤ, k + n₀ ≤ m →
        Subsingleton ((DerivedCategory.singleFunctor Y.Modules m).obj ℰ ⟶
          (DerivedCategory.singleFunctor Y.Modules k).obj F))
    {F : Y.Modules} (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F) {k : ℤ}
    (hk : k + n₀ ≤ a) :
    Subsingleton (DerivedCategory.Q.obj K ⟶ (DerivedCategory.singleFunctor Y.Modules k).obj F) := by
  have := isIso_Q_map_πTruncGE_of_hasTorAmplitude hamp
  refine subsingleton_hom_of_iso (asIso (DerivedCategory.Q.map (K.πTruncGE a))) (Iso.refl _) ?_
  refine subsingleton_hom_Q_obj_of_singleFunctor _ (finite_setOf_not_isZero_truncGE_X hn) _
    fun i ↦ ?_
  by_cases hi : a ≤ i
  · exact hExt _ F (isFiniteLocallyFree_truncGE_X hn hfree hamp i hi) hF i k (by lia)
  · exact subsingleton_hom_of_isZero_source
      ((DerivedCategory.singleFunctor Y.Modules i).map_isZero
        (CochainComplex.isZero_of_isStrictlyGE _ a i (by lia)))

/-- Let `K` be a bounded above complex of finite free modules with Tor amplitude in `[a, b]`. If
every morphism from `K` to the bottom term `F` of `τ_{≥a} K` in degree `a` vanishes, then
`F[-a-1] ⊕ K` is represented by the stupid truncation `σ_{≥a+1} K`. -/
private theorem nonempty_biprod_iso_stupidTrunc_of_hasTorAmplitude
    (hamp : HasTorAmplitude Y.toRingedSpace (DerivedCategory.Q.obj K) a b)
    (hK : Subsingleton (DerivedCategory.Q.obj K ⟶
      (DerivedCategory.singleFunctor Y.Modules a).obj ((K.truncGE a).X a))) :
    Nonempty (((DerivedCategory.singleFunctor Y.Modules (a + 1)).obj ((K.truncGE a).X a) ⊞
      DerivedCategory.Q.obj K) ≅
        DerivedCategory.Q.obj (K.stupidTrunc (ComplexShape.embeddingUpIntGE (a + 1)))) := by
  have := isIso_Q_map_πTruncGE_of_hasTorAmplitude hamp
  let e := asIso (DerivedCategory.Q.map (K.πTruncGE a))
  have : Subsingleton (DerivedCategory.Q.obj (K.truncGE a) ⟶
      (DerivedCategory.singleFunctor Y.Modules a).obj ((K.truncGE a).X a)) :=
    subsingleton_hom_of_iso e.symm (Iso.refl _) hK
  obtain ⟨s⟩ := nonempty_biprod_iso_stupidTrunc (K.truncGE a) a
  have := isIso_stupidTruncMap K _ (K.πTruncGE a) (a + 1)
    fun i hi ↦ isIso_πTruncGE_f K a i (by lia)
  exact ⟨biprod.mapIso (Iso.refl _) e ≪≫ s ≪≫ (DerivedCategory.Q.mapIso (asIso
    (HomologicalComplex.stupidTruncMap (K.πTruncGE a)
      (ComplexShape.embeddingUpIntGE (a + 1))))).symm⟩

end Truncation

/-! ### Perfect complexes on a quasi-compact open -/

/-- Let `X` be an affine scheme and `U ⊆ X` a quasi-compact open. For every perfect object `E` of
`D(𝒪_U)` there are an integer `r`, a finite locally free `𝒪_U`-module `ℱ` and a perfect complex `P`
of `𝒪_X`-modules with `ℱ[-r] ⊕ E ≅ P|_U`. -/
@[stacks 08EG]
theorem exists_finiteLocallyFree_biprod_iso_restrict_of_isPerfect
    (X : Scheme.{u}) [IsAffine X] (U : X.Opens) (hU : IsCompact (U : Set X))
    (E : DerivedCategory U.toScheme.Modules)
    (hE : IsPerfect (X := U.toScheme.toRingedSpace) E) :
    ∃ (r : ℤ) (F : U.toScheme.Modules) (P : CochainComplex (OXMod.{u, u, u} X.toRingedSpace) ℤ),
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F ∧
      IsPerfectComplex P ∧
      Nonempty (((DerivedCategory.singleFunctor U.toScheme.Modules r).obj F ⊞ E) ≅
        DerivedCategory.Q.obj
          (((RingedSpace.restrictModules.{u, u, u} X.toRingedSpace
            U).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) := by
  have : CompactSpace U.toScheme.carrier := isCompact_iff_compactSpace.mp hU
  obtain ⟨n₀, hn₀, hExt⟩ := exists_subsingleton_hom_singleFunctor_of_isCompact (X := X) U hU
  obtain ⟨hpc, htor⟩ := (isPerfect_iff_isPseudoCoherent_and_locallyHasFiniteTorDimension
    (X := U.toScheme.toRingedSpace) E).mp hE
  obtain ⟨G, ⟨n, hn⟩, hG, ⟨eG⟩⟩ := AlgebraicGeometry.exists_boundedAbove_finiteFree_lift
    X U hU E hpc
  obtain ⟨a, b, hamp⟩ :=
    exists_hasTorAmplitude_of_locallyHasFiniteTorDimension U.toScheme E htor
  let R := RingedSpace.restrictModules.{u, u} X.toRingedSpace U
  let K : CochainComplex U.toScheme.Modules ℤ :=
    (R.mapHomologicalComplex (ComplexShape.up ℤ)).obj G
  have hKfree (i : ℤ) : ∃ I : Type u, Finite I ∧
      Nonempty (K.X i ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) I) :=
    iso_free_restrict U (G.X i) (hG i)
  have hKn (i : ℤ) (hi : n < i) : IsZero (K.X i) := R.map_isZero (hn i hi)
  have eK : DerivedCategory.Q.obj K ≅ E := eG
  have hK (c : ℤ) (hc : c ≤ a) :
      HasTorAmplitude U.toScheme.toRingedSpace (DerivedCategory.Q.obj K) c b :=
    HasTorAmplitude.mono.{u, u + 1}
      (HasTorAmplitude.of_iso.{u, u + 1} hamp eK) hc le_rfl
  have hF := isFiniteLocallyFree_truncGE_X hKn hKfree (hK (a - n₀) (by lia)) (a - n₀) le_rfl
  obtain ⟨s⟩ := nonempty_biprod_iso_stupidTrunc_of_hasTorAmplitude (hK (a - n₀) (by lia))
    (subsingleton_hom_singleFunctor_of_hasTorAmplitude hKn hKfree (hK a le_rfl) hExt hF (by lia))
  obtain ⟨e⟩ := nonempty_map_stupidTrunc_iso R G (a - n₀ + 1)
  exact ⟨a - n₀ + 1, _, G.stupidTrunc (ComplexShape.embeddingUpIntGE (a - n₀ + 1)), hF,
    isPerfectComplex_stupidTrunc X G _ n hn hG,
    ⟨biprod.mapIso (Iso.refl _) eK.symm ≪≫ s ≪≫ (DerivedCategory.Q.mapIso e).symm⟩⟩

end DCAG.DerivedQCoh.OpenLift
