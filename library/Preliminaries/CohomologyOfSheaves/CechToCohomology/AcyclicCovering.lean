/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/AcyclicCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.ComparisonToDerivedSections
public import Preliminaries.DerivedCategories.ShortComplex.DiscreteFunctorCategory

/-!
# Čech cohomology of an acyclic open covering

Let `(X, O)` be a ringed space, `U` an open subset covered by a family `Ui`, and `F` a sheaf of
`O`-modules whose higher cohomology vanishes on every nonempty finite intersection of members of the
covering.  Then the Čech cohomology of the covering is the cohomology of `F` over `U`
([Stacks, Tag 01ET]).

The comparison `cechCohomologyToCohomology` of Čech cohomology with cohomology is an isomorphism
because the rows of the Čech bicomplex of an injective resolution of `F` are exact away from degree
zero: a row is a product of the complexes of sections of the resolution over the intersections, and
products are exact in `ModuleCat`.

## Main definitions

* `overSectionsFunctor O U Y`: sections over an object `Y` of the slice over `U`, as an
  `O(U)`-module.
* `cechTermFunctor O U Ui hU n`: the Čech `n`-cochains of the covering, as a functor.

## Main results

* `isIso_cechCohomologyToCohomology_app`: the comparison is an isomorphism.

## References

* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
* [Stacks Project, Tag 01EQ](https://stacks.math.columbia.edu/tag/01EQ)
* [Stacks Project, Tag 0133](https://stacks.math.columbia.edu/tag/0133)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.CechSheaf
open DCAG.Cohomology.CechDerived
open DCAG.Cohomology.CechTotalComparison (extendXIso_naturality isIso_kernelLift_of_mono_of_exact
  resolutionAug resolutionAug_comp_d isIso_kernelLift_resolutionAug)
open DCAG.TotalComplexQuasiIso HomologicalComplex₂

universe u

namespace DCAG.Cohomology.CechAcyclic

attribute [local instance] HasDerivedCategory.standard

/-! ### Sections over one object of the slice category -/

variable {X : Type u} [TopologicalSpace X]
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {I : Type u} (U : Opens X) (Ui : I → Opens X) (hU : U = ⨆ i, Ui i)

/-- **Sections over an object of the slice over `U`**, as a functor of the sheaf of modules and
as a module over `O(U)`.  The Čech cochains of the covering in a fixed degree are the product of
these over the tuples of members of the covering. -/
def overSectionsFunctor (Y : Over U) :
    SheafOfModules.{u} O ⥤ ModuleCat.{u} (SectionRing O U) :=
  sectionsPresheafFunctor (R := O) U ⋙
    (CategoryTheory.evaluation (Over U)ᵒᵖ (ModuleCat.{u} (SectionRing O U))).obj (op Y)

/-- **Sections over an object of the slice are sections over the underlying open subset**, with
the `O(U)`-action obtained by restriction of scalars along the structure morphism. -/
def overSectionsFunctorIso (Y : Over U) :
    overSectionsFunctor O U Y ≅
      _root_.SheafOfModules.evaluation.{u} O (op ((Over.forget U).obj Y)) ⋙
        ModuleCat.restrictScalars
          ((O.obj.map ((Over.forget U).op.map (Over.mkIdTerminal.op.to (op Y)))).hom) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- **Sections over an object of the slice preserve finite limits.** -/
instance preservesFiniteLimits_overSectionsFunctor (Y : Over U) :
    PreservesFiniteLimits (overSectionsFunctor O U Y) :=
  preservesFiniteLimits_of_natIso (overSectionsFunctorIso O U Y).symm

instance preservesZeroMorphisms_overSectionsFunctor (Y : Over U) :
    (overSectionsFunctor O U Y).PreservesZeroMorphisms := by
  dsimp only [overSectionsFunctor]
  infer_instance

/-- **Restriction to the slice over `U` is additive.** -/
instance additive_sectionsPresheafFunctor : (sectionsPresheafFunctor (R := O) U).Additive where
  map_add := rfl

instance additive_overSectionsFunctor (Y : Over U) : (overSectionsFunctor O U Y).Additive := by
  dsimp only [overSectionsFunctor]
  infer_instance

/-- If `F ≅ G` and `G` takes the short complex of `K` in degree `q` to an exact one, then `F` takes
`K` to a complex which is exact in degree `q`. -/
private theorem exactAt_mapHomologicalComplex_of_iso {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] {F G : C ⥤ D} [F.PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] (e : F ≅ G) (K : CochainComplex C ℤ) (q : ℤ)
    (h : ((K.sc q).map G).Exact) :
    ((F.mapHomologicalComplex (up ℤ)).obj K).ExactAt q := by
  rw [HomologicalComplex.exactAt_iff]
  exact ShortComplex.exact_of_iso (ShortComplex.mapNatIso (K.sc q) e).symm h

/-- **The sections of an injective resolution over an object of the slice are exact away from
degree zero**, as soon as the higher cohomology of the resolved sheaf vanishes on the underlying
open subset. -/
lemma exactAt_overSections_cochainComplex (Y : Over U)
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : SheafOfModules.{u} O}
    (J : InjectiveResolution F)
    (hY : ∀ n : ℕ, 0 < n →
      IsZero (((_root_.SheafOfModules.evaluation.{u} O
        (op ((Over.forget U).obj Y))).rightDerived n).obj F))
    (q : ℤ) (hq : q ≠ 0) :
    (((overSectionsFunctor O U Y).mapHomologicalComplex (up ℤ)).obj
      J.cochainComplex).ExactAt q := by
  have h := InjectiveResolution.exactAt_mapHomologicalComplex_cochainComplex
    (_root_.SheafOfModules.evaluation.{u} O (op ((Over.forget U).obj Y))) J hY q hq
  rw [HomologicalComplex.exactAt_iff] at h
  exact exactAt_mapHomologicalComplex_of_iso (overSectionsFunctorIso O U Y) _ q
    (h.map (ModuleCat.restrictScalars
      ((O.obj.map ((Over.forget U).op.map (Over.mkIdTerminal.op.to (op Y)))).hom)))

/-! ### The Čech cochain functor in a fixed degree is a product -/

/-- **The Čech cochains of the covering in a fixed degree.** -/
def cechTermFunctor (n : ℕ) : SheafOfModules.{u} O ⥤ ModuleCat.{u} (SectionRing O U) :=
  cechComplexNatFunctor O U Ui hU ⋙
    HomologicalComplex.eval (ModuleCat.{u} (SectionRing O U)) (up ℕ) n

/-- The family, indexed by the tuples of members of the covering, whose product is the Čech
cochains in degree `n`. -/
def cechEvalFamily (n : ℕ) :
    SheafOfModules.{u} O ⥤
      (Discrete (Fin (n + 1) → I) ⥤ ModuleCat.{u} (SectionRing O U)) where
  obj F := Discrete.functor fun x ↦
    (overSectionsFunctor O U (inter (coverObject Ui hU) x)).obj F
  map f := Discrete.natTrans fun x ↦
    (overSectionsFunctor O U (inter (coverObject Ui hU) x.as)).map f

/-- **The Čech cochains in a fixed degree are the product of the sections over the
intersections.** -/
def cechTermFunctorIso (n : ℕ) :
    cechTermFunctor O U Ui hU n ≅ cechEvalFamily O U Ui hU n ⋙ lim :=
  NatIso.ofComponents
    (fun F ↦ IsLimit.conePointUniqueUpToIso
      (isLimitFan (coverObject Ui hU) (sectionsPresheaf U F) n)
      (limit.isLimit ((cechEvalFamily O U Ui hU n).obj F))) fun {F G} f ↦ by
    refine limit.hom_ext (F := (cechEvalFamily O U Ui hU n).obj G) fun ⟨x⟩ ↦ ?_
    have h (H : SheafOfModules.{u} O) := IsLimit.conePointUniqueUpToIso_hom_comp
      (isLimitFan (coverObject Ui hU) (sectionsPresheaf U H) n)
      (limit.isLimit ((cechEvalFamily O U Ui hU n).obj H)) ⟨x⟩
    refine (Category.assoc _ _ _).trans ((whisker_eq _ (h G)).trans ?_)
    refine (cech_map_comp_π (coverObject Ui hU) ((sectionsPresheafFunctor U).map f) n x).trans ?_
    refine (eq_whisker (h F).symm _).trans ((Category.assoc _ _ _).trans ?_)
    have hf : (cechEvalFamily O U Ui hU n ⋙ lim).map f ≫
        limit.π ((cechEvalFamily O U Ui hU n).obj G) ⟨x⟩ =
          limit.π ((cechEvalFamily O U Ui hU n).obj F) ⟨x⟩ ≫
            (overSectionsFunctor O U (inter (coverObject Ui hU) x)).map f := limMap_π _ _
    exact (whisker_eq _ hf.symm).trans (Category.assoc _ _ _).symm

instance preservesFiniteLimits_cechEvalFamily (n : ℕ) :
    PreservesFiniteLimits (cechEvalFamily O U Ui hU n) :=
  preservesFiniteLimits_of_evaluation _ fun ⟨x⟩ ↦
    preservesFiniteLimits_overSectionsFunctor O U (inter (coverObject Ui hU) x)

/-- **The Čech cochain functor in a fixed degree preserves finite limits.** -/
instance preservesFiniteLimits_cechTermFunctor (n : ℕ) :
    PreservesFiniteLimits (cechTermFunctor O U Ui hU n) :=
  preservesFiniteLimits_of_natIso (cechTermFunctorIso O U Ui hU n).symm

instance preservesZeroMorphisms_cechTermFunctor (n : ℕ) :
    (cechTermFunctor O U Ui hU n).PreservesZeroMorphisms := by
  dsimp only [cechTermFunctor]
  infer_instance

section Acyclic

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {F : SheafOfModules.{u} O}
  (J : InjectiveResolution F)

/-- **The Čech cochains of an injective resolution in a fixed degree form a complex exact away
from resolution degree zero.** -/
lemma exactAt_cechTerm_cochainComplex (n : ℕ)
    (hac : ∀ (r : ℕ) (s : Fin (r + 1) → I) (m : ℕ), 0 < m →
      IsZero (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived m).obj F))
    (q : ℤ) (hq : q ≠ 0) :
    (((cechTermFunctor O U Ui hU n).mapHomologicalComplex (up ℤ)).obj
      J.cochainComplex).ExactAt q := by
  have h : ((J.cochainComplex.sc q).map (cechEvalFamily O U Ui hU n)).Exact := by
    refine ShortComplex.exact_of_app_discrete _ fun ⟨x⟩ ↦ ?_
    have hx : (Over.forget U).obj (inter (coverObject Ui hU) x) = ⨅ a, Ui (x a) :=
      (inter_coverObject_left ..).trans (inter_eq_iInf _ _)
    exact (HomologicalComplex.exactAt_iff _ _).1 <|
      exactAt_overSections_cochainComplex O U (inter (coverObject Ui hU) x) J
        (fun m hm ↦ hx ▸ hac n x m hm) q hq
  exact exactAt_mapHomologicalComplex_of_iso (cechTermFunctorIso O U Ui hU n) _ q
    (h.map (lim : (Discrete (Fin (n + 1) → I) ⥤ ModuleCat.{u} (SectionRing O U)) ⥤ _))

/-! ### The rows of the Čech bicomplex are resolutions -/

/-- In a Čech degree in the range of the embedding, the integer-indexed Čech complex is the Čech
cochain functor of that degree. -/
def cechEvalIso (i : ℕ) :
    cechComplexIntFunctor O U Ui hU ⋙
        HomologicalComplex.eval (ModuleCat.{u} (SectionRing O U)) (up ℤ) (i : ℤ) ≅
      cechTermFunctor O U Ui hU i :=
  NatIso.ofComponents
    (fun G ↦ HomologicalComplex.extendXIso ((cechComplexNatFunctor O U Ui hU).obj G)
      embeddingUpNat (ComplexShape.embeddingUpNat_f i))
    (fun {_ _} f ↦ extendXIso_naturality ((cechComplexNatFunctor O U Ui hU).map f)
      (ComplexShape.embeddingUpNat_f i))

/-- **The rows of the Čech bicomplex of an injective resolution are exact away from resolution
degree zero.** -/
lemma exactAt_cechBicomplexFlip_X (hac : ∀ (r : ℕ) (s : Fin (r + 1) → I) (m : ℕ), 0 < m →
      IsZero (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived m).obj F))
    (p q : ℤ) (hq : q ≠ 0) :
    (((cechBicomplex O U Ui hU J.cochainComplex).flip).X p).ExactAt q := by
  rcases lt_or_ge p 0 with hp | hp
  · exact HomologicalComplex.ExactAt.of_isZero
      (isZero_cechBicomplex_X_X O U Ui hU J.cochainComplex q p (Or.inr hp))
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    have hiso : ((cechBicomplex O U Ui hU J.cochainComplex).flip).X (i : ℤ) ≅
        ((cechTermFunctor O U Ui hU i).mapHomologicalComplex (up ℤ)).obj J.cochainComplex :=
      (NatIso.mapHomologicalComplex (cechEvalIso O U Ui hU i) (up ℤ)).app J.cochainComplex
    exact (exactAt_cechTerm_cochainComplex O U Ui hU J i hac q hq).of_iso hiso.symm

/-- For a Čech degree `i ≥ 0` the short complex of the augmentation and the first differential of
the row is the image of `0 → F → J⁰ → J¹` under the Čech cochain functor. -/
private def shortComplexCechRowIso (i : ℕ)
    (hβ : ((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).f (i : ℤ) ≫
      (((cechBicomplex O U Ui hU J.cochainComplex).flip).X (i : ℤ)).d 0 1 = 0) :
    (ShortComplex.mk (resolutionAug J) (J.cochainComplex.d 0 1) (resolutionAug_comp_d J)).map
        (cechTermFunctor O U Ui hU i) ≅ ShortComplex.mk _ _ hβ :=
  ShortComplex.isoMk ((cechEvalIso O U Ui hU i).app F).symm
    ((cechEvalIso O U Ui hU i).app (J.cochainComplex.X 0)).symm
    ((cechEvalIso O U Ui hU i).app (J.cochainComplex.X 1)).symm
    ((cechEvalIso O U Ui hU i).inv.naturality (resolutionAug J)).symm
    ((cechEvalIso O U Ui hU i).inv.naturality (J.cochainComplex.d 0 1)).symm

/-- **The kernel condition of [Stacks, Tag 0133] for the rows of the Čech bicomplex**: the Čech
complex of the resolved sheaf is, in each Čech degree, a kernel of the first differential of the
row. -/
lemma inducesIsoKernel_cechBetaRow (p : ℤ) :
    ∃ hβ : ((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).f p ≫
        (((cechBicomplex O U Ui hU J.cochainComplex).flip).X p).d 0 1 = 0,
      IsIso (kernel.lift ((((cechBicomplex O U Ui hU J.cochainComplex).flip).X p).d 0 1)
        (((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).f p) hβ) := by
  have hz := resolutionAug_comp_d J
  have hβ : ((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).f p ≫
      (((cechBicomplex O U Ui hU J.cochainComplex).flip).X p).d 0 1 = 0 := by
    have h : (cechComplexIntFunctor O U Ui hU).map (resolutionAug J) ≫
        (cechComplexIntFunctor O U Ui hU).map (J.cochainComplex.d 0 1) = 0 := by
      rw [← Functor.map_comp, hz, Functor.map_zero]
    exact (HomologicalComplex.comp_f _ _ p).symm.trans (HomologicalComplex.congr_hom h p)
  refine ⟨hβ, ?_⟩
  have hker := isIso_kernelLift_resolutionAug J
  have hmonoξ : Mono (resolutionAug J) := by
    rw [← kernel.lift_ι (J.cochainComplex.d 0 1) (resolutionAug J) hz]
    infer_instance
  rcases lt_or_ge p 0 with hp | hp
  · refine (isZero_cechComplexIntFunctor_X O U Ui hU F p hp).isIso ?_ _
    exact IsZero.of_mono (kernel.ι _)
      (isZero_cechBicomplex_X_X O U Ui hU J.cochainComplex 0 p (Or.inr hp))
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    have hS : (ShortComplex.mk (resolutionAug J) (J.cochainComplex.d 0 1) hz).Exact :=
      (ShortComplex.exact_iff_epi_kernel_lift _).2 inferInstance
    have hexT := hS.map_of_mono_of_preservesKernel (cechTermFunctor O U Ui hU i) hmonoξ
      inferInstance
    have hmono : Mono (((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).f (i : ℤ)) := by
      have hnat := (cechEvalIso O U Ui hU i).hom.naturality (resolutionAug J)
      exact mono_of_mono_fac (h := (cechEvalIso O U Ui hU i).hom.app F ≫
        (cechTermFunctor O U Ui hU i).map (resolutionAug J)) hnat
    exact @isIso_kernelLift_of_mono_of_exact _ _ _ _ _ _ _ _ _ hmono
      (ShortComplex.exact_of_iso (shortComplexCechRowIso O U Ui hU J i hβ) hexT)

/-- **The augmentation `β`**, as a morphism into the zeroth row of the flipped Čech bicomplex:
in Čech degree `p` it is the Čech `p`-cochains of the augmentation `F ⟶ J⁰`. -/
def cechBetaRow :
    (cechComplexIntFunctor O U Ui hU).obj F ⟶
      rowZero ((cechBicomplex O U Ui hU J.cochainComplex).flip) where
  f p := ((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).f p
  comm' p p' _ := ((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).comm p p'

/-- The components of `cechBetaRow`. -/
@[simp]
lemma cechBetaRow_f (p : ℤ) :
    (cechBetaRow O U Ui hU J).f p =
      ((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).f p := rfl

/-- **The antidiagonals of the flipped Čech bicomplex are finite.** -/
lemma diagonalFinite_cechBicomplexFlip :
    HomologicalComplex₂.DiagonalFinite ((cechBicomplex O U Ui hU J.cochainComplex).flip) := by
  refine fun n ↦ (Set.finite_Icc (0 : ℤ) n).subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq] at hp
  refine Set.mem_Icc.2 ⟨?_, ?_⟩
  · by_contra h
    exact hp (isZero_cechBicomplex_X_X O U Ui hU J.cochainComplex (n - p) p (Or.inr (by lia)))
  · by_contra h
    exact hp (isZero_cechBicomplex_X_X O U Ui hU J.cochainComplex (n - p) p
      (Or.inl (J.cochainComplex.isZero_of_isStrictlyGE 0 (n - p) (by lia))))

/-- **The rows of the Čech bicomplex of an injective resolution of an acyclic sheaf `F` are
resolutions of the Čech cochains of `F`**, that is, the columns of the flipped bicomplex are. -/
theorem hypotheses_cechBetaRow (hac : ∀ (r : ℕ) (s : Fin (r + 1) → I) (m : ℕ), 0 < m →
      IsZero
        (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived m).obj F)) :
    HomologicalComplex₂.IsColumnResolution ((cechComplexIntFunctor O U Ui hU).obj F)
      ((cechBicomplex O U Ui hU J.cochainComplex).flip) (cechBetaRow O U Ui hU J) where
  diagonalFinite := diagonalFinite_cechBicomplexFlip O U Ui hU J
  zero_of_neg p q hq := isZero_cechBicomplex_X_X O U Ui hU J.cochainComplex q p
    (Or.inl (J.cochainComplex.isZero_of_isStrictlyGE 0 q (by lia)))
  exactAt_of_ne_zero p q hq := exactAt_cechBicomplexFlip_X O U Ui hU J hac p q hq
  inducesIsoKernel p := inducesIsoKernel_cechBetaRow O U Ui hU J p

/-! ### The comparison is an isomorphism -/

/-- The components of the comparison map from the Čech complex of `F` to the total complex of the
Čech bicomplex, given by the augmentation of the rows. -/
lemma comparisonMapP_totalFlipIso_f (hac : ∀ (r : ℕ) (s : Fin (r + 1) → I) (m : ℕ), 0 < m →
      IsZero (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived m).obj F))
    (p : ℤ) :
    (HomologicalComplex₂.comparisonMapP ((cechComplexIntFunctor O U Ui hU).obj F)
          ((cechBicomplex O U Ui hU J.cochainComplex).flip) (cechBetaRow O U Ui hU J)
          (hypotheses_cechBetaRow O U Ui hU J hac) ≫
        ((cechBicomplex O U Ui hU J.cochainComplex).totalFlipIso (up ℤ)).hom).f p =
      ((cechComplexIntFunctor O U Ui hU).map (resolutionAug J)).f p ≫
        (cechBicomplex O U Ui hU J.cochainComplex).ιTotal (up ℤ) 0 p p (by simp) := by
  rw [HomologicalComplex.comp_f, HomologicalComplex₂.comparisonMapP_f, Category.assoc,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  have hσ : (up ℤ).σ (up ℤ) (up ℤ) 0 p = 1 := by simp
  exact whisker_eq _ ((congrArg (· • _) hσ).trans (one_smul _ _))

/-- The augmentation `β : Č•(Ui, F) ⟶ Tot(Č•(Ui, J•))` is the comparison map
`HomologicalComplex₂.comparisonMapP` of the rows. -/
lemma cechBetaRes_eq (hac : ∀ (r : ℕ) (s : Fin (r + 1) → I) (m : ℕ), 0 < m →
      IsZero
        (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived m).obj F)) :
    cechBetaRes O U Ui hU J =
      HomologicalComplex₂.comparisonMapP ((cechComplexIntFunctor O U Ui hU).obj F)
          ((cechBicomplex O U Ui hU J.cochainComplex).flip) (cechBetaRow O U Ui hU J)
          (hypotheses_cechBetaRow O U Ui hU J hac) ≫
        ((cechBicomplex O U Ui hU J.cochainComplex).totalFlipIso (up ℤ)).hom :=
  HomologicalComplex.hom_ext _ _ fun p ↦
    (cechBeta_f O U Ui hU J.cochainComplex (resolutionAug J) (resolutionAug_comp_d J) p).trans
      (comparisonMapP_totalFlipIso_f O U Ui hU J hac p).symm

/-- **The augmentation `β` is a quasi-isomorphism** for an acyclic covering. -/
lemma quasiIso_cechBetaRes (hac : ∀ (r : ℕ) (s : Fin (r + 1) → I) (m : ℕ), 0 < m →
      IsZero
        (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived m).obj F)) :
    QuasiIso (cechBetaRes O U Ui hU J) := by
  have hq := quasiIso_comparisonMapP ((cechComplexIntFunctor O U Ui hU).obj F)
    ((cechBicomplex O U Ui hU J.cochainComplex).flip) (cechBetaRow O U Ui hU J)
    (hypotheses_cechBetaRow O U Ui hU J hac)
  rw [cechBetaRes_eq O U Ui hU J hac]
  infer_instance

/-- **The comparison at an injective resolution is an isomorphism** for an acyclic covering. -/
lemma isIso_cechComparison (hac : ∀ (r : ℕ) (s : Fin (r + 1) → I) (m : ℕ), 0 < m →
      IsZero
        (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived m).obj F)) :
    IsIso (cechComparison O U Ui hU J) := by
  have hβ := quasiIso_cechBetaRes O U Ui hU J hac
  have hQβ : IsIso (DerivedCategory.Q.map (cechBetaRes O U Ui hU J)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hβ
  dsimp only [cechComparison]
  infer_instance

end Acyclic

/-- **The Čech-to-derived-sections transformation is an isomorphism at a sheaf of modules which
is acyclic on the intersections of the covering.** -/
lemma isIso_cechToDerivedGlobalSections_app
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (F : SheafOfModules.{u} O)
    (hac : ∀ (r : ℕ) (s : Fin (r + 1) → I) (m : ℕ), 0 < m →
      IsZero
        (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived m).obj F)) :
    IsIso ((cechToDerivedGlobalSections O U Ui hU).app F) := by
  refine (ObjectProperty.isIso_hom_iff _).1 ?_
  exact isIso_cechComparison O U Ui hU (InjectiveResolution.of F) hac

/-- **Čech cohomology of an acyclic covering** ([Stacks, Tag 01ET]). An open covering `U = ⋃ Uᵢ`
whose nonempty finite intersections are acyclic for a sheaf of modules `F` computes the cohomology
of `F` by its Čech complex: the canonical comparison `Ȟᵖ(𝒰, F) ⟶ Hᵖ(U, F)` is an isomorphism of
`O(U)`-modules. -/
@[stacks 01ET "the comparison of Tag 01EQ is an isomorphism in every degree"]
theorem isIso_cechCohomologyToCohomology_app
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (F : SheafOfModules.{u} O)
    (hacyclic : ∀ (r : ℕ) (s : Fin (r + 1) → I) (q : ℕ), 0 < q →
      IsZero (((_root_.SheafOfModules.evaluation.{u} O (op (⨅ k, Ui (s k)))).rightDerived q).obj F))
    (p : ℕ) :
    IsIso ((cechCohomologyToCohomology O U Ui hU (p : ℤ)).app F) := by
  have hτ : IsIso ((cechToDerivedGlobalSections O U Ui hU).app F) :=
    isIso_cechToDerivedGlobalSections_app O U Ui hU F hacyclic
  simp only [cechCohomologyToCohomology, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.whiskerRight_app]
  infer_instance

end DCAG.Cohomology.CechAcyclic

end
