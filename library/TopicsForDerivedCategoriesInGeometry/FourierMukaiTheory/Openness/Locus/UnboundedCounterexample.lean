/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Chow.GenericFibreResidueFieldSquare
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.CommutativeAlgebra.Spectrum.ZeroIntersection
public import Preliminaries.HomologicalAlgebra.AdditiveCategories.BiprodEndomorphism
public import SchemeTheory.GroupoidSchemes.FiniteFlatQuotient.FieldObjectDivision
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.UnboundedCounterexample
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.RepresentedGlobalSections
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.MonoKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Restriction

/-!
# A Fourier--Mukai locus that is not open

Let `p₁, p₂, …` be different prime numbers and `t_n : Spec 𝔽_{p_n} ⟶ Spec ℤ` the closed immersions.
On `S = Y₁ = Y₂ = Spec ℤ`, with `f₁` and `f₂` the identity, the kernel

`K = 𝒪 ⊕ ⨁_{n ≥ 1} (t_n)_*𝒪[n] ∈ D^-_coh(S)`

(`DCAG.BaseChange.primeSkyscraperKernel`, [GL26, Example 12.10]) has the fibre `𝟭` at the points
other than the `p_n`, and the fibre `E ↦ E ⊕ E[n] ⊕ E[n+1]`, which is not fully faithful, at `p_n`.
So `FM(K)` and `fm(K)` are the complement of `{p₁, p₂, …}`, which is not open: the boundedness of
the kernel cannot be dropped in the theorem that `FM(K)` is open for `K ∈ D^b_coh`
(`isOpen_FMLocus_and_preimage_FMLocus_eq`).

## Main results

* `DCAG.Openness.not_isOpen_FMLocus_primeSkyscraperKernel`: the loci of this kernel are not open.
* `DCAG.Openness.not_bijective_map_id_biprod_shift`: if `𝒪_X ≠ 0`, then
  `End(𝒪_X)` has dimension `1` over `Γ(X, 𝒪_X)` and `End(𝒪_X ⊕ 𝒪_X[a] ⊕ 𝒪_X[b])` has dimension at
  least `3`, so that `E ↦ E ⊕ E[a] ⊕ E[b]` is not fully faithful.

## References

* [GL26] Example 12.10.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Openness

open DCAG.AlgebraicSpace DCAG.Examples DCAG.IntegralTransform

open DCAG.BaseChange DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

/-! ### The endomorphisms of the structure sheaf -/

section Endomorphisms

open scoped IsMulCommutative

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- The ring `Γ(X, 𝒪_X)` of global functions, over which `D(𝒪_X)` is linear.  An abbreviation: its
ring structure is found by instance search. -/
abbrev globalFunctions (X : AlgebraicSpaces B S hS) : Type _ :=
  DCAG.Cohomology.SiteModules.GlobalSectionRing
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)

/-- The modules on `X` form a linear category over the global functions (AxiomMath's
`DCAG.Cohomology.SiteModules.linearSheafOfModules`). -/
local instance instLinearModulesGlobalFunctions :
    Linear (globalFunctions X) (Space.Modules.{u, u} B S hS X.1 X.2) :=
  inferInstanceAs (Linear (globalFunctions X) (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))

/-- `D(𝒪_X)` is linear over the global functions, with the linear structure of the derived category
of a linear abelian category. -/
local instance instLinearDerivedCategoryGlobalFunctions : Linear (globalFunctions X) (D B S hS X) :=
  inferInstanceAs (Linear (globalFunctions X)
    (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)))

/-- The shifts of `D(𝒪_X)` are linear over the global functions. -/
local instance instLinearShiftFunctorGlobalFunctions (n : ℤ) :
    (shiftFunctor (D B S hS X) n).Linear (globalFunctions X) :=
  inferInstanceAs ((shiftFunctor
    (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) n).Linear (globalFunctions X))

/-- **The endomorphisms of `𝒪_X` in `D(𝒪_X)` are the global functions**: `a ↦ a • 𝟙` is a bijection
`Γ(X, 𝒪_X) → End(𝒪_X)`. -/
theorem bijective_smul_id_structureObj :
    Function.Bijective fun a : globalFunctions X ↦ a • 𝟙 (IntegralTransform.structureObj X) := by
  let R := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O
  let F := DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0
  have h (a : globalFunctions X) :
      Elliptic.endUnitSection R (a • 𝟙 (SheafOfModules.unit R)) = a := by
    rw [← DCAG.Cohomology.SiteModules.globalSmul_eq_smul_id]
    exact Subtype.ext (funext fun U ↦ mul_one (a.1 U))
  have h' (a : globalFunctions X) :
      a • 𝟙 (IntegralTransform.structureObj X) = F.map (a • 𝟙 (SheafOfModules.unit R)) :=
    ((F.map_smul a _).trans (congrArg (a • ·) (F.map_id _))).symm
  refine ⟨fun a b hab ↦ ?_, fun φ ↦ ?_⟩
  · have h₁ := F.map_injective ((h' a).symm.trans (hab.trans (h' b)))
    rw [← h a, h₁, h b]
  · obtain ⟨f, rfl⟩ := F.map_surjective φ
    exact ⟨Elliptic.endUnitSection R f, (h' _).trans
      (congrArg F.map (Elliptic.endUnitSection_injective R (h _)))⟩

/-- **`E ↦ E ⊕ E[a] ⊕ E[b]` is not fully faithful** if `𝒪_X ≠ 0`: over `Γ(X, 𝒪_X)`, which is `k`
for `X = Spec k`, the algebra `End(𝒪_X)` has dimension `1`, and the endomorphism algebra of its
image `𝒪_X ⊕ 𝒪_X[a] ⊕ 𝒪_X[b]` has dimension at least `3`. -/
theorem not_bijective_map_id_biprod_shift (hX : ¬ IsZero (IntegralTransform.structureObj X))
    (a b : ℤ) :
    ¬ Function.Bijective ((𝟭 (D B S hS X) ⊞ (shiftFunctor _ a ⊞ shiftFunctor _ b)).map :
      (IntegralTransform.structureObj X ⟶ IntegralTransform.structureObj X) → _) := by
  have : Nontrivial (globalFunctions X) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    refine hX ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← one_smul (globalFunctions X) (𝟙 (IntegralTransform.structureObj X)),
      Subsingleton.elim (1 : globalFunctions X) 0, zero_smul]
  have h₀ (r : globalFunctions X) (hr : r • 𝟙 (IntegralTransform.structureObj X) = 0) : r = 0 :=
    bijective_smul_id_structureObj.1 (hr.trans (zero_smul _ _).symm)
  have h (n : ℤ) (r : globalFunctions X)
      (hr : r • 𝟙 ((shiftFunctor (D B S hS X) n).obj (IntegralTransform.structureObj X)) = 0) : r =
        0 := by
    refine h₀ r ((shiftFunctor (D B S hS X) n).map_injective ?_)
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, hr, Functor.map_zero]
  exact not_bijective_map_id_biprod h₀ (h a) (h b) bijective_smul_id_structureObj.2

end Endomorphisms

variable (B : BigFppfSite.{u}) (p : ℕ+ → ℕ)
  [∀ n, Fact (p n).Prime]

/-! ### The transform and its fibres -/

/-- `Φ_K ≅ - ⊗^L K`, for the kernel `K = 𝒪 ⊕ ⨁_{n ≥ 1} (t_n)_*𝒪[n]` on `Spec ℤ`
([GL26, Example 12.10]). -/
def transformPrimeSkyscraperKernelIso :
    transformOver (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p) ≅
      (tensor _).flip.obj (primeSkyscraperSum B p) :=
  transformOverPullFstIso (𝟙 (BaseChange.specIntSpace B)) (primeSkyscraperSum B p)

/-- `Φ_K(𝒪_S) ≅ K`. -/
def transformPrimeSkyscraperKernelStructureIso :
    (transformOver (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p)).obj
      (structureDerived (BaseChange.specIntSpace B)) ≅ primeSkyscraperSum B p :=
  (transformPrimeSkyscraperKernelIso B p).app _ ≪≫
    (IntegralTransform.tensorLeftUnitor (BaseChange.specIntSpace B)).app (primeSkyscraperSum B p)

/-- **`Φ_K` does not preserve `D^b_coh`**, as `Φ_K(𝒪_S) ≅ K` is not bounded below. -/
theorem not_dbCoh_transform_primeSkyscraperKernel :
    ¬ ∀ E, DbCoh (specIntSpace B) E → DbCoh (specIntSpace B)
      ((transformOver (𝟙 (specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p)).obj E) :=
  fun h ↦ not_dbqc_primeSkyscraperSum B p (Perfectness.dbqc_of_iso
    (transformPrimeSkyscraperKernelStructureIso B p) (h _ (Elliptic.dbCoh_structureObj _)).1)

section Fibre

variable (x : Representative (BaseChange.specIntSpace B))

/-- The fibre of `Φ_K` at `t : Spec k ⟶ S` is `- ⊗^L Lt^*K`, on `S ×_S Spec k ≅ Spec k`. -/
def fibreTransformPrimeSkyscraperKernelIso :
    IntegralTransform.fibreTransform (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) x.hom
      (primeSkyscraperKernel B p) ≅
      (tensor (pullback (𝟙 (BaseChange.specIntSpace B)) x.hom)).flip.obj
        ((pull (pullback.snd (𝟙 _) x.hom)).obj ((pull x.hom).obj (primeSkyscraperSum B p))) :=
  transformOverMapIso _ _ (baseChangeKernelPrimeSkyscraperKernelIso B p x ≪≫
      (BaseChange.pullComp B _ B.contains_terminal _ _).app _) ≪≫
    transformOverPullFstIso (pullback.snd (𝟙 (BaseChange.specIntSpace B)) x.hom) _

/-- **The fibre of `Φ_K` at the points other than the `p_n` is the identity.** -/
theorem nonempty_fibreTransform_iso_of_forall_ne
    (h : ∀ n, ¬ x.Represents (primeFieldPoint B (p n))) :
    Nonempty (IntegralTransform.fibreTransform (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) x.hom
      (primeSkyscraperKernel B p) ≅
      𝟭 (D B _ B.contains_terminal (pullback (𝟙 (BaseChange.specIntSpace B)) x.hom))) := by
  obtain ⟨i⟩ := nonempty_pull_primeSkyscraperSum_iso_of_forall_ne B p x h
  exact ⟨fibreTransformPrimeSkyscraperKernelIso B p x ≪≫
    (tensor _).flip.mapIso ((pull (pullback.snd (𝟙 _) x.hom)).mapIso i ≪≫
      smallEtaleDerivedModulePullbackUnitIso (pullback.snd (𝟙 _) x.hom)) ≪≫
    tensorRightUnitorOfBraiding _⟩

/-- **The fibre of `Φ_K` at `p_n` is `E ↦ E ⊕ E[n] ⊕ E[n+1]`.** -/
theorem nonempty_fibreTransform_iso (hp : Function.Injective p) (n : ℕ+)
    (h : x.Represents (primeFieldPoint B (p n))) :
    Nonempty (IntegralTransform.fibreTransform (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) x.hom
      (primeSkyscraperKernel B p) ≅
      𝟭 (D B _ B.contains_terminal (pullback (𝟙 (BaseChange.specIntSpace B)) x.hom)) ⊞
        (shiftFunctor _ (n : ℤ) ⊞ shiftFunctor _ (n + 1 : ℤ))) := by
  obtain ⟨i⟩ := nonempty_pull_primeSkyscraperSum_iso B p x hp n h
  let q := pullback.snd (𝟙 (BaseChange.specIntSpace B)) x.hom
  let O := structureDerived (pullback (𝟙 (BaseChange.specIntSpace B)) x.hom)
  let u : (pull q).obj (structureDerived x.space) ≅ O := smallEtaleDerivedModulePullbackUnitIso q
  let := instCommShiftSmallEtaleDerivedModulePullback B _ B.contains_terminal q
  have := additive_smallEtaleDerivedModulePullback B _ B.contains_terminal q
  have hb := fun M N ↦ preservesBinaryBiproduct_of_preservesBiproduct (pull q) M N
  let s (m : ℤ) : (pull q).obj ((structureDerived x.space)⟦m⟧) ≅ O⟦m⟧ :=
    ((pull q).commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso u
  let c (m : ℤ) : (tensor _).flip.obj (O⟦m⟧) ≅ shiftFunctor _ m :=
    tensorShiftIso O m ≪≫ Functor.isoWhiskerRight (tensorRightUnitorOfBraiding _) _ ≪≫
      Functor.leftUnitor _
  exact ⟨fibreTransformPrimeSkyscraperKernelIso B p x ≪≫
    (tensor _).flip.mapIso ((pull q).mapIso i ≪≫ (pull q).mapBiprod _ _ ≪≫
      biprod.mapIso u ((pull q).mapBiprod _ _ ≪≫ biprod.mapIso (s n) (s (n + 1)))) ≪≫
    tensorBiprodIso _ _ ≪≫ biprod.mapIso (tensorRightUnitorOfBraiding _)
      (tensorBiprodIso _ _ ≪≫ biprod.mapIso (c n) (c (n + 1)))⟩

/-- The structure sheaf of `S ×_S Spec k ≅ Spec k` is nonzero. -/
theorem not_isZero_structureDerived_pullback :
    ¬ IsZero (structureDerived (pullback (𝟙 (BaseChange.specIntSpace B)) x.hom)) := by
  have : IsAffine ((BigFppfOver.toScheme B _ B.contains_terminal).obj
    (x.siteObject B _ B.contains_terminal _)) :=
    isAffine_toScheme_obj_siteObject B _ B.contains_terminal x
  have hk : IsField Γ((BigFppfOver.toScheme B _ B.contains_terminal).obj
    (x.siteObject B _ B.contains_terminal _), ⊤) :=
    AlgebraicGeometry.isField_sections_of_isoSpecField x.carrier (Iso.refl _)
  have h₀ : ¬ IsZero (structureDerived x.space) :=
    Elliptic.not_isZero_structureObj (Examples.globalFunctionsIsField_of_isField _ hk)
  let q := inv (pullback.snd (𝟙 (BaseChange.specIntSpace B)) x.hom)
  have := additive_smallEtaleDerivedModulePullback B _ B.contains_terminal q
  exact fun h ↦ h₀ (((pull q).map_isZero h).of_iso (smallEtaleDerivedModulePullbackUnitIso q).symm)

/-- **The fibre of `Φ_K` at `p_n` is not fully faithful** on any full subcategory that contains the
structure sheaf, such as `D_qc` and `D^b_coh`. -/
theorem not_fullyFaithfulOn_fibreTransform (hp : Function.Injective p) (n : ℕ+)
    (h : x.Represents (primeFieldPoint B (p n)))
    {P : ObjectProperty (D B _ B.contains_terminal (pullback (𝟙 (BaseChange.specIntSpace B))
      x.hom))}
    [P.IsClosedUnderIsomorphisms] (hP : P (structureDerived _)) :
    ¬ FullyFaithfulOn P P
      (IntegralTransform.fibreTransform (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) x.hom
        (primeSkyscraperKernel B p)) := by
  obtain ⟨i⟩ := nonempty_fibreTransform_iso B p x hp n h
  intro hF
  have h₁ := ffOrEquivOn_of_iso false i.symm hF
  exact not_bijective_map_id_biprod_shift (not_isZero_structureDerived_pullback B x) n (n + 1)
    ((Equivalence.fullyFaithfulOn_iff.1 h₁).2 _ _ hP hP)

/-- The fibre of `Φ_K` at `p_n` is not fully faithful on `D_qc`. -/
theorem not_fullyFaithfulOn_dqc_fibreTransform (hp : Function.Injective p) (n : ℕ+)
    (h : x.Represents (primeFieldPoint B (p n))) :
    ¬ FullyFaithfulOn (Dqc _) (Dqc _)
      (IntegralTransform.fibreTransform (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) x.hom
        (primeSkyscraperKernel B p)) :=
  have : (Dqc (pullback (𝟙 (BaseChange.specIntSpace B)) x.hom)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.instIsClosedUnderIsomorphismsDqc _
  not_fullyFaithfulOn_fibreTransform B p x hp n h (IntegralTransform.dqc_structureObj _)

/-- **The fibre of `Φ_K` at the points other than the `p_n` is an equivalence.** -/
theorem isEquivalenceOn_fibreTransform_of_forall_ne
    (h : ∀ n, ¬ x.Represents (primeFieldPoint B (p n))) :
    IsEquivalenceOn (Dqc _) (Dqc _)
      (IntegralTransform.fibreTransform (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) x.hom
        (primeSkyscraperKernel B p)) := by
  obtain ⟨i⟩ := nonempty_fibreTransform_iso_of_forall_ne B p x h
  have : (Dqc (pullback (𝟙 (BaseChange.specIntSpace B)) x.hom)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.instIsClosedUnderIsomorphismsDqc _
  exact ffOrEquivOn_of_iso true i (isEquivalenceOn_id _)

/-- The fibres of `Φ_K` at the points of `Spec ℤ`, for the pullback to `S ×_S S` of any complex `K`
isomorphic to `primeSkyscraperSum B p`: the identity at the points other than the `p_n`, and
`𝟭 ⊞ [n] ⊞ [n + 1]`, which is not fully faithful, at `p_n`. -/
theorem fibres_of_iso_primeSkyscraperSum (hp : Function.Injective p)
    {K : D B _ B.contains_terminal (BaseChange.specIntSpace B)} (e : K ≅ primeSkyscraperSum B p) :
    ((∀ n, ¬ x.Represents (primeFieldPoint B (p n))) →
      Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space) ∧
        Nonempty (IntegralTransform.fibreTransform (𝟙 _) (𝟙 _) x.hom
          ((pull (pullback.fst _ _)).obj K) ≅ 𝟭 _)) ∧
    (∀ n, x.Represents (primeFieldPoint B (p n)) →
      Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space ⊞
        ((IntegralTransform.structureObj x.space)⟦(n : ℤ)⟧ ⊞
          (IntegralTransform.structureObj x.space)⟦(n + 1 : ℤ)⟧)) ∧
        Nonempty (IntegralTransform.fibreTransform (𝟙 _) (𝟙 _) x.hom
          ((pull (pullback.fst _ _)).obj K) ≅
            𝟭 _ ⊞ (shiftFunctor _ (n : ℤ) ⊞ shiftFunctor _ (n + 1 : ℤ))) ∧
        ¬ FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform (𝟙 _)
          (𝟙 _) x.hom ((pull (pullback.fst _ _)).obj K)) ∧
        ¬ FullyFaithfulOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform
          (𝟙 _) (𝟙 _) x.hom ((pull (pullback.fst _ _)).obj K))) := by
  let ex := (pull x.hom).mapIso e
  let ix : IntegralTransform.fibreTransform (𝟙 (BaseChange.specIntSpace B)) (𝟙 _)
        x.hom ((pull (pullback.fst _ _)).obj K) ≅
      IntegralTransform.fibreTransform (𝟙 _) (𝟙 _) x.hom
        (primeSkyscraperKernel B p) :=
    transformOverMapIso _ _ ((pull (cubeMap (𝟙 _) (𝟙 _) x.hom)).mapIso
      ((pull (pullback.fst _ _)).mapIso e))
  refine ⟨fun h ↦
    ⟨(nonempty_pull_primeSkyscraperSum_iso_of_forall_ne B p x h).map (ex ≪≫ ·),
      (nonempty_fibreTransform_iso_of_forall_ne B p x h).map (ix ≪≫ ·)⟩, fun n h ↦
    ⟨(nonempty_pull_primeSkyscraperSum_iso B p x hp n h).map (ex ≪≫ ·),
      (nonempty_fibreTransform_iso B p x hp n h).map (ix ≪≫ ·), fun hF ↦ ?_, fun hF ↦ ?_⟩⟩
  · have :
      (Dqc (pullback (𝟙 (BaseChange.specIntSpace B)) x.hom)).IsClosedUnderIsomorphisms :=
      AlgebraicSpace.instIsClosedUnderIsomorphismsDqc _
    exact not_fullyFaithfulOn_dqc_fibreTransform B p x hp n h
      (ffOrEquivOn_of_iso false ix.symm hF)
  · exact not_fullyFaithfulOn_fibreTransform B p x hp n h
      (Elliptic.dbCoh_structureObj _) (ffOrEquivOn_of_iso false ix.symm hF)

end Fibre

/-! ### The loci -/

/-- **`FM(K) = |S| ∖ {p₁, p₂, …}`.** -/
theorem FMLocus_primeSkyscraperKernel (hp : Function.Injective p) :
    FMLocus (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p) =
      (Set.range fun n ↦ primeFieldPoint B (p n))ᶜ := by
  refine Set.Subset.antisymm ?_ fun s hs ↦ ?_
  · rintro s ⟨x, hx, h⟩ ⟨n, rfl⟩
    exact not_fullyFaithfulOn_dqc_fibreTransform B p x hp n hx h.fullyFaithfulOn
  · obtain ⟨x, hx⟩ := Representative.exists_represents s
    exact ⟨x, hx, isEquivalenceOn_fibreTransform_of_forall_ne B p x
      fun n hn ↦ hs ⟨n, hn.symm.trans hx⟩⟩

/-- **`fm(K) = |S| ∖ {p₁, p₂, …}`.** -/
theorem fmLocus_primeSkyscraperKernel (hp : Function.Injective p) :
    fmLocus (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p) =
      (Set.range fun n ↦ primeFieldPoint B (p n))ᶜ := by
  refine Set.Subset.antisymm ?_
    ((FMLocus_primeSkyscraperKernel B p hp).symm.subset.trans (FMLocus_subset_fmLocus _ _ _))
  rintro s ⟨x, hx, h⟩ ⟨n, rfl⟩
  exact not_fullyFaithfulOn_dqc_fibreTransform B p x hp n hx h

/-- The homeomorphism between `|Spec ℤ|` and the prime spectrum of `ℤ`. -/
def ptsSpecIntHomeomorph : Pts (BaseChange.specIntSpace B) ≃ₜ PrimeSpectrum (ULift.{u} ℤ) :=
  (schemePointsHomeomorph B _ B.contains_terminal (AlgebraicSpace.baseObject B _
    B.contains_terminal)).trans
    (Scheme.homeoOfIso Scheme.specULiftIntIsoTerminal.symm)

/-- The prime of `ℤ` at the point `(q) ∈ |Spec ℤ|` is the image of the point of `Spec 𝔽_q`. -/
theorem ptsSpecIntHomeomorph_primeFieldPoint (q : ℕ) [Fact q.Prime] :
    ptsSpecIntHomeomorph B (primeFieldPoint B q) =
      ((BigFppfOver.toScheme B _ B.contains_terminal).map (primeFieldObjectHom B q) ≫
        Scheme.specULiftIntIsoTerminal.inv) (IsLocalRing.closedPoint (PrimeField.{u} q)) :=
  rfl

/-- The prime ideal of the point `(q) ∈ |Spec ℤ|` contains `q`. -/
theorem natCast_mem_asIdeal_ptsSpecIntHomeomorph (q : ℕ) [Fact q.Prime] :
    (q : ULift.{u} ℤ) ∈ (ptsSpecIntHomeomorph B (primeFieldPoint B q)).asIdeal := by
  let g : Spec (.of (PrimeField.{u} q)) ⟶ Spec (.of (ULift.{u} ℤ)) :=
    (BigFppfOver.toScheme B _ B.contains_terminal).map (primeFieldObjectHom B q) ≫
      Scheme.specULiftIntIsoTerminal.inv
  let φ := Spec.preimage g
  have h₁ : ptsSpecIntHomeomorph B (primeFieldPoint B q) =
      Spec.map φ (IsLocalRing.closedPoint (PrimeField.{u} q)) := by
    rw [Spec.map_preimage, ptsSpecIntHomeomorph_primeFieldPoint]
  have h₂ : φ.hom (q : ULift.{u} ℤ) = 0 :=
    (map_natCast φ.hom q).trans (ULift.down_injective (ZMod.natCast_self q))
  rw [h₁]
  change φ.hom (q : ULift.{u} ℤ) ∈ (IsLocalRing.closedPoint (PrimeField.{u} q)).asIdeal
  rw [h₂]
  exact zero_mem _

variable {p}

/-- **The set of the points `p₁, p₂, …` of `|Spec ℤ|` is not closed**: an integer divisible by
infinitely many primes is zero, so its closure contains the generic point. -/
theorem not_isClosed_range_primeFieldPoint (hp : StrictMono p) :
    ¬ IsClosed (Set.range fun n ↦ primeFieldPoint B (p n)) := by
  let e := ptsSpecIntHomeomorph B
  rw [← e.isClosed_image, ← Set.range_comp]
  refine PrimeSpectrum.not_isClosed_of_forall_eq_zero ?_ fun a ha ↦ ?_
  · rintro ⟨n, hn⟩
    have h := natCast_mem_asIdeal_ptsSpecIntHomeomorph B (p n)
    rw [show ptsSpecIntHomeomorph B (primeFieldPoint B (p n)) = ⊥ from hn] at h
    have h₁ : ((p n : ULift.{u} ℤ)) = 0 := h
    exact (Fact.out : (p n).Prime).ne_zero
      (Nat.cast_eq_zero (R := ℤ).1 (by simpa using congrArg ULift.down h₁))
  · have hdvd (n : ℕ+) : (p n : ℤ) ∣ a.down := by
      by_contra h
      obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 h
      refine (e (primeFieldPoint B (p n))).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      have h₁ : (1 : ULift.{u} ℤ) = ⟨u⟩ * (p n : ULift.{u} ℤ) + ⟨v⟩ * a :=
        ULift.down_injective (by simpa using huv.symm)
      rw [h₁]
      exact add_mem (Ideal.mul_mem_left _ _ (natCast_mem_asIdeal_ptsSpecIntHomeomorph B (p n)))
        (Ideal.mul_mem_left _ _ (ha _ ⟨n, rfl⟩))
    have h : a.down.natAbs + 1 ≤ p (Nat.succPNat (a.down.natAbs + 1)) :=
      (hp.comp Nat.succPNat_strictMono).le_apply
    refine ULift.down_injective (Int.eq_zero_of_abs_lt_dvd
      (hdvd (Nat.succPNat (a.down.natAbs + 1))) ?_)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h

/-- **Example 12.10** (`ex:fm_locus_counterexample`).  Let `S = Y₁ = Y₂ = Spec ℤ`, with `f₁` and
`f₂` the identity, let `p₁ < p₂ < ⋯` be prime numbers and `t_n : Spec 𝔽_{p_n} ⟶ S` the closed
immersions.  Consider `K = 𝒪 ⊕ ⨁_{n ≥ 1} (t_n)_*𝒪[n]` on `S` (`BaseChange.primeSkyscraperSum`), and
`K` as a kernel on `Y₁ ×_S Y₂` (`BaseChange.primeSkyscraperKernel`).  Then:

* `K ∈ D^-_coh(S)`;
* `Φ_K(𝒪_S) ≅ K`, whose cohomology in degree `-n` is nonzero for every `n ≥ 1`, and `Φ_K` does not
  preserve `D^b_coh`;
* for a representative `t : Spec k ⟶ S` of a point of `|S|` other than the `p_n`, `Lt^*K ≅ 𝒪` and
  the fibre of `Φ_K` at `t` is the identity;
* for a representative `t : Spec k ⟶ S` of `p_n`, `Lt^*K ≅ 𝒪 ⊕ 𝒪[n] ⊕ 𝒪[n+1]`, the fibre of `Φ_K`
  at `t` is `E ↦ E ⊕ E[n] ⊕ E[n+1]`, and it is fully faithful neither on `D_qc` nor on `D^b_coh`;
* `FM(K) = fm(K) = |S| ∖ {p₁, p₂, …}`, which is not open.

`Spec ℤ` is the terminal scheme.  The fibre at `t` is an endofunctor of `D(𝒪)` of the space
`S ×_S Spec k`, which is isomorphic to `Spec k`; the isomorphisms with the two endofunctors hold on
all of it.

Source statement: "Let $S=\operatorname{Spec}(\mathbb{Z})$. Set $Y_1=Y_2=S$ with $f_1$ and $f_2$
the identity. Choose an infinite sequence of prime numbers $p_1 < p_2 < \cdots$. For each
$n\geq 1$, denote by $t_n\colon \operatorname{Spec}(\mathbb{F}_{p_n}) \to S$ the associated closed
immersion. Consider $K := \mathcal{O}_S \oplus \bigoplus_{n\geq 1} (t_n)_\ast
\mathcal{O}_{\operatorname{Spec}(\mathbb{F}_{p_n})} [n] \in D^-_{\operatorname{coh}}(S)$. Note that
$\Phi_K (\mathcal{O}_S)\cong K$ is not bounded below, and so $\Phi_K$ does not preserve
$D^b_{\operatorname{coh}}$. Let $t\colon \operatorname{Spec}(k)\to S$ be a representative of a point
$p\in |S|$. If $p\not\in \{p_1,p_2,\dots\}$, then $\mathbf{L}t^\ast K\cong
\mathcal{O}_{\operatorname{Spec}(k)}$, and so the fiber of $\Phi_K$ at $t$ is the identity. If
$p=p_n$, then $\mathbf{L}t^\ast K\cong \mathcal{O}_{\operatorname{Spec}(k)} \oplus
\mathcal{O}_{\operatorname{Spec}(k)}[n] \oplus \mathcal{O}_{\operatorname{Spec}(k)}[n+1]$, and so
the fiber of $\Phi_K$ at $t$ is the endofunctor $E\mapsto E\oplus E[n] \oplus E[n+1]$. This
endofunctor is not fully faithful (e.g.\ compare the dimensions of the endomorphism algebras of
$\mathcal{O}_{\operatorname{Spec}(k)}$ and of its image). Thus,
$\operatorname{FM}(K)=\operatorname{fm}(K)=|S|\setminus \{p_1,p_2,\dots\}$, which is not open." -/
@[paper GL26 "ex:fm_locus_counterexample"]
theorem not_isOpen_FMLocus_primeSkyscraperKernel (hp : StrictMono p) :
    DminusCoh (specIntSpace B) (primeSkyscraperSum B p) ∧
      (Nonempty ((transformOver (𝟙 (specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p)).obj
          (structureDerived (specIntSpace B)) ≅ primeSkyscraperSum B p) ∧
        (∀ n : ℕ+, ¬ IsZero ((DerivedCategory.homologyFunctor _ (-n : ℤ)).obj
          (primeSkyscraperSum B p))) ∧
        ¬ ∀ E, DbCoh (specIntSpace B) E → DbCoh (specIntSpace B)
          ((transformOver (𝟙 (specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p)).obj E)) ∧
      (∀ x : Representative (specIntSpace B),
        ((∀ n, ¬ x.Represents (primeFieldPoint B (p n))) →
          Nonempty ((pull x.hom).obj (primeSkyscraperSum B p) ≅ structureDerived x.space) ∧
          Nonempty (IntegralTransform.fibreTransform (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p)
            ≅ 𝟭 _)) ∧
        ∀ n, x.Represents (primeFieldPoint B (p n)) →
          Nonempty ((pull x.hom).obj (primeSkyscraperSum B p) ≅ structureDerived x.space ⊞
            ((structureDerived x.space)⟦(n : ℤ)⟧ ⊞ (structureDerived x.space)⟦(n + 1 : ℤ)⟧)) ∧
          Nonempty (IntegralTransform.fibreTransform (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p)
            ≅
            𝟭 _ ⊞ (shiftFunctor _ (n : ℤ) ⊞ shiftFunctor _ (n + 1 : ℤ))) ∧
          ¬ FullyFaithfulOn (Dqc _) (Dqc _)
            (IntegralTransform.fibreTransform (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p)) ∧
          ¬ FullyFaithfulOn (DbCoh _) (DbCoh _)
            (IntegralTransform.fibreTransform (𝟙 _) (𝟙 _) x.hom (primeSkyscraperKernel B p))) ∧
      FMLocus (𝟙 (specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p) =
        (Set.range fun n ↦ primeFieldPoint B (p n))ᶜ ∧
      fmLocus (𝟙 (specIntSpace B)) (𝟙 _) (primeSkyscraperKernel B p) =
        (Set.range fun n ↦ primeFieldPoint B (p n))ᶜ ∧
      ¬ IsOpen (Set.range fun n ↦ primeFieldPoint B (p n))ᶜ :=
  ⟨dminusCoh_primeSkyscraperSum B p, ⟨⟨transformPrimeSkyscraperKernelStructureIso B p⟩,
      not_isZero_homology_primeSkyscraperSum B p, not_dbCoh_transform_primeSkyscraperKernel B p⟩,
    fun x ↦ ⟨fun h ↦ ⟨nonempty_pull_primeSkyscraperSum_iso_of_forall_ne B p x h,
        nonempty_fibreTransform_iso_of_forall_ne B p x h⟩,
      fun n h ↦ ⟨nonempty_pull_primeSkyscraperSum_iso B p x hp.injective n h,
        nonempty_fibreTransform_iso B p x hp.injective n h,
        not_fullyFaithfulOn_dqc_fibreTransform B p x hp.injective n h,
        not_fullyFaithfulOn_fibreTransform B p x hp.injective n h
          (Elliptic.dbCoh_structureObj _)⟩⟩,
    FMLocus_primeSkyscraperKernel B p hp.injective,
    fmLocus_primeSkyscraperKernel B p hp.injective,
    isOpen_compl_iff.not.2 (not_isClosed_range_primeFieldPoint B hp)⟩

end DCAG.Openness
