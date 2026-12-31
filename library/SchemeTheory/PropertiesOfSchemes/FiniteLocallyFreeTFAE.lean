/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FiniteLocallyFreeTFAE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Tactic.ENatToNat
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Std.Tactic.BVDecide.Normalize.Prop
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite
public import SchemeTheory.Varieties.CurveTensorEuler.Basic

/-!
# Finite locally free modules on schemes

## Main results

* `DCAG.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae`: for a quasi-coherent module on a
  scheme, being flat and finitely presented, being finitely presented with free stalks, being finite
  locally free, and being of finite type with free stalks and locally constant fibre rank are
  equivalent ([Stacks, Tag 05P2]).

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct
open AlgebraicGeometry.Scheme.Modules (fiberRank)

attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules.presheaf
attribute [local implicit_reducible] PresheafOfModules.presheaf

universe u v w

namespace DCAG.FiniteLocallyFree.ModuleTFAE

/-- The opens of a family of local generators cover the space. -/
private theorem exists_mem_localGeneratorsData {X : Scheme.{u}} {F : X.Modules}
    (q : F.LocalGeneratorsData.{u}) (x : X) : ∃ i, x ∈ q.X i :=
  ((Opens.coversTop_iff X q.X).mp q.coversTop).exists_mem x

/-- A module that is free over the localized site `Over U` is free on the open subscheme `U`. -/
private theorem nonempty_restrict_iso_free {X : Scheme.{u}} (F : X.Modules) (U : X.Opens)
    {I : Type u} (e : F.over U ≅ SheafOfModules.free I) :
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free I) :=
  ⟨((Scheme.Modules.overFunctorEquiv U).app F).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso e ≪≫ (DCAG.Modules.freeOverEquivIso U I).symm⟩

/-- A module with local generators that are bases is locally free. -/
private theorem localGeneratorsData_to_pointwiseLocallyFree
    {X : Scheme.{u}} (F : X.Modules) (q : F.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) : F.IsLocallyFree := by
  intro x
  obtain ⟨i, hxi⟩ := exists_mem_localGeneratorsData q x
  have : IsIso (q.generators i).π := hq.isIso i
  exact ⟨q.X i, hxi, (q.generators i).I,
    nonempty_restrict_iso_free F _ (asIso (q.generators i).π).symm⟩

/-- A module with finite local generators that are bases is finitely presented. -/
private theorem finitePresentation_of_finiteLocallyFreeData
    {X : Scheme.{u}} (F : X.Modules) (q : F.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) (hfinite : q.IsFiniteType) :
    SheafOfModules.IsFinitePresentation.{u, u, u} F := by
  let : q.IsLocallyFreeData := hq
  let σ := q.quasiCoherentData
  apply SheafOfModules.IsFinitePresentation.mk
  refine ⟨σ, ?_⟩
  constructor
  intro i
  constructor
  · change (q.generators i).IsFiniteType
    exact ⟨(hfinite.isFiniteType i).finite⟩
  · change (σ.presentation i).relations.IsFiniteType
    have hrel : Finite (ULift.{u, 0} Empty) := by
      let : Finite Empty := inferInstance
      exact Finite.of_equiv Empty Equiv.ulift.symm
    exact ⟨hrel⟩

/-- Local generators that are bases give trivializations. -/
private noncomputable def localGeneratorsTrivialization
    {X : Scheme.{u}} (F : X.Modules)
    (q : F.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData) (i : q.I) :
    LocallyFreeRank.Trivialization X.toTopCat
      (LocallyFreeRank.toRingSheaf X.toTopCat X.sheaf) F (q.X i) := by
  let U := q.X i
  let R := LocallyFreeRank.toRingSheaf X.toTopCat X.sheaf
  let E := U.sheafOfModulesEquivOver R
  have hπ : IsIso (q.generators i).π := hq.isIso i
  let e : SheafOfModules.free (q.generators i).I ≅ F.over U := asIso (q.generators i).π
  let eFree : SheafOfModules.free (q.generators i).I ≅
      E.functor.obj (SheafOfModules.free (q.generators i).I) :=
    SheafOfModules.mapFreeIso E.functor (q.generators i).I
      (U.sheafOfModulesEquivOverUnit R)
  refine ⟨(q.generators i).I, ?_⟩
  exact (eFree ≪≫ E.functor.mapIso e ≪≫
    LocallyFreeRank.restrictModIsoOver X.toTopCat U R F).symm

/-- The action of the local ring at `x` on the stalk of a module. -/
private instance instModuleStalk {X : Scheme.{u}} (F : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val x

/-- Germs are compatible with the action of the sections of the structure sheaf. -/
private lemma germ_smul_section {X : Scheme.{u}} (F : X.Modules)
    (x : X) (U : X.Opens) (hx : x ∈ U) (r : X.ringCatSheaf.obj.obj (op U))
    (m : F.val.obj (op U)) :
    TopCat.Presheaf.germ F.val.presheaf U x hx (r • m) =
      X.presheaf.germ U x hx r • TopCat.Presheaf.germ F.val.presheaf U x hx m :=
  PresheafOfModules.germ_smul (R := X.presheaf) F.val x U hx r m

/-- The germ of a restriction is the germ of the section. -/
private lemma germ_map_section {X : Scheme.{u}} (F : X.Modules)
    {U V : X.Opens} (f : U ⟶ V) (x : X) (hx : x ∈ U) (s : F.val.obj (op V)) :
    TopCat.Presheaf.germ F.val.presheaf U x hx (F.val.map f.op s) =
      TopCat.Presheaf.germ F.val.presheaf V x (leOfHom f hx) s :=
  TopCat.Presheaf.germ_res_apply F.val.presheaf f x hx s

/-- The germ of a multiple of a restriction is the multiple of the germ. -/
private lemma germ_smul_map_section {X : Scheme.{u}} (F : X.Modules)
    {U V : X.Opens} (f : U ⟶ V) (x : X) (hx : x ∈ U) (r : X.ringCatSheaf.obj.obj (op U))
    (s : F.val.obj (op V)) :
    TopCat.Presheaf.germ F.val.presheaf U x hx (r • F.val.map f.op s) =
      X.presheaf.germ U x hx r •
        TopCat.Presheaf.germ F.val.presheaf V x (leOfHom f hx) s :=
  (germ_smul_section F x U hx r _).trans
    (congrArg _ (germ_map_section F f x hx s))

/-- Restricting a section twice is restricting it once. -/
private lemma val_map_comp_apply {X : Scheme.{u}} (F : X.Modules) {U V W : X.Opens}
    (f : W ⟶ V) (g : V ⟶ U) (s : F.val.obj (op U)) :
    F.val.presheaf.map f.op (F.val.presheaf.map g.op s)
      = F.val.presheaf.map (f ≫ g).op s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]

/-- Sections that generate a module locally on an open generate its stalks at the points of the
open. -/
private lemma span_germs_of_local_generators {X : Scheme.{u}} (F : X.Modules)
    {J : Type u} [Fintype J] {V : X.Opens} (t : J → F.val.obj (op V))
    (ht : DCAG.SheafOfModules.LocallySurjective.LocalLinComb (X := X.toRingedSpace) V t)
    (y : X) (hy : y ∈ V) :
    Submodule.span (X.presheaf.stalk y)
      (Set.range fun j ↦ TopCat.Presheaf.germ F.val.presheaf V y hy (t j)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun m ↦ ?_
  obtain ⟨U, hUV, hyU, s, hs⟩ := TopCat.Presheaf.exists_le_germ_eq F.val.presheaf m hy
  obtain ⟨W, hWU, hyW, c, hc⟩ := ht U hUV s y hyU
  have hm : m = ∑ j : J, X.presheaf.germ W y hyW (c j) •
      TopCat.Presheaf.germ F.val.presheaf V y hy (t j) := by
    refine hs.symm.trans ?_
    refine (TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE hWU) y hyW s).symm.trans ?_
    refine (congrArg (fun z ↦ TopCat.Presheaf.germ F.val.presheaf W y hyW z) hc).trans ?_
    refine (map_sum _ _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact germ_smul_map_section F (homOfLE (le_trans hWU hUV)) y hyW (c j) (t j)
  rw [hm]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The stalks of a module of finite type are finite. -/
private lemma finite_stalk_of_finiteType {X : Scheme.{u}} (F : X.Modules) [F.IsFiniteType]
    (x : X) :
    Module.Finite (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) := by
  obtain ⟨V, hxV, J, hJ, t, ht⟩ :=
    DCAG.SheafOfModules.LocallySurjective.exists_local_generators
      (X := X.toRingedSpace) (F := F) inferInstance x
  let := hJ
  exact ⟨span_germs_of_local_generators F t ht x hxV ▸ Submodule.fg_span (Set.finite_range _)⟩

/-- The generating sections given by an isomorphism with a free module are a basis. -/
theorem isIso_generatingSections_equivOfIso
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (I : Type u)
    {N : SheafOfModules.{u} R} (e : SheafOfModules.free I ≅ N) :
    IsIso (((SheafOfModules.free.generatingSections I).equivOfIso e).π) := by
  change IsIso (((SheafOfModules.free.generatingSections I).ofEpi e.hom).π)
  rw [SheafOfModules.GeneratingSections.ofEpi_π]
  rw [SheafOfModules.free.generatingSections_π]
  dsimp [SheafOfModules.free.generatingSections]
  change IsIso (𝟙 (SheafOfModules.free I) ≫ e.hom)
  simpa only [Category.id_comp] using e.isIso_hom

/-- The local generators given by trivializations of a module near every point. -/
noncomputable def localGeneratorsDataOfTrivializations
    {X : Scheme.{u}} (F : X.Modules) (U : X → X.Opens)
    (hU : ∀ x, x ∈ U x) (I : X → Type u)
    (e : ∀ x, Nonempty (F.restrict (U x).ι ≅ SheafOfModules.free (I x))) :
    F.LocalGeneratorsData.{u} := {
  I := X
  X := U
  coversTop := by
    rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover, eq_top_iff]
    intro x _
    simp only [TopologicalSpace.Opens.mem_iSup]
    exact ⟨x, hU x⟩
  generators := fun x ↦ by
    let G := (Scheme.Modules.overEquiv (U x)).functor
    let eFree := DCAG.Modules.freeOverEquivIso (U x) (I x)
    let eOver : SheafOfModules.free (I x) ≅ F.over (U x) :=
      G.preimageIso (eFree.symm ≪≫ (e x).some.symm ≪≫
        ((Scheme.Modules.overFunctorEquiv (U x)).app F).symm)
    exact (SheafOfModules.free.generatingSections (I x)).equivOfIso eOver }

/-- The local generators given by trivializations are local bases. -/
theorem localGeneratorsDataOfTrivializations_isLocallyFreeData
    {X : Scheme.{u}} (F : X.Modules) (U : X → X.Opens)
    (hU : ∀ x, x ∈ U x) (I : X → Type u)
    (e : ∀ x, Nonempty (F.restrict (U x).ι ≅ SheafOfModules.free (I x))) :
    (localGeneratorsDataOfTrivializations F U hU I e).IsLocallyFreeData := by
  refine { isIso := ?_ }
  intro i
  dsimp [localGeneratorsDataOfTrivializations]
  change IsIso (((SheafOfModules.free.generatingSections (I i)).equivOfIso
    (let G := (Scheme.Modules.overEquiv (U i)).functor
     let eFree := DCAG.Modules.freeOverEquivIso (U i) (I i)
     G.preimageIso (eFree.symm ≪≫ (e i).some.symm ≪≫
       ((Scheme.Modules.overFunctorEquiv (U i)).app F).symm))).π)
  exact isIso_generatingSections_equivOfIso (I i) _

private theorem isLocallyFree_iff_pointwiseLocallyFree
    {X : Scheme.{u}} (F : X.Modules) :
    SheafOfModules.IsLocallyFree F ↔ Scheme.Modules.IsLocallyFree F := by
  constructor
  · intro h
    obtain ⟨q : F.LocalGeneratorsData.{u}, hq⟩ := h.exists_isLocallyFreeData
    exact localGeneratorsData_to_pointwiseLocallyFree F q hq
  · intro h
    choose U hU I e using h
    exact SheafOfModules.IsLocallyFree.mk.{u, u, u} (M := F)
      ⟨localGeneratorsDataOfTrivializations F U hU I e,
        localGeneratorsDataOfTrivializations_isLocallyFreeData F U hU I e⟩

/-- On germs, the actions of the stalk of the presheaf of commutative rings and of the stalk of the
underlying presheaf of rings agree. -/
private theorem comm_smul_germ_at_stalk
    {V : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} V)
    (M : PresheafOfModules (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (U : Opens V) (x : V) (hx : x ∈ U)
    (r : R.obj (op U)) (m : M.obj (op U)) :
    R.germ U x hx r • TopCat.Presheaf.germ M.presheaf U x hx m =
      TopCat.Presheaf.germ (C := RingCat.{u})
        (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hx r •
        TopCat.Presheaf.germ M.presheaf U x hx m := by
  rw [← PresheafOfModules.germ_smul M x U hx r m]
  exact PresheafOfModules.germ_ringCat_smul M x U hx r m

/-- The stalk of the presheaf of rings underlying a presheaf of commutative rings is the stalk of
the latter. -/
private noncomputable def commStalkRingEquivU
    {V : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} V) (x : V) :
    TopCat.Presheaf.stalk (C := RingCat.{u})
        (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x ≃+*
      TopCat.Presheaf.stalk (C := CommRingCat.{u}) R x :=
  (preservesColimitIso (forget₂ CommRingCat.{u} RingCat.{u})
    ((OpenNhds.inclusion x).op ⋙ R)).symm.ringCatIsoToRingEquiv

/-- The isomorphism `commStalkRingEquivU` is compatible with germs. -/
private theorem commStalkRingEquivU_germ
    {V : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} V) (x : V)
    (U : Opens V) (hx : x ∈ U) (r : R.obj (op U)) :
    commStalkRingEquivU R x
      (TopCat.Presheaf.germ (C := RingCat.{u})
        (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hx r) = R.germ U x hx r := by
  have h := ι_preservesColimitIso_inv (forget₂ CommRingCat.{u} RingCat.{u})
    ((OpenNhds.inclusion x).op ⋙ R) (op ⟨U, hx⟩)
  exact congrArg (fun φ ↦ (ConcreteCategory.hom φ) r) h

/-- The actions of the two stalks on the stalk of a module agree. -/
private theorem comm_smul_eq_at_stalk
    {V : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} V) (x : V)
    (M : PresheafOfModules (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
    (s : TopCat.Presheaf.stalk (C := RingCat.{u})
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)
    (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    commStalkRingEquivU R x s • m = s • m := by
  obtain ⟨U₁, hU₁, r₀, hr⟩ := TopCat.Presheaf.exists_germ_eq
    (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) s
  obtain ⟨U₂, hU₂, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  have hmem : x ∈ U₁ ⊓ U₂ := ⟨hU₁, hU₂⟩
  have hr' : TopCat.Presheaf.germ (C := RingCat.{u})
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) (U₁ ⊓ U₂) x hmem
      ((R ⋙ forget₂ CommRingCat.{u} RingCat.{u}).map
        (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op r₀) = s := by
    rw [TopCat.Presheaf.germ_res_apply (R ⋙ forget₂ CommRingCat.{u} RingCat.{u})
      (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) x hmem r₀]
    exact hr
  have hm' : TopCat.Presheaf.germ M.presheaf (U₁ ⊓ U₂) x hmem
      (M.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op m₀) = m := by
    rw [TopCat.Presheaf.germ_res_apply M.presheaf
      (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) x hmem m₀]
    exact hm
  rw [← hr', ← hm', commStalkRingEquivU_germ]
  exact comm_smul_germ_at_stalk R M (U₁ ⊓ U₂) x hmem _ _

/-- The index type of `localGeneratorsTrivialization` is that of the local generators. -/
private lemma localGeneratorsTrivialization_ι {X : Scheme.{u}} (F : X.Modules)
    (q : F.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData) (i : q.I) :
    (localGeneratorsTrivialization F q hq i).ι = (q.generators i).I := rfl

/-- A trivialization on an open gives bases of the stalks at its points. -/
private lemma nonempty_stalk_basis_of {X : Scheme.{u}} (F : X.Modules)
    {U : X.Opens} (x : X) (hxU : x ∈ U) (ι : Type u)
    (t : LocallyFreeRank.Trivialization X.toTopCat
      (LocallyFreeRank.toRingSheaf X.toTopCat X.sheaf) F U) (hι : t.ι = ι) :
    Nonempty (Module.Basis ι (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x))) := by
  obtain ⟨a⟩ := LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp
    X.toTopCat X.sheaf F x hxU t
  subst hι
  exact ⟨Finsupp.basisSingleOne.map a.symm⟩

/-- The index type of a trivialization of a module of finite type on a nonempty open is finite. -/
private lemma finite_generators_of_trivialization {X : Scheme.{u}} (F : X.Modules)
    [F.IsFiniteType] {U : X.Opens} (x : X) (hxU : x ∈ U) (ι : Type u)
    (t : LocallyFreeRank.Trivialization X.toTopCat
      (LocallyFreeRank.toRingSheaf X.toTopCat X.sheaf) F U) (hι : t.ι = ι) :
    Finite ι := by
  let : IsLocalRing (ToType (X.presheaf.stalk x)) := X.isLocalRing x
  let : Module.Finite (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)) :=
    finite_stalk_of_finiteType F x
  obtain ⟨b⟩ := nonempty_stalk_basis_of F x hxU ι t hι
  exact Module.Finite.finite_basis b

/-- Local generators of a module of finite type that are bases on a nonempty open are finite. -/
private lemma finite_generators_of_locallyFree {X : Scheme.{u}} (F : X.Modules)
    [F.IsFiniteType] (q : F.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData)
    (i : q.I) (x : X) (hxi : x ∈ q.X i) : Finite (q.generators i).I :=
  finite_generators_of_trivialization F x hxi (q.generators i).I
    (localGeneratorsTrivialization F q hq i) (localGeneratorsTrivialization_ι F q hq i)

/-- A locally free module of finite type is finite locally free. -/
private theorem finiteLocallyFree_of_locallyFree_finiteType
    {X : Scheme.{u}} (F : X.Modules) (hfree : F.IsLocallyFree)
    [F.IsFiniteType] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (C := TopologicalSpace.Opens X) (J := Opens.grothendieckTopology X)
      (R := X.ringCatSheaf) F := by
  classical
  choose U hU I e using hfree
  let q := localGeneratorsDataOfTrivializations F U hU I e
  have hq : q.IsLocallyFreeData :=
    localGeneratorsDataOfTrivializations_isLocallyFreeData F U hU I e
  have hfinite : q.IsFiniteType :=
    { isFiniteType := fun i ↦ ⟨finite_generators_of_locallyFree F q hq i i (hU i)⟩ }
  exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.mk.{u, u, u}
    (C := TopologicalSpace.Opens X) (J := Opens.grothendieckTopology X)
    (R := X.ringCatSheaf) (M := F) ⟨q, hq, hfinite⟩

/-- The stalks of a module with local bases are free. -/
theorem finiteLocallyFreeData_stalkFree
    {X : Scheme.{u}} (F : X.Modules) (q : F.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) (x : X) :
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  obtain ⟨i, hxi⟩ := exists_mem_localGeneratorsData q x
  let t := localGeneratorsTrivialization F q hq i
  obtain ⟨e⟩ := LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp
    X.toTopCat X.sheaf F x hxi t
  let k : Type u := ToType (X.presheaf.stalk x)
  let : Module k (ToType (F.presheaf.stalk x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let b : Module.Basis t.ι k (t.ι →₀ k) := Finsupp.basisSingleOne
  exact Module.Free.of_basis (b.map e.symm)

/-- A module with local generators that are bases is flat. -/
private theorem finiteLocallyFreeData_flat
    {X : Scheme.{u}} (F : X.Modules) (q : F.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) :
    AlgebraicGeometry.SheafOfModules.IsFlat (C := TopologicalSpace.Opens X.toTopCat)
      (J := Opens.grothendieckTopology X.toTopCat) (O := X.sheaf) F := by
  apply (AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat X.sheaf F).2
  intro x
  let R := ToType (X.presheaf.stalk x)
  let M := ToType (F.presheaf.stalk x)
  let : Module R M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  have hfree : Module.Free R M :=
    finiteLocallyFreeData_stalkFree F q hq x
  let : Module.Free R M := hfree
  change Module.Flat R M
  exact Module.Flat.of_free

/-- The fibre rank at `x` is the cardinality of a basis of the stalk at `x`. -/
private theorem fiberRank_eq_card_of_basis {X : Scheme.{u}} (F : X.Modules) (x : X)
    {ι : Type u} [Finite ι]
    (b : Module.Basis ι (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x))) :
    fiberRank F x = Nat.card ι := by
  let : Fintype ι := Fintype.ofFinite _
  let : Algebra (ToType (X.presheaf.stalk x)) (X.residueField x) :=
    (X.residue x).hom.toAlgebra
  change Module.finrank (X.residueField x)
    (X.residueField x ⊗[ToType (X.presheaf.stalk x)]
      ToType (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)) = Nat.card ι
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (b.baseChange (X.residueField x))

/-- The fibre rank at a point of an open is the cardinality of the index type of a trivialization on
it. -/
private theorem fiberRank_eq_card_of_trivializationAux {X : Scheme.{u}} (F : X.Modules)
    {U : X.Opens} (x : X) (hxU : x ∈ U) (ι : Type u) [Finite ι]
    (t : LocallyFreeRank.Trivialization X.toTopCat
      (LocallyFreeRank.toRingSheaf X.toTopCat X.sheaf) F U) (hι : t.ι = ι) :
    fiberRank F x = Nat.card ι := by
  obtain ⟨bF⟩ := nonempty_stalk_basis_of F x hxU ι t hι
  exact fiberRank_eq_card_of_basis F x bF

/-- The fibre rank of a module with local bases at a point `x` is the number of elements of a finite
basis on an open that contains `x`. -/
theorem fiberRank_eq_card_of_trivialization
    {X : Scheme.{u}} (F : X.Modules) (q : F.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) (i : q.I) (x : X) (hxi : x ∈ q.X i)
    [Finite (q.generators i).I] :
    fiberRank F x = Nat.card (q.generators i).I :=
  fiberRank_eq_card_of_trivializationAux F x hxi (q.generators i).I
    (localGeneratorsTrivialization F q hq i) (localGeneratorsTrivialization_ι F q hq i)

section

/-- Finitely many germs at a point are the germs of sections over one open neighbourhood. -/
private lemma finite_germ_lifts {C : Type v} [Category.{u} C] [HasColimits C]
    {FC : C → C → Type*} {CC : C → Type u}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
    [PreservesFilteredColimits (forget C)] {Y : TopCat.{u}}
    (G : TopCat.Presheaf C Y) {I : Type*} [Finite I] (x : Y)
    (m : I → ToType (G.stalk x)) {V : Opens Y} (hxV : x ∈ V) :
    ∃ (U : Opens Y) (_hUV : U ≤ V) (hxU : x ∈ U)
      (s : I → ToType (G.obj (op U))),
      ∀ i, (ConcreteCategory.hom (G.germ U x hxU)) (s i) = m i := by
  classical
  choose U hU s hs using fun i ↦ G.exists_germ_eq (m i)
  let W := V ⊓ ⨅ i, U i
  have hxW : x ∈ W := ⟨hxV, by
    rw [Opens.coe_iInf]; exact Set.mem_iInter.mpr hU⟩
  have hWU (i : I) : W ≤ U i := inf_le_right.trans (iInf_le U i)
  refine ⟨W, inf_le_left, hxW,
    fun i ↦ (ConcreteCategory.hom (G.map (homOfLE (hWU i)).op)) (s i), ?_⟩
  intro i
  rw [TopCat.Presheaf.germ_res_apply]
  exact hs i

/-- If the germ of a section at `x` is a combination of the germs of sections `s i`, then the
section is a combination of them near `x`. -/
private lemma exists_combination_of_germ_mem_span {X : Scheme.{u}} (F : X.Modules)
    {I : Type u} [Fintype I] {V U : X.Opens} (s : I → F.val.obj (op V))
    (t : F.val.obj (op U)) (x : X) (hxV : x ∈ V) (hxU : x ∈ U)
    (h :
      TopCat.Presheaf.germ F.val.presheaf U x hxU t ∈ Submodule.span (X.presheaf.stalk x)
        (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf V x hxV (s i))) :
    ∃ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V), x ∈ W ∧
      ∃ c : I → X.ringCatSheaf.obj.obj (op W),
        F.val.map (homOfLE hWU).op t =
          ∑ i, @HSMul.hSMul ↑(X.ringCatSheaf.obj.obj (op W)) ↑(F.val.obj (op W))
            ↑(F.val.obj (op W)) _ (c i) (F.val.map (homOfLE hWV).op (s i)) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  obtain ⟨W, hW, hxW, a, ha⟩ := finite_germ_lifts X.presheaf x c
    (V := U ⊓ V) ⟨hxU, hxV⟩
  have hWU := hW.trans inf_le_left
  have hWV := hW.trans inf_le_right
  let aW (i : I) : ↑(X.ringCatSheaf.obj.obj (op W)) := a i
  let sW (i : I) : ↑(F.val.obj (op W)) := F.val.map (homOfLE hWV).op (s i)
  have ha' (i : I) : X.presheaf.germ W x hxW (aW i) = c i := ha i
  have hterm (i : I) : TopCat.Presheaf.germ F.val.presheaf W x hxW (aW i • sW i)
      = c i • TopCat.Presheaf.germ F.val.presheaf V x hxV (s i) := by
    refine (germ_smul_map_section F (homOfLE hWV) x hxW (aW i) (s i)).trans ?_
    rw [ha' i]
  have hz : TopCat.Presheaf.germ F.val.presheaf W x hxW (∑ i, aW i • sW i) =
      TopCat.Presheaf.germ F.val.presheaf U x hxU t :=
    (map_sum _ _ _).trans ((Finset.sum_congr rfl fun i _ ↦ hterm i).trans hc)
  obtain ⟨W', hxW', f, g, heq⟩ := TopCat.Presheaf.germ_eq F.val.presheaf x hxW hxU
    (∑ i, aW i • sW i) t hz
  refine ⟨W', leOfHom g, (leOfHom f).trans hWV, hxW',
    fun i ↦ X.ringCatSheaf.obj.map f.op (aW i), ?_⟩
  refine (congrArg (fun q : W' ⟶ U ↦ F.val.presheaf.map q.op t)
    (Subsingleton.elim (homOfLE (leOfHom g)) g)).trans ?_
  refine heq.symm.trans ?_
  refine (map_sum _ _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (PresheafOfModules.map_smul F.val f.op (aW i) (sW i)).trans ?_
  refine congrArg (fun w : ↑(F.val.obj (op W')) ↦
    X.ringCatSheaf.obj.map f.op (aW i) • w) ?_
  refine (val_map_comp_apply F f (homOfLE hWV) (s i)).trans ?_
  exact congrArg (fun q : W' ⟶ V ↦ F.val.presheaf.map q.op (s i))
    (Subsingleton.elim (f ≫ homOfLE hWV) (homOfLE ((leOfHom f).trans hWV)))

/-- If a section `t` is a combination of restrictions of sections `s i`, then its germs are
combinations of the germs of the `s i`. -/
private lemma germ_mem_span_of_eq_sum {X : Scheme.{u}} (F : X.Modules) {I : Type u} [Fintype I]
    {U V W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (s : I → F.val.obj (op U))
    (t : F.val.obj (op V)) (c : I → X.ringCatSheaf.obj.obj (op W))
    (hc : F.val.map (homOfLE hWV).op t = ∑ i, @HSMul.hSMul ↑(X.ringCatSheaf.obj.obj (op W))
      ↑(F.val.obj (op W)) ↑(F.val.obj (op W)) _ (c i) (F.val.map (homOfLE hWU).op (s i)))
    (y : X) (hy : y ∈ W) :
    TopCat.Presheaf.germ F.val.presheaf V y (hWV hy) t ∈ Submodule.span (X.presheaf.stalk y)
      (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U y (hWU hy) (s i)) := by
  rw [← germ_map_section F (homOfLE hWV) y hy t, hc, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h : TopCat.Presheaf.germ F.val.presheaf W y hy (@HSMul.hSMul
      ↑(X.ringCatSheaf.obj.obj (op W)) ↑(F.val.obj (op W)) ↑(F.val.obj (op W)) _ (c i)
        (F.val.map (homOfLE hWU).op (s i))) = X.presheaf.germ W y hy (c i) •
      TopCat.Presheaf.germ F.val.presheaf U y (hWU hy) (s i) :=
    germ_smul_map_section F (homOfLE hWU) y hy (c i) (s i)
  exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Sections of a module of finite type that generate the stalk at `x` generate the stalks at all
points near `x`. -/
private lemma span_germs_near {X : Scheme.{u}} (F : X.Modules) [F.IsFiniteType]
    {I : Type u} [Finite I] {U : X.Opens} (s : I → F.val.obj (op U)) (x : X) (hxU : x ∈ U)
    (hx : Submodule.span (X.presheaf.stalk x)
      (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U x hxU (s i)) = ⊤) :
    ∃ (W : X.Opens) (hWU : W ≤ U), x ∈ W ∧ ∀ y (hy : y ∈ W), Submodule.span (X.presheaf.stalk y)
      (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U y (hWU hy) (s i)) = ⊤ := by
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨V, hxV, J, hJ, t, ht⟩ :=
    DCAG.SheafOfModules.LocallySurjective.exists_local_generators
      (X := X.toRingedSpace) (F := F) inferInstance x
  let := hJ
  choose W hWV hWU hxW c hc using fun j ↦
    exists_combination_of_germ_mem_span F s (t j) x hxU hxV (hx ▸ Submodule.mem_top)
  refine ⟨(U ⊓ V) ⊓ ⨅ j, W j, inf_le_left.trans inf_le_left, ⟨⟨hxU, hxV⟩, by
    rw [Opens.coe_iInf]; exact Set.mem_iInter.mpr hxW⟩, fun y hy ↦ ?_⟩
  rw [← top_le_iff, ← span_germs_of_local_generators F t ht y hy.1.2, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact germ_mem_span_of_eq_sum F (hWU j) (hWV j) s (t j) (c j) (hc j) y
    ((inf_le_right.trans (iInf_le W j) : _ ≤ W j) hy)

/-- In a finite free module of rank `n`, a generating family of `n` elements is linearly
independent. -/
private lemma linearIndependent_of_span_of_card_eq {R : Type*} [CommRing R] [Nontrivial R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {I : Type*} [Fintype I] (s : I → M)
    (hs : Submodule.span R (Set.range s) = ⊤) (hr : Fintype.card I = Module.finrank R M) :
    LinearIndependent R s := by
  let f := Finsupp.linearCombination R s
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact hs
  let e : (I →₀ R) ≃ₗ[R] M := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_finsupp_self]; exact hr)
  have hinj := Module.End.injective_of_surjective R (I →₀ R)
    (f := e.symm.toLinearMap.comp f) (e.symm.surjective.comp hf)
  exact fun a b hab ↦ hinj (congrArg e.symm hab)

/-- A section of `F` over `U`, as a global section of `F` over the localized site `Over U`. -/
private def sectionOver {X : Scheme.{u}} (F : X.Modules) {U : X.Opens}
    (s : F.val.obj (op U)) : (F.over U).sections :=
  PresheafOfModules.sectionsMk
    (fun V ↦ F.val.map V.unop.hom.op s) (by
      intro V W f
      change F.val.presheaf.map f.unop.left.op (F.val.presheaf.map V.unop.hom.op s) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Over.w]
      rfl)

/-- The morphism from the free module given by sections `s i` maps the basis to the restrictions of
the `s i`. -/
private lemma freeHomOver_apply {X : Scheme.{u}} (F : X.Modules) {U : X.Opens}
    {I : Type u} (s : I → F.val.obj (op U)) (i : I) (V : (Over U)ᵒᵖ) :
    ((F.over U).freeHomEquiv.symm (fun i ↦ sectionOver F (s i))).val.app V
      ((SheafOfModules.freeSection i).val V) = F.val.map V.unop.hom.op (s i) := by
  have h := SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
    (fun i ↦ sectionOver F (s i)) i
  exact congrArg (fun t ↦ t.val V) h

/-- If the germs of the sections `s i` over `U` are linearly independent at every point of an open
`V` of `U`, then so are the restrictions of the `s i` to `V`. -/
private lemma eq_zero_of_sum_smul_restrict_eq_zero {X : Scheme.{u}} (F : X.Modules)
    {U V : X.Opens} (i : V ⟶ U) {I : Type u} [Fintype I] (s : I → F.val.obj (op U))
    (hli : ∀ x (hx : x ∈ U), LinearIndependent (X.presheaf.stalk x)
      (fun i ↦ TopCat.Presheaf.germ F.val.presheaf U x hx (s i)))
    (c : I → X.ringCatSheaf.obj.obj (op V))
    (hc : ∑ j, @HSMul.hSMul ↑(X.ringCatSheaf.obj.obj (op V)) ↑(F.val.obj (op V))
      ↑(F.val.obj (op V)) _ (c j) (F.val.map i.op (s j)) = 0) (j : I) : c j = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf V _ _ fun x hx ↦ ?_
  have hg := congrArg (TopCat.Presheaf.germ F.val.presheaf V x hx) hc
  have hterm (j : I) : TopCat.Presheaf.germ F.val.presheaf V x hx (@HSMul.hSMul
      ↑(X.ringCatSheaf.obj.obj (op V)) ↑(F.val.obj (op V)) ↑(F.val.obj (op V)) _ (c j)
        (F.val.map i.op (s j))) = X.presheaf.germ V x hx (c j) •
      TopCat.Presheaf.germ F.val.presheaf U x (leOfHom i hx) (s j) :=
    germ_smul_map_section F i x hx (c j) (s j)
  simp only [map_sum, map_zero, hterm] at hg
  exact (Fintype.linearIndependent_iff.mp (hli x (leOfHom i hx)) _ hg j).trans (map_zero _).symm

/-- If the germs of the sections `s i` are linearly independent at every point of `U`, then the
morphism from the free module given by the `s i` is a monomorphism. -/
private lemma mono_freeHomOver {X : Scheme.{u}} (F : X.Modules)
    {U : X.Opens} {I : Type u} [Finite I] (s : I → F.val.obj (op U))
    (hli : ∀ x (hx : x ∈ U), LinearIndependent (X.presheaf.stalk x)
      (fun i ↦ TopCat.Presheaf.germ F.val.presheaf U x hx (s i))) :
    Mono ((F.over U).freeHomEquiv.symm (fun i ↦ sectionOver F (s i))) := by
  let : Fintype I := Fintype.ofFinite _
  let P := SheafOfModules.free (R := X.ringCatSheaf.over U) I
  let f : P ⟶ F.over U := (F.over U).freeHomEquiv.symm (fun i ↦ sectionOver F (s i))
  have hinj (V : (Over U)ᵒᵖ) : Function.Injective (f.val.app V) := by
    have hf (i : I) : f.val.app V ((SheafOfModules.freeSection i).val V) =
      F.val.map V.unop.hom.op (s i) := freeHomOver_apply F s i V
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    have hspan := SheafOfModules.free_image_mem_span
      (R := X.ringCatSheaf.over U) (M := P) (fun i : I ↦ SheafOfModules.freeSection i) V a
    rw [show P.freeHomEquiv.symm (fun i : I ↦ SheafOfModules.freeSection i) = 𝟙 P from
      P.freeHomEquiv.symm_apply_apply (𝟙 P)] at hspan
    change a ∈ _ at hspan
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hspan
    have h := congrArg (f.val.app V) hc
    simp only [map_sum, map_smul, hf, ha] at h
    have hc0 (i : I) : c i = 0 := eq_zero_of_sum_smul_restrict_eq_zero F V.unop.hom s hli c h i
    rw [← hc]
    simp [hc0]
  have : Mono f.val := PresheafOfModules.mono_of_injective (fun {V} ↦ hinj V)
  exact (SheafOfModules.forget _).mono_of_mono_map (show Mono f.val from inferInstance)

/-- If the germs of the sections `s i` generate the stalks at the points of `U`, then the morphism
from the free module given by the `s i` is an epimorphism. -/
private lemma epi_freeHomOver {X : Scheme.{u}} (F : X.Modules)
    {U : X.Opens} {I : Type u} [Finite I] (s : I → F.val.obj (op U))
    (hs : ∀ x (hx : x ∈ U), Submodule.span (X.presheaf.stalk x)
      (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U x hx (s i)) = ⊤) :
    Epi ((F.over U).freeHomEquiv.symm (fun i ↦ sectionOver F (s i))) := by
  let : Fintype I := Fintype.ofFinite _
  let P := SheafOfModules.free (R := X.ringCatSheaf.over U) I
  let f : P ⟶ F.over U := (F.over U).freeHomEquiv.symm (fun i ↦ sectionOver F (s i))
  let A := SheafOfModules.toSheaf (X.ringCatSheaf.over U)
  have : Presheaf.IsLocallySurjective ((Opens.grothendieckTopology X).over U) (A.map f).hom := by
    refine ⟨fun {V} t ↦ ?_⟩
    rw [GrothendieckTopology.mem_over_iff]
    intro x hx
    obtain ⟨W, hWV, hWU, hxW, c, hc⟩ := exists_combination_of_germ_mem_span F s t x
      (leOfHom V.hom hx) hx (hs x _ ▸ Submodule.mem_top)
    let W' : Over U := Over.mk (homOfLE hWU)
    let cW (i : I) : ↑((X.ringCatSheaf.over U).obj.obj (op W')) := c i
    let a : P.val.obj (op W') := ∑ i, @SMul.smul ((X.ringCatSheaf.over U).obj.obj (op W'))
      (P.val.obj (op W')) (P.val.obj (op W')).isModule.toSMul (c i)
        ((SheafOfModules.freeSection (R := X.ringCatSheaf.over U) i).val (op W'))
    refine ⟨W, homOfLE hWV, ⟨W', Over.homMk (homOfLE hWV), 𝟙 W, ⟨a, ?_⟩, rfl⟩, hxW⟩
    refine (map_sum (f.val.app (op W')).hom _ _).trans ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hc.symm
    exact ((f.val.app (op W')).hom.map_smul (cW i) _).trans (congrArg
      (fun m : ↑((F.over U).val.obj (op W')) ↦ cW i • m) (freeHomOver_apply F s i (op W')))
  have : Epi (A.map f) :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat (A.map f)).mp inferInstance
  exact A.epi_of_epi_map inferInstance

/-- If the germs of the sections `s i` over `U` form a basis of the stalk at every point of `U`,
then the morphism from the free module given by the `s i` is an isomorphism. -/
private lemma isIso_freeHomOver_of_stalkwise_basis {X : Scheme.{u}} (F : X.Modules)
    {U : X.Opens} {I : Type u} [Finite I] (s : I → F.val.obj (op U))
    (hs : ∀ x (hx : x ∈ U), Submodule.span (X.presheaf.stalk x)
      (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U x hx (s i)) = ⊤)
    (hli : ∀ x (hx : x ∈ U), LinearIndependent (X.presheaf.stalk x)
      (fun i ↦ TopCat.Presheaf.germ F.val.presheaf U x hx (s i))) :
    IsIso ((F.over U).freeHomEquiv.symm (fun i ↦ sectionOver F (s i))) :=
  have := mono_freeHomOver F s hli
  have := epi_freeHomOver F s hs
  isIso_of_mono_of_epi _

/-- For a module of finite type whose stalk at `x` is free, the fibre rank at `x` is the rank of the
stalk. -/
lemma fiberRank_eq_finrank {X : Scheme.{u}} (F : X.Modules) (x : X)
    [F.IsFiniteType]
    (hfree :
      letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) :
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    fiberRank F x = Module.finrank (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  let A := ToType (X.presheaf.stalk x)
  let M := ToType (F.presheaf.stalk x)
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Module.Free A M := hfree
  let : Module.Finite A M := finite_stalk_of_finiteType F x
  let : IsLocalRing A := X.isLocalRing x
  let b := Module.Free.chooseBasis A M
  exact (fiberRank_eq_card_of_basis F x b).trans (Module.finrank_eq_nat_card_basis b).symm

/-- A module of finite type with free stalks and locally constant fibre rank is locally free. -/
private lemma locallyFree_of_free_stalks_of_locallyConstant_fiberRank
    {X : Scheme.{u}} (F : X.Modules) [F.IsFiniteType]
    (hfree : ∀ x : X, Module.Free (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x))
    (hrank : IsLocallyConstant (fiberRank F)) : F.IsLocallyFree := by
  intro x
  have := hfree x
  have := finite_stalk_of_finiteType F x
  let b := Module.Free.chooseBasis (X.presheaf.stalk x)
    (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
  let I := Module.Free.ChooseBasisIndex (X.presheaf.stalk x)
    (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨V, hVo, hxV, hV⟩ := (IsLocallyConstant.iff_exists_open _).mp hrank x
  obtain ⟨U, hUV, hxU, s, hs⟩ :=
    finite_germ_lifts F.val.presheaf x (fun i : I ↦ b i) (V := ⟨V, hVo⟩) hxV
  obtain ⟨W, hWU, hxW, hW⟩ := span_germs_near F s x hxU (by simpa only [hs] using b.span_eq)
  let t : I → F.val.obj (op W) := fun i ↦ F.val.map (homOfLE hWU).op (s i)
  have htspan (y : X) (hy : y ∈ W) : Submodule.span (X.presheaf.stalk y)
      (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf W y hy (t i)) = ⊤ := by
    simpa only [t, germ_map_section] using hW y hy
  have htli (y : X) (hy : y ∈ W) : LinearIndependent (X.presheaf.stalk y)
      (fun i ↦ TopCat.Presheaf.germ F.val.presheaf W y hy (t i)) := by
    have := hfree y
    have := finite_stalk_of_finiteType F y
    refine linearIndependent_of_span_of_card_eq _ (htspan y hy) ?_
    exact (Module.finrank_eq_card_basis b).symm.trans
      ((fiberRank_eq_finrank F x (hfree x)).symm.trans
        ((hV y (hUV (hWU hy))).symm.trans (fiberRank_eq_finrank F y (hfree y))))
  have := isIso_freeHomOver_of_stalkwise_basis F t htspan htli
  exact ⟨W, hxW, I, nonempty_restrict_iso_free F W (asIso
    ((F.over W).freeHomEquiv.symm fun i ↦ sectionOver F (t i))).symm⟩

/-- A finitely presented module with free stalks is locally free. -/
private lemma locallyFree_of_free_stalks {X : Scheme.{u}} (F : X.Modules)
    [hfp : F.IsFinitePresentation]
    (hfree : ∀ x : X, Module.Free (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)) :
    F.IsLocallyFree := by
  have : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation.{u, u, u} F
  intro x
  have := hfree x
  have := finite_stalk_of_finiteType F x
  let B := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
    (X.sheaf.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)
  let : Module B (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
    PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier F.val x
  let e := commStalkRingEquivU X.sheaf.obj x
  let b := (Module.Free.chooseBasis (X.presheaf.stalk x)
    (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)).mapCoeffs e.symm fun a m ↦
      (comm_smul_eq_at_stalk X.sheaf.obj x F.val (e.symm a) m).symm.trans
        (congrArg (fun r : X.presheaf.stalk x ↦ r • m) (e.apply_symm_apply a))
  obtain ⟨U, hxU, ⟨e⟩⟩ := DCAG.SheafOfModules.exists_iso_free_over_of_stalk_iso_free F hfp x _
    ⟨(b.reindex ((Finite.equivFin _).trans Equiv.ulift.symm)).repr⟩
  exact ⟨U, hxU, _, nonempty_restrict_iso_free F U e⟩

/-- A flat module of finite type has free stalks. -/
private lemma free_stalk_of_flat {X : Scheme.{u}} (F : X.Modules) [F.IsFiniteType]
    (hflat : AlgebraicGeometry.SheafOfModules.IsFlat F) (x : X) :
    Module.Free (X.presheaf.stalk x) (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
  have := finite_stalk_of_finiteType F x
  have : Module.Flat (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
    (AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat X.sheaf F).mp hflat x
  Module.free_of_flat_of_isLocalRing

/-- The fibre rank of a module with finite local generators that are bases is locally constant. -/
private lemma isLocallyConstant_fiberRank {X : Scheme.{u}} (F : X.Modules)
    (q : F.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData) (hfinite : q.IsFiniteType) :
    IsLocallyConstant (fiberRank F) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x ↦ ?_
  obtain ⟨i, hxi⟩ := exists_mem_localGeneratorsData q x
  have := (hfinite.isFiniteType i).finite
  exact ⟨q.X i, (q.X i).isOpen, hxi, fun y hy ↦
    (fiberRank_eq_card_of_trivialization F q hq i y hy).trans
      (fiberRank_eq_card_of_trivialization F q hq i x hxi).symm⟩

end

/-- For a module on a scheme the following are equivalent: it is flat and finitely presented; it is
finitely presented with free stalks; it is locally free of finite type; it is finite locally free;
it is of finite type with free stalks and locally constant fibre rank ([Stacks, Tag 05P2]). -/
@[stacks 05P2, ega "III 7.3.4"]
theorem finiteLocallyFree_tfae {X : Scheme.{u}} (F : X.Modules) :
    List.TFAE [
      AlgebraicGeometry.SheafOfModules.IsFlat F ∧ F.IsFinitePresentation,
      F.IsFinitePresentation ∧
        (∀ x : X,
          letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
            PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
              (R := X.presheaf) F.val x
          Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)),
      SheafOfModules.IsLocallyFree F ∧ F.IsFiniteType,
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree F,
      F.IsFiniteType ∧
        (∀ x : X,
          letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
            PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
              (R := X.presheaf) F.val x
          Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) ∧
        IsLocallyConstant (fiberRank F)] := by
  tfae_have 1 → 2 := fun ⟨hflat, hfp⟩ ↦
    have : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation.{u, u, u} F
    ⟨hfp, free_stalk_of_flat F hflat⟩
  tfae_have 2 → 3 := fun ⟨hfp, hstalk⟩ ↦
    ⟨(isLocallyFree_iff_pointwiseLocallyFree F).mpr (locallyFree_of_free_stalks F hstalk),
      SheafOfModules.instIsFiniteTypeOfIsFinitePresentation.{u, u, u} F⟩
  tfae_have 3 → 4 := fun ⟨hfree, htype⟩ ↦
    finiteLocallyFree_of_locallyFree_finiteType F
      ((isLocallyFree_iff_pointwiseLocallyFree F).mp hfree)
  tfae_have 4 → 1 := fun h ↦
    let ⟨q, hfree, hfinite⟩ := h.exists_isFiniteLocallyFreeData
    ⟨finiteLocallyFreeData_flat F q hfree,
      finitePresentation_of_finiteLocallyFreeData F q hfree hfinite⟩
  tfae_have 4 → 5 := fun h ↦
    let ⟨q, hfree, hfinite⟩ := h.exists_isFiniteLocallyFreeData
    ⟨SheafOfModules.IsFiniteType.mk.{u, u, u} ⟨q, hfinite⟩,
      finiteLocallyFreeData_stalkFree F q hfree, isLocallyConstant_fiberRank F q hfree hfinite⟩
  tfae_have 5 → 3 := fun ⟨htype, hfree, hrank⟩ ↦
    ⟨(isLocallyFree_iff_pointwiseLocallyFree F).mpr
      (locallyFree_of_free_stalks_of_locallyConstant_fiberRank F hfree hrank), htype⟩
  tfae_finish

end DCAG.FiniteLocallyFree.ModuleTFAE
