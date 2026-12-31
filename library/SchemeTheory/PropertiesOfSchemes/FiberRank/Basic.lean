/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiberRank/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE

/-!
# The fibre rank of a module and finite local freeness

The implications between the conditions of [Stacks, Tag 05P2] on a module on a scheme that concern
its stalks. `FiberRank.LocallyFree` has the equivalence.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isLocallyFree_iff_pointwise`: Mathlib's definition of a locally
  free module agrees with trivializations near every point.
* `AlgebraicGeometry.Scheme.Modules.pointwise_isLocallyFree_of_free_stalks`: (2) ⇒ (3)
* `AlgebraicGeometry.Scheme.Modules.isFlat_of_isLocallyFree`: (4) ⇒ (1), without finite presentation
* `AlgebraicGeometry.Scheme.Modules.isFiniteType_and_free_stalks_and_isLocallyConstant_fiberRank`:
  (4) ⇒ (5)
* `AlgebraicGeometry.Scheme.Modules.fiberRank_eq_card_of_trivialization`: the fibre rank in a
  trivialization
* `AlgebraicGeometry.Scheme.Modules.span_germs_near`: sections of a module of finite type whose
  germs span the stalk at a point span the stalks near it.

## Implementation notes

The scalar action on sections is found for the ring `X.ringCatSheaf.obj.obj (op U)`, not for
`X.presheaf.obj (op U)`.

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped TensorProduct

universe u v

namespace AlgebraicGeometry.Scheme.Modules

open DCAG.FiniteLocallyFree.ModuleTFAE
  (localGeneratorsDataOfTrivializations localGeneratorsDataOfTrivializations_isLocallyFreeData)

/-- The free module on an open `U` corresponds to the free module on the slice site over `U`. -/
private def freeOverEquivIso {X : Scheme.{u}} (U : X.Opens) (I : Type u) :
    _root_.SheafOfModules.free (R := U.toScheme.ringCatSheaf) I ≅
      (Scheme.Modules.overEquiv U).functor.obj
        (_root_.SheafOfModules.free (R := X.ringCatSheaf.over U) I) := by
  let F := (Scheme.Modules.overEquiv U).functor
  haveI : PreservesColimitsOfShape.{u, u} (Discrete I) F :=
    Functor.instPreservesColimitsOfShapeOfIsLeftAdjoint.{u, u, u, u + 1, u, u + 1} F
  exact @_root_.SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ F I this (Iso.refl _)

/-- Over a member of a cover with free generators, the module is free on these generators. -/
theorem nonempty_restrict_iso_free_of_isLocallyFreeData
    {X : Scheme.{u}} (F : X.Modules) (q : F.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) (i : q.I) :
    Nonempty (F.restrict (Scheme.Opens.ι (q.X i)) ≅
      _root_.SheafOfModules.free.{u} (q.generators i).I) := by
  let G := (Scheme.Modules.overEquiv (q.X i)).functor
  have : IsIso (q.generators i).π := hq.isIso i
  exact ⟨(freeOverEquivIso (q.X i) (q.generators i).I ≪≫
    G.mapIso (asIso (q.generators i).π) ≪≫
    (Scheme.Modules.overFunctorEquiv (q.X i)).app F).symm⟩

/-- A module with a cover with free generators is free near every point. -/
private theorem pointwise_of_isLocallyFreeData
    {X : Scheme.{u}} (F : X.Modules) (q : F.LocalGeneratorsData.{u})
    (hq : q.IsLocallyFreeData) : Scheme.Modules.IsLocallyFree F := by
  intro x
  have hcov : TopologicalSpace.IsOpenCover q.X :=
    (Opens.coversTop_iff X q.X).mp q.coversTop
  obtain ⟨i, hxi⟩ := hcov.exists_mem x
  exact ⟨q.X i, hxi, (q.generators i).I,
    nonempty_restrict_iso_free_of_isLocallyFreeData F q hq i⟩

/-- A module on a scheme is locally free in Mathlib's sense if and only if it is free near every
point. -/
theorem isLocallyFree_iff_pointwise {X : Scheme.{u}} (F : X.Modules) :
    _root_.SheafOfModules.IsLocallyFree F ↔ Scheme.Modules.IsLocallyFree F := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨q : F.LocalGeneratorsData.{u}, hq⟩ := h.exists_isLocallyFreeData
    exact pointwise_of_isLocallyFreeData F q hq
  · choose U hU I e using h
    exact _root_.SheafOfModules.IsLocallyFree.mk.{u, u, u} (M := F)
      ⟨localGeneratorsDataOfTrivializations F U hU I e,
        localGeneratorsDataOfTrivializations_isLocallyFreeData F U hU I e⟩

/-- A module that is free of rank `r` near every point has a cover with `r` free generators over
each member. -/
theorem exists_isFiniteLocallyFreeOfRankData_of_pointwise
    {X : Scheme.{u}} (F : X.Modules) (r : ℕ)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (I : Type u), Nonempty (I ≃ Fin r) ∧
      Nonempty (F.restrict U.ι ≅ _root_.SheafOfModules.free.{u} I)) :
    ∃ q : F.LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ i, Nonempty ((q.generators i).I ≃ Fin r) := by
  classical
  choose U hU I hrank e using h
  exact ⟨localGeneratorsDataOfTrivializations F U hU I e,
    localGeneratorsDataOfTrivializations_isLocallyFreeData F U hU I e, hrank⟩

/-- The base change to a field of a module with a finite basis has dimension the number of elements
of the basis. -/
@[ega "I 6.4.6" "special case"]
private theorem finrank_baseChange_eq_card
    {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]
    {K : Type u} [Field K] [Algebra k K] {I : Type u} [Finite I]
    (b : Module.Basis I k V) :
    Module.finrank K (K ⊗[k] V) = Nat.card I := by
  classical
  let : Fintype I := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Module.finrank_eq_card_basis (b.baseChange K)

/-- The fibre rank at a point of an open over which the module is free is the number of
generators. -/
theorem fiberRank_eq_card_of_trivialization
    {X : Scheme.{u}} (F : X.Modules) (x : X) {U : X.Opens} (hxU : x ∈ U)
    (t : LocallyFreeRank.Trivialization X.toTopCat X.ringCatSheaf F U) [Finite t.ι] :
    fiberRank F x = Nat.card t.ι := by
  obtain ⟨e⟩ := LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp
    X.toTopCat X.sheaf F x hxU t
  let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
  exact finrank_baseChange_eq_card ((Finsupp.basisSingleOne (ι := t.ι)).map e.symm)

/-- For a module of finite type with free stalk at `x`, the fibre rank at `x` is the rank of the
stalk. -/
public alias fiberRank_eq_finrank_stalk :=
  DCAG.FiniteLocallyFree.ModuleTFAE.fiberRank_eq_finrank

/-- The fibre rank of a finite locally free module of rank `r` is `r` at every point. -/
theorem fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank {X : Scheme.{u}} (F : X.Modules)
    (r : ℕ) [hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r]
    (x : X) : fiberRank F x = r := by
  obtain ⟨q, hq, hr⟩ := hF.exists_isFiniteLocallyFreeOfRankData
  have hcov : TopologicalSpace.IsOpenCover q.X := (Opens.coversTop_iff X q.X).mp q.coversTop
  obtain ⟨i, hxi⟩ := hcov.exists_mem x
  obtain ⟨e⟩ := hr i
  have : Finite (q.generators i).I := Finite.of_equiv (Fin r) e.symm
  rw [DCAG.FiniteLocallyFree.ModuleTFAE.fiberRank_eq_card_of_trivialization F q hq i x hxi,
    Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The fibre rank is zero at a point where the stalk is zero. -/
theorem fiberRank_eq_zero_of_subsingleton_stalk {X : Scheme.{u}} (F : X.Modules) (x : X)
    (h : Subsingleton (ToType (F.presheaf.stalk x))) : fiberRank F x = 0 := by
  let A := ToType (X.presheaf.stalk x)
  let M := ToType (F.presheaf.stalk x)
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Algebra A (X.residueField x) := (X.residue x).hom.toAlgebra
  let : Subsingleton M := h
  change Module.finrank (X.residueField x) (X.residueField x ⊗[A] M) = 0
  exact Module.finrank_zero_of_subsingleton

/-- A locally free module on a scheme is flat. -/
@[ega "0 5.4.1" "special case", ega "IV 2.1.12" "(b) ⇒ (a) with U = X"]
theorem isFlat_of_isLocallyFree {X : Scheme.{u}} (F : X.Modules)
    [h : _root_.SheafOfModules.IsLocallyFree.{u, u, u} F] :
    AlgebraicGeometry.SheafOfModules.IsFlat
      (C := TopologicalSpace.Opens X.toTopCat)
      (J := Opens.grothendieckTopology X.toTopCat) (O := X.sheaf) F := by
  obtain ⟨q : F.LocalGeneratorsData.{u}, hq⟩ := h.exists_isLocallyFreeData
  apply (AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat X.sheaf F).2
  intro x
  let A := ToType (X.presheaf.stalk x)
  let M := ToType (F.presheaf.stalk x)
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Module.Free A M :=
    DCAG.FiniteLocallyFree.ModuleTFAE.finiteLocallyFreeData_stalkFree F q hq x
  change Module.Flat A M
  exact Module.Flat.of_free

/-- A finite locally free module on a scheme is flat. -/
theorem isFlat_of_isFiniteLocallyFree {X : Scheme.{u}} (F : X.Modules)
    [DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F] :
    AlgebraicGeometry.SheafOfModules.IsFlat
      (C := TopologicalSpace.Opens X.toTopCat)
      (J := Opens.grothendieckTopology X.toTopCat) (O := X.sheaf) F :=
  have : _root_.SheafOfModules.IsLocallyFree.{u, u, u} F :=
    DCAG.FiniteLocallyFree.instIsLocallyFree.{u, u, u} F
  isFlat_of_isLocallyFree F

/-- A trivialization of a module of finite type over a nonempty open has finitely many
generators. -/
private theorem finite_trivialization_index {X : Scheme.{u}} (F : X.Modules) [F.IsFiniteType]
    (x : X) {U : X.Opens} (hxU : x ∈ U)
    (t : LocallyFreeRank.Trivialization X.toTopCat X.ringCatSheaf F U) :
    Finite t.ι := by
  obtain ⟨a⟩ := LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp
    X.toTopCat X.sheaf F x hxU t
  let A := ToType (X.presheaf.stalk x)
  let M := ToType (F.presheaf.stalk x)
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Module.Finite A M := _root_.SheafOfModules.finite_stalk X.sheaf F x
  let : IsLocalRing A := X.isLocalRing x
  exact Module.Finite.finite_basis
    (((Finsupp.basisSingleOne (ι := t.ι) (R := A)).map a.symm : Module.Basis t.ι A M))

/-- A locally free module of finite type is finite locally free. -/
theorem isFiniteLocallyFree_of_isLocallyFree_of_isFiniteType
    {X : Scheme.{u}} (F : X.Modules) (hfree : Scheme.Modules.IsLocallyFree F)
    [F.IsFiniteType] :
    DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F := by
  classical
  choose U hU I e using hfree
  let q := localGeneratorsDataOfTrivializations F U hU I e
  have hq : q.IsLocallyFreeData :=
    localGeneratorsDataOfTrivializations_isLocallyFreeData F U hU I e
  have hfinite : q.IsFiniteType := ⟨fun i ↦ ⟨finite_trivialization_index F i (hU i)
    (LocallyFreeRank.trivializationOfLocalGenerators F q hq i)⟩⟩
  exact ⟨q, hq, hfinite⟩

/-- Finitely many elements of a stalk are the germs of sections over a common neighbourhood in a
given open. -/
theorem finite_germ_lifts {C : Type v} [Category.{u} C] [HasColimits C]
    {FC : C → C → Type*} {CC : C → Type u}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
    [PreservesFilteredColimits (CategoryTheory.forget C)] {Y : TopCat.{u}}
    (G : TopCat.Presheaf C Y) {I : Type*} [Finite I] (x : Y)
    (m : I → ToType (G.stalk x)) {V : TopologicalSpace.Opens Y} (hxV : x ∈ V) :
    ∃ (U : TopologicalSpace.Opens Y) (_ : U ≤ V) (hxU : x ∈ U)
      (s : I → ToType (G.obj (op U))),
      ∀ i, (ConcreteCategory.hom (G.germ U x hxU)) (s i) = m i := by
  classical
  choose U hU s hs using fun i ↦ G.exists_germ_eq (m i)
  let W := V ⊓ ⨅ i, U i
  have hxW : x ∈ W := ⟨hxV, by
    rw [TopologicalSpace.Opens.coe_iInf]; exact Set.mem_iInter.mpr hU⟩
  have hWU (i : I) : W ≤ U i := inf_le_right.trans (iInf_le U i)
  refine ⟨W, inf_le_left, hxW,
    fun i ↦ (ConcreteCategory.hom (G.map (homOfLE (hWU i)).op)) (s i), ?_⟩
  intro i
  rw [TopCat.Presheaf.germ_res_apply]
  exact hs i

/-- The germ of a restriction of a section is the germ of the section. -/
theorem germ_map_section {X : Scheme.{u}} (F : X.Modules)
    {U V : X.Opens} (f : U ⟶ V) (x : X) (hx : x ∈ U) (s : F.val.presheaf.obj (op V)) :
    TopCat.Presheaf.germ F.val.presheaf U x hx (F.val.presheaf.map f.op s) =
      TopCat.Presheaf.germ F.val.presheaf V x (leOfHom f hx) s :=
  TopCat.Presheaf.germ_res_apply F.val.presheaf f x hx s

/-- The germ of a multiple of a restricted section is the multiple of the germs. -/
private theorem germ_smul_map_section {X : Scheme.{u}} (F : X.Modules) {V W : X.Opens}
    (hWV : W ≤ V) (y : X) (hyW : y ∈ W) (c : X.ringCatSheaf.obj.obj (op W))
    (s : F.val.presheaf.obj (op V)) :
    letI : Module (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val y
    TopCat.Presheaf.germ F.val.presheaf W y hyW
        (c • (F.val.presheaf.map (homOfLE hWV).op s : F.val.obj (op W))) =
      X.presheaf.germ W y hyW c • TopCat.Presheaf.germ F.val.presheaf V y (hWV hyW) s :=
  (PresheafOfModules.germ_smul (R := X.presheaf) F.val y W hyW c
    (F.val.presheaf.map (homOfLE hWV).op s : F.val.obj (op W))).trans
    (congrArg (fun w : ToType (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) ↦
        X.presheaf.germ W y hyW c • w)
      (germ_map_section F (homOfLE hWV) y hyW s))

/-- The germ of a linear combination of restricted sections is the combination of the germs. -/
theorem germ_sum_smul_map_section {X : Scheme.{u}} (F : X.Modules) {I : Type u} [Fintype I]
    {V W : X.Opens} (hWV : W ≤ V) (y : X) (hyW : y ∈ W) (c : I → X.ringCatSheaf.obj.obj (op W))
    (s : I → F.val.presheaf.obj (op V)) :
    letI : Module (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val y
    TopCat.Presheaf.germ F.val.presheaf W y hyW
        (∑ i, c i • (F.val.presheaf.map (homOfLE hWV).op (s i) : F.val.obj (op W)) :
          F.val.obj (op W)) =
      ∑ i, X.presheaf.germ W y hyW (c i) •
        TopCat.Presheaf.germ F.val.presheaf V y (hWV hyW) (s i) :=
  (map_sum (ConcreteCategory.hom (TopCat.Presheaf.germ F.val.presheaf W y hyW)) _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ germ_smul_map_section F hWV y hyW (c i) (s i))

/-- If `t` is a combination of the sections `s` on an open `W`, then at the points of `W` the germ
of `t` lies in the span of the germs of `s`. -/
private theorem germ_mem_span_of_map_eq_sum {X : Scheme.{u}} (F : X.Modules) {I : Type u}
    [Fintype I] {U V W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (s : I → F.val.presheaf.obj (op U))
    (t : F.val.presheaf.obj (op V)) (c : I → X.ringCatSheaf.obj.obj (op W))
    (h : (F.val.presheaf.map (homOfLE hWV).op t : F.val.obj (op W)) =
      ∑ i, c i • (F.val.presheaf.map (homOfLE hWU).op (s i) : F.val.obj (op W)))
    (y : X) (hy : y ∈ W) :
    letI : Module (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val y
    TopCat.Presheaf.germ F.val.presheaf V y (hWV hy) t ∈ Submodule.span (X.presheaf.stalk y)
      (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U y (hWU hy) (s i)) := by
  let : Module (X.presheaf.stalk y)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val y
  have hsum := map_sum (ConcreteCategory.hom (TopCat.Presheaf.germ F.val.presheaf W y hy))
    (fun i ↦ c i • (F.val.presheaf.map (homOfLE hWU).op (s i) : F.val.obj (op W))) Finset.univ
  change TopCat.Presheaf.germ F.val.presheaf V y (hWV hy) t ∈ _
  rw [← germ_map_section F (homOfLE hWV) y hy t, h, hsum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact Eq.mpr (congrArg (· ∈ _) (germ_smul_map_section F hWU y hy (c i) (s i)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- If the germ of `t` lies in the span of the germs of finitely many sections, then near the point
`t` is a linear combination of these sections. -/
theorem exists_combination_of_germ_mem_span {X : Scheme.{u}} (F : X.Modules)
    {I : Type u} [Fintype I] {V U : X.Opens} (s : I → F.val.presheaf.obj (op V))
    (t : F.val.presheaf.obj (op U)) (x : X) (hxV : x ∈ V) (hxU : x ∈ U)
    (h :
      letI : Module (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      TopCat.Presheaf.germ F.val.presheaf U x hxU t ∈ Submodule.span (X.presheaf.stalk x)
        (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf V x hxV (s i))) :
    ∃ (W : X.Opens) (hWU : W ≤ U) (hWV : W ≤ V), x ∈ W ∧
      ∃ c : I → X.ringCatSheaf.obj.obj (op W),
        (F.val.presheaf.map (homOfLE hWU).op t : F.val.obj (op W)) =
          ∑ i, c i • (F.val.presheaf.map (homOfLE hWV).op (s i) : F.val.obj (op W)) := by
  let : Module (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  obtain ⟨W, hW, hxW, a, ha⟩ := finite_germ_lifts X.presheaf x c
    (V := U ⊓ V) ⟨hxU, hxV⟩
  have hWV := hW.trans inf_le_right
  -- instance search finds the action on sections for the values of `X.ringCatSheaf`
  let a' : I → X.ringCatSheaf.obj.obj (op W) := a
  have hz : TopCat.Presheaf.germ F.val.presheaf W x hxW
        (∑ i, a' i • (F.val.presheaf.map (homOfLE hWV).op (s i) : F.val.obj (op W)) :
          F.val.obj (op W)) = TopCat.Presheaf.germ F.val.presheaf U x hxU t :=
    (germ_sum_smul_map_section F hWV x hxW a' s).trans
      ((Finset.sum_congr rfl fun i _ ↦ by rw [ha i]).trans hc)
  obtain ⟨W', hxW', f, g, heq⟩ := TopCat.Presheaf.germ_eq F.val.presheaf x hxW hxU _ t hz
  refine ⟨W', leOfHom g, (leOfHom f).trans hWV, hxW',
    fun i ↦ (X.presheaf.map f.op (a i) : X.ringCatSheaf.obj.obj (op W')), ?_⟩
  refine (heq.symm : (F.val.presheaf.map g.op t : F.val.obj (op W')) = _).trans
    ((map_sum (ConcreteCategory.hom (F.val.presheaf.map f.op)) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_))
  refine (PresheafOfModules.map_smul F.val f.op (a' i)
    (F.val.presheaf.map (homOfLE hWV).op (s i) : F.val.obj (op W))).trans ?_
  congr 1
  exact ((F.val.presheaf.map_comp (homOfLE hWV).op f.op).symm.trans
    (congrArg F.val.presheaf.map (Subsingleton.elim _ _))).symm ▸ rfl

/-- The germs of local generators span the stalk at every point. -/
theorem span_germs_of_local_generators {X : Scheme.{u}} (F : X.Modules)
    {J : Type u} [Fintype J] {V : X.Opens} (t : J → F.val.presheaf.obj (op V))
    (ht : DCAG.SheafOfModules.LocallySurjective.LocalLinComb (X := X.toRingedSpace) V t)
    (y : X) (hy : y ∈ V) :
    letI : Module (X.presheaf.stalk y)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val y
    ⊤ ≤ Submodule.span (X.presheaf.stalk y)
      (Set.range fun j ↦ TopCat.Presheaf.germ F.val.presheaf V y hy (t j)) := by
  let : Module (X.presheaf.stalk y)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val y
  -- the statement's `letI` must be zeta-reduced away before `intro` can reach the `≤`
  change ⊤ ≤ Submodule.span (X.presheaf.stalk y)
    (Set.range fun j ↦ TopCat.Presheaf.germ F.val.presheaf V y hy (t j))
  intro m _
  obtain ⟨U, hUV, hyU, s, hs⟩ := TopCat.Presheaf.exists_le_germ_eq F.val.presheaf m hy
  obtain ⟨W, hWU, hyW, c, hc⟩ := ht U hUV s y hyU
  have hm : TopCat.Presheaf.germ F.val.presheaf W y hyW
      (F.val.presheaf.map (homOfLE hWU).op s) = m := by
    rwa [TopCat.Presheaf.germ_res_apply]
  have hsum := map_sum (ConcreteCategory.hom (TopCat.Presheaf.germ F.val.presheaf W y hyW))
    (fun j ↦ c j • (F.val.presheaf.map (homOfLE (le_trans hWU hUV)).op (t j) :
      F.val.obj (op W))) Finset.univ
  rw [← hm, hc, hsum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact Eq.mpr (congrArg (· ∈ _) (germ_smul_map_section F (le_trans hWU hUV) y hyW (c j) (t j)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

/-- If the germs of finitely many sections of a module of finite type span the stalk at a point,
then they span the stalks at all points near it. -/
theorem span_germs_near {X : Scheme.{u}} (F : X.Modules) [F.IsFiniteType]
    {I : Type u} [Finite I] {U : X.Opens} (s : I → F.val.presheaf.obj (op U))
    (x : X) (hxU : x ∈ U)
    (hx :
      letI : Module (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      ⊤ ≤ Submodule.span (X.presheaf.stalk x)
        (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U x hxU (s i))) :
    ∃ (W : X.Opens) (hWU : W ≤ U), x ∈ W ∧ ∀ y (hy : y ∈ W),
      letI : Module (X.presheaf.stalk y)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val y
      ⊤ ≤ Submodule.span (X.presheaf.stalk y)
        (Set.range fun i ↦ TopCat.Presheaf.germ F.val.presheaf U y (hWU hy) (s i)) := by
  classical
  let : Fintype I := Fintype.ofFinite _
  obtain ⟨V, hxV, J, hJ, t, ht⟩ :=
    DCAG.SheafOfModules.LocallySurjective.exists_local_generators (X := X.toRingedSpace) (F := F)
      (inferInstanceAs (_root_.SheafOfModules.IsFiniteType.{u, u, u} F)) x
  let := hJ
  choose W hWV hWU hxW c hc using fun j ↦
    exists_combination_of_germ_mem_span F s (t j) x hxU hxV (hx Submodule.mem_top)
  let Z := (U ⊓ V) ⊓ ⨅ j, W j
  have hZW (j : J) : Z ≤ W j := inf_le_right.trans (iInf_le W j)
  refine ⟨Z, inf_le_left.trans inf_le_left, ⟨⟨hxU, hxV⟩, by
    rw [TopologicalSpace.Opens.coe_iInf]; exact Set.mem_iInter.mpr hxW⟩, fun y hy ↦ ?_⟩
  let : Module (X.presheaf.stalk y)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf y) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val y
  refine (span_germs_of_local_generators F t ht y hy.1.2).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact germ_mem_span_of_map_eq_sum F (hWU j) (hWV j) s (t j) (c j) (hc j) y (hZW j hy)

/-- A module of finite presentation on a scheme is of finite type. Mathlib's instance is not found,
since a universe is left open. -/
theorem isFiniteType_of_isFinitePresentation {X : Scheme.{u}} (F : X.Modules)
    (hfp : F.IsFinitePresentation) : _root_.SheafOfModules.IsFiniteType.{u, u, u} F := by
  obtain ⟨σ, hσ⟩ :=
    _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData F
  refine { exists_localGeneratorsData :=
    ⟨σ.localGeneratorsData, { isFiniteType := fun i ↦ ?_ }⟩ }
  exact (hσ.isFinite_presentation i).isFiniteType_generators

/-- A module that is semilinearly isomorphic to a finite free module is free of finite rank. -/
private theorem exists_nonempty_linearEquiv_finsupp_of_semilinearEquiv {A B M N : Type*} [Ring A]
    [Ring B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] {σ : A →+* B}
    {σ' : B →+* A} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (e : M ≃ₛₗ[σ] N)
    [Module.Free A M] [Module.Finite A M] :
    ∃ r : ℕ, Nonempty (N ≃ₗ[B] (ULift.{u} (Fin r) →₀ B)) := by
  have : Module.Free B N := Module.Free.of_equiv e
  have : Module.Finite B N :=
    Module.Finite.of_surjective (e : M →ₛₗ[σ] N) e.surjective
  let b := Module.Free.chooseBasis B N
  let : Fintype (Module.Free.ChooseBasisIndex B N) := Fintype.ofFinite _
  exact ⟨_, ⟨(b.reindex ((Fintype.equivFin _).trans Equiv.ulift.symm)).repr⟩⟩

/-- A free stalk of a module of finite type is free of finite rank over the stalk of
`X.ringCatSheaf`. -/
private theorem exists_nonempty_stalk_linearEquiv_finsupp {X : Scheme.{u}} (F : X.Modules)
    [F.IsFiniteType] (x : X)
    (hstalk :
      letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) :
    letI B := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (X.sheaf.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)
    letI : Module B (ToType (F.presheaf.stalk x)) :=
      PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier F.val x
    ∃ r : ℕ, Nonempty (ToType (F.presheaf.stalk x) ≃ₗ[B] (ULift.{u} (Fin r) →₀ B)) := by
  let A := ToType (X.presheaf.stalk x)
  let B := ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
    (X.sheaf.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)
  let M := ToType (F.presheaf.stalk x)
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  let : Module B M :=
    PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier F.val x
  have : Module.Finite A M := _root_.SheafOfModules.finite_stalk X.sheaf F x
  let e : A ≃+* B := (SemilinearStalk.commStalkRingEquiv X.sheaf.obj x).symm
  let : RingHomInvPair (↑e : A →+* B) (↑e.symm : B →+* A) := RingHomInvPair.of_ringEquiv e
  let : RingHomInvPair (↑e.symm : B →+* A) (↑e : A →+* B) := RingHomInvPair.of_ringEquiv e.symm
  let eM : M ≃ₛₗ[(↑e : A →+* B)] M :=
    { AddEquiv.refl M with
      map_smul' a m := by
        have h := SemilinearStalk.comm_smul_eq X.sheaf.obj x F.val (e a) m
        exact (congrArg (· • m) (e.symm_apply_apply a).symm).trans h }
  have : Module.Free A M := hstalk
  exact exists_nonempty_linearEquiv_finsupp_of_semilinearEquiv eM

/-- A module of finite presentation with free stalks is locally free. -/
theorem pointwise_isLocallyFree_of_free_stalks {X : Scheme.{u}} (F : X.Modules)
    (hfp : F.IsFinitePresentation)
    (hstalk : ∀ x : X,
      letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := X.presheaf) F.val x
      Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) :
    Scheme.Modules.IsLocallyFree F := by
  intro x
  have : F.IsFinitePresentation := hfp
  have := isFiniteType_of_isFinitePresentation F hfp
  obtain ⟨r, hr⟩ := exists_nonempty_stalk_linearEquiv_finsupp F x (hstalk x)
  obtain ⟨U, hxU, ⟨e⟩⟩ := DCAG.SheafOfModules.exists_iso_free_over_of_stalk_iso_free F hfp x r hr
  exact ⟨U, hxU, ULift.{u} (Fin r), ⟨((Scheme.Modules.overFunctorEquiv U).app F).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso e ≪≫ (freeOverEquivIso U _).symm⟩⟩

/-- The fibre rank of a finite locally free module is locally constant. -/
theorem isLocallyConstant_fiberRank {X : Scheme.{u}} (F : X.Modules)
    [h : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F] :
    IsLocallyConstant (fiberRank F) := by
  obtain ⟨q : F.LocalGeneratorsData.{u}, hfree, hfinite⟩ := h.exists_isFiniteLocallyFreeData
  have hcov : TopologicalSpace.IsOpenCover q.X :=
    (Opens.coversTop_iff X q.X).mp q.coversTop
  refine (IsLocallyConstant.iff_exists_open _).2 fun x ↦ ?_
  obtain ⟨i, hxi⟩ := hcov.exists_mem x
  let : Finite (q.generators i).I := (hfinite.isFiniteType i).finite
  refine ⟨q.X i, (q.X i).isOpen, hxi, fun y hy ↦ ?_⟩
  exact (DCAG.FiniteLocallyFree.ModuleTFAE.fiberRank_eq_card_of_trivialization
      F q hfree i y hy).trans
    (DCAG.FiniteLocallyFree.ModuleTFAE.fiberRank_eq_card_of_trivialization
      F q hfree i x hxi).symm

/-- A finite locally free module is of finite type, has free stalks, and its fibre rank is locally
constant. -/
theorem isFiniteType_and_free_stalks_and_isLocallyConstant_fiberRank
    {X : Scheme.{u}} (F : X.Modules)
    [h : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F] :
    _root_.SheafOfModules.IsFiniteType.{u, u, u} F ∧
      (∀ x : X,
        letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := X.presheaf) F.val x
        Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) ∧
      IsLocallyConstant (fiberRank F) := by
  obtain ⟨q : F.LocalGeneratorsData.{u}, hfree, hfinite⟩ := h.exists_isFiniteLocallyFreeData
  refine ⟨DCAG.FiniteLocallyFree.isFiniteType F, fun x ↦ ?_, isLocallyConstant_fiberRank F⟩
  exact DCAG.FiniteLocallyFree.ModuleTFAE.finiteLocallyFreeData_stalkFree F q hfree x

end AlgebraicGeometry.Scheme.Modules
