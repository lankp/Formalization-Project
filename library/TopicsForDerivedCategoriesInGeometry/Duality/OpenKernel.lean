/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonCanonical
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.LocallySmall
public import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated
public import TopicsForDerivedCategoriesInGeometry.Duality.Kill
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Basic
import TopicsForDerivedCategoriesInGeometry.Duality.ProperShriek

/-!
# Restriction to an open subspace on `D_qc`: the kernel is detected by a compact object

Let `v : V ⟶ X` be a quasi-compact open immersion of algebraic spaces, `X` quasi-compact and
quasi-separated, and `T = |X| ∖ |V|`. The results are used for the compatibility of `p^×` with the
restriction to open subspaces ([GL26, §2.4]; [Nee23, Lemma 5.20]).

The proofs use AxiomMath's `isIso_etaleDerivedModuleAdjunction_counit_of_mono`,
`exists_isPerfect_generator_of_supported` (Stacks 0AEC), `isCompactObject_iff_isPerfect`
(Stacks 09M8) and `exists_kill_of_locallySmall`.

## Main definitions

* `offOpen`: `T = |X| ∖ |V|`, the closed complement of an open subspace.
* `openAdj`: `Lv^* ⊣ Rv_*` on `D_qc` (AxiomMath's `quasicoherentDerivedModuleAdjunction`).

## Main results

* `isZero_iff_isZero_obj`: An object of a full subcategory of a preadditive category is zero iff its
  underlying object is.
* `isIso_openAdj_counit`: the counit of `Lv^* ⊣ Rv_*` on `D_qc` is invertible: `Rv_*` is fully
  faithful (Stacks 08GE).
* `isCompact_compl_offOpen`: `|X| ∖ T = |V|` is quasi-compact (`V` is quasi-compact, `v` being
  quasi-compact).
* `hom_shift_eq_zero_of_distTriang_unit`: if `Lv^*P = 0` and every `P[n] ⟶ E` is zero, so is every
  morphism from `P[n]` to the cone of `E ⟶ Rv_*Lv^*E`.
* `exists_isCompactObject_isZero_pull_forall_isIso_unit`: the kernel of `Lv^* : D_qc(X) ⥤ D_qc(V)`
  is detected by a compact object `K` killed by `Lv^*`: if every map `K⟦n⟧ ⟶ E` vanishes, the unit
  `E ⟶ Rv_*Lv^*E` is invertible.
* `exists_kill_open`: a map `α : c ⟶ E` in `D_qc(X)` from a compact `c` to an `E` vanishing on `V`
  is killed by some `s : c' ⟶ c` with `c'` compact and `Lv^*s` invertible.
* `exists_isCompactObject_hom_biprod_shift`: if `P` has compact restriction to `V`, there is
  a compact object with a map to `P ⊕ P[1]` that is an isomorphism on `V`.

## References

* [Nee23] Lemma 5.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08EK, 08GE, 08GF, 09M8, 0A9C, 0A9N,
  0A9P, 0AEC.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

open DCAG.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An object of a full subcategory of a preadditive category is zero iff its underlying object
is. -/
theorem isZero_iff_isZero_obj {C : Type*} [Category* C] [Preadditive C] {P : ObjectProperty C}
    (E : P.FullSubcategory) : IsZero E ↔ IsZero E.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  constructor
  · intro h
    exact congrArg (fun f ↦ f.hom) h
  · intro h
    exact ObjectProperty.hom_ext _ h

section Open

variable {V X : AlgebraicSpaces B S hS} (v : V ⟶ X)

/-- `T = |X| ∖ |V|`, the closed complement of an open subspace. -/
def offOpen : Set (points B S hS X.1) := (Set.range (pointsMap B S hS V.1 v.hom))ᶜ

/-- For a morphism `v : V ⟶ X`, the complement of `offOpen v` in `|X|` is the image of `|V|`. -/
theorem compl_offOpen : (offOpen v)ᶜ = Set.range (pointsMap B S hS V.1 v.hom) :=
  compl_compl _

variable (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)

include hv in
/-- For an open immersion `v : V ⟶ X`, the subset `T = |X| ∖ |V|` of `|X|` is closed. -/
theorem isClosed_offOpen : IsClosed (offOpen v) :=
  (isOpenMap_pointsMap_of_isOpenImmersion B S hS v.hom hv).isOpen_range.isClosed_compl

/-- `Lv^* ⊣ Rv_*` on `D_qc` (AxiomMath's `quasicoherentDerivedModuleAdjunction`).  An abbreviation,
so that the compatibility of AxiomMath's adjunction with the shifts applies. -/
abbrev openAdj :=
  quasicoherentDerivedModuleAdjunction B S hS v hvqc (isQuasiSeparated_of_isOpenImmersion v hv)

/-- **The counit of `Lv^* ⊣ Rv_*` on `D_qc` is invertible** for an open immersion `v`
(Stacks 08GE). -/
theorem isIso_openAdj_counit : IsIso (openAdj v hv hvqc).counit := by
  have : Mono v := WeakApproximability.mono_of_isOpenImmersion v hv
  have hét := isEtale_of_isOpenImmersion B S hS hv
  have hc := AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono B S hS v hét
  have : ∀ F, IsIso ((openAdj v hv hvqc).counit.app F) := fun F ↦ by
    have h := isIso_pullPushAdj_counit_app v hét F.obj inferInstance
    refine (ObjectProperty.isIso_hom_iff _).1 ?_
    rw [ι_map_quasicoherentDerivedModuleAdjunction_counit_app]
    rwa [pullPushAdj_eq] at h
  exact NatIso.isIso_of_isIso_app _

end Open

section Kernel

variable {V X : AlgebraicSpaces B S hS} (v : V ⟶ X)
  (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)

include hvqc hXqc in
/-- `|X| ∖ T = |V|` is quasi-compact (`V` is quasi-compact, `v` being quasi-compact). -/
theorem isCompact_compl_offOpen : _root_.IsCompact (offOpen v)ᶜ := by
  rw [compl_offOpen]
  have hVqc : IsQuasiCompactSpace B S hS V.1 :=
    AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS X.2 hXqc v.hom hvqc
  have : CompactSpace (points B S hS V.1) :=
    compactSpace_points_of_isQuasiCompactSpace B S hS V.2 hVqc
  exact isCompact_range (continuous_pointsMap B S hS v.hom)

/-- If `Lv^*P = 0` and every morphism `P⟦n⟧ ⟶ E` is zero, then every morphism from `P⟦n⟧` to the
cone of the unit `E ⟶ Rv_*Lv^*E` is zero. -/
theorem hom_shift_eq_zero_of_distTriang_unit {P E C : D B S hS X} (hP : IsZero ((pull v).obj P))
    {a : (push v).obj ((pull v).obj E) ⟶ C} {b : C ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((pullPushAdj v).unit.app E) a b ∈ distTriang _)
    (hE : ∀ (n : ℤ) (g : P⟦n⟧ ⟶ E), g = 0) (n : ℤ) (g : P⟦n⟧ ⟶ C) : g = 0 := by
  have hδ : g ≫ b = 0 := by
    let e := (shiftFunctorAdd' (D B S hS X) (n - 1) 1 n (by lia)).app P
    obtain ⟨h', hh'⟩ := (shiftFunctor (D B S hS X) (1 : ℤ)).map_surjective (e.inv ≫ g ≫ b)
    rw [hE (n - 1) h', Functor.map_zero] at hh'
    rw [← cancel_epi e.inv, ← hh', comp_zero]
  obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₃ _ hT g hδ
  have hz : IsZero ((pull v).obj (P⟦n⟧)) :=
    ((shiftFunctor _ n).map_isZero hP).of_iso (((pull v).commShiftIso n).app P)
  have h0 : h = 0 := ((pullPushAdj v).homEquiv _ _).symm.injective (hz.eq_of_src _ _)
  rw [hh, h0, zero_comp]

/-- If all morphisms from the shifts of `K` to `E` in `D_qc(X)` are zero, so are those in `D(X)`. -/
private lemma eq_zero_of_forall_shift_hom_eq_zero {X : AlgebraicSpaces B S hS}
    {K E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
    (hE : ∀ (n : ℤ) (g : K⟦n⟧ ⟶ E), g = 0) (n : ℤ)
    (g : (K.obj : D B S hS X)⟦n⟧ ⟶ (E.obj : D B S hS X)) : g = 0 := by
  let e : ((K⟦n⟧).obj : D B S hS X) ≅ (K.obj : D B S hS X)⟦n⟧ :=
    ((ObjectProperty.ι _).commShiftIso n).app K
  have h : e.hom ≫ g = 0 := congrArg (fun f ↦ f.hom) (hE n (ObjectProperty.homMk (e.hom ≫ g)))
  exact (cancel_epi e.hom).1 (h.trans comp_zero.symm)

include hXqc hXqs in
/-- **The kernel of `Lv^* : D_qc(X) ⥤ D_qc(V)` is detected by one compact object killed by
`Lv^*`**: the perfect generator `K` of `D_{qc,T}(X)`, `T = |X| ∖ |V|` (Stacks 0AEC, 09M8); an
object `E` with `Hom(K⟦n⟧, E) = 0` for all `n` has invertible unit `E ⟶ Rv_*Lv^*E`. -/
theorem exists_isCompactObject_isZero_pull_forall_isIso_unit :
    ∃ K : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactObject.{u} K ∧
      IsZero ((quasicoherentDerivedModulePullback v).obj K) ∧
      ∀ E, (∀ (n : ℤ) (g : K⟦n⟧ ⟶ E), g = 0) → IsIso ((openAdj v hv hvqc).unit.app E) := by
  obtain ⟨P, hPperf, hPqc, hPT, hPgen⟩ :=
    AlgebraicGeometry.Space.exists_isPerfect_generator_of_supported B S hS X hXqc hXqs (offOpen v)
    (isClosed_offOpen v hv) (isCompact_compl_offOpen v hvqc hXqc)
  let K : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 := ⟨P, hPqc⟩
  have hLP : IsZero ((pull v).obj P) :=
    AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint v (offOpen v) P hPT
      disjoint_compl_right
  refine ⟨K, (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hXqc hXqs K).2 hPperf,
    (isZero_iff_isZero_obj _).2 hLP, ?_⟩
  intro E hE
  let P' : D B S hS X := P
  let Eo : D B S hS X := E.obj
  have hE' : ∀ (n : ℤ) (g : P'⟦n⟧ ⟶ Eo), g = 0 := eq_zero_of_forall_shift_hom_eq_zero hE
  obtain ⟨C, a, b, hT, hCT⟩ := exists_triangle_unit v hv Eo
  have hEqc : AlgebraicSpace.Dqc X ((push v).obj ((pull v).obj E.obj)) :=
    AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj B S hS v hvqc
      (isQuasiSeparated_of_isOpenImmersion v hv) _
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS v E.obj
        E.property)
  obtain ⟨Z', hZ', ⟨eZ⟩⟩ := (AlgebraicSpace.Dqc X).ext_of_isTriangulatedClosed₃' _ hT E.property
    hEqc
  have hCqc : AlgebraicSpace.Dqc X C := DCAG.IntegralTransform.dqc_of_iso eZ.symm hZ'
  have hz : IsZero C := (hPgen ⟨C, hCqc⟩ hCT).2 fun n g ↦
    hom_shift_eq_zero_of_distTriang_unit v hLP hT hE' n g
  have hη : IsIso ((pullPushAdj v).unit.app E.obj) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hz
  refine (ObjectProperty.isIso_hom_iff _).1 ?_
  rw [ι_map_quasicoherentDerivedModuleAdjunction_unit_app]
  rwa [pullPushAdj_eq] at hη

include hv hvqc hXqc hXqs in
/-- **Killing a map into an object that vanishes on an open subspace** ([Stacks, Tag 0A9C], for
algebraic spaces): for an open immersion `v : V ⟶ X`, `X`
quasi-compact and quasi-separated, `v` quasi-compact, every morphism `α : c ⟶ E` of `D_qc(X)` from
a compact (equivalently perfect) object to an object vanishing on `V` is killed by a compact
`s : c' ⟶ c` invertible on `V`. -/
theorem exists_kill_open {c E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
    (hc : IsCompactObject.{u} c) (α : c ⟶ E)
    (hE : IsZero ((quasicoherentDerivedModulePullback v).obj E)) :
    ∃ (c' : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (s : c' ⟶ c),
      IsCompactObject.{u} c' ∧ IsIso ((quasicoherentDerivedModulePullback v).map s) ∧
        s ≫ α = 0 := by
  obtain ⟨K, hKc, hLK, hloc⟩ := exists_isCompactObject_isZero_pull_forall_isIso_unit v hv hvqc hXqc
    hXqs
  have := isIso_openAdj_counit v hv hvqc
  have : (quasicoherentDerivedModulePullback v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2
  exact exists_kill_of_locallySmall (openAdj v hv hvqc) (fun _ : PUnit.{u + 1} ↦ K)
    (fun _ ↦ hKc) (fun _ ↦ hLK) (fun E hE ↦ hloc E fun n g ↦ hE PUnit.unit n g) hc α hE

/-- The property of being an object of a family with one member `M` is that of being `M`. -/
private lemma ofObj_punit_eq_singleton {C : Type*} [Category* C] (M : C) :
    ObjectProperty.ofObj (fun _ : PUnit.{u + 1} ↦ M) = ObjectProperty.singleton M := by
  ext E
  rw [ObjectProperty.ofObj_iff, ObjectProperty.singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h⟩⟩

include hv hvqc hXqc hXqs in
/-- **Thomason's lift** ([Stacks, Tag 08EK]): if `v : V ⟶ X` is a quasi-compact open immersion and
`P ∈ D_qc(X)` has compact restriction to `V`, there are a compact `G ∈ D_qc(X)` and a map
`G ⟶ P ⊕ P[1]` whose restriction to `V` is an isomorphism. -/
theorem exists_isCompactObject_hom_biprod_shift
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hP : IsCompactObject.{u} ((quasicoherentDerivedModulePullback v).obj P)) :
    ∃ (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (α : G ⟶ P ⊞ P⟦(1 : ℤ)⟧),
      IsCompactObject.{u} G ∧ IsIso ((quasicoherentDerivedModulePullback v).map α) := by
  obtain ⟨K, hKc, hLK, hloc⟩ := exists_isCompactObject_isZero_pull_forall_isIso_unit v hv hvqc hXqc
    hXqs
  have := isIso_openAdj_counit v hv hvqc
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2
  have := fun J : Type u ↦ preservesCoproducts_quasicoherentDerivedPushforward B S hS v hvqc
    (isQuasiSeparated_of_isOpenImmersion v hv) J
  let adj := openAdj v hv hvqc
  let L := quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v
  have : L.Additive := adj.left_adjoint_additive
  have : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBiproducts L
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS X hXqc hXqs
  have hM : (ObjectProperty.ofObj (fun _ : PUnit.{u + 1} ↦ M)).IsWeakTriangulatedGenerator := by
    rwa [ofObj_punit_eq_singleton]
  obtain ⟨c, hc, ⟨ec⟩⟩ := exists_isCompactObject_iso_biprod_shift_of_locallySmall adj
    (fun _ : PUnit.{u + 1} ↦ K) (fun _ ↦ hKc) (fun _ ↦ hLK)
    (fun E hE ↦ hloc E fun n g ↦ hE PUnit.unit n g) (fun _ : PUnit.{u + 1} ↦ M) (fun _ ↦ hMc)
    hM (L.obj P) hP
  let e : L.obj P ⊞ (L.obj P)⟦(1 : ℤ)⟧ ≅ L.obj (P ⊞ P⟦(1 : ℤ)⟧) :=
    biprod.mapIso (Iso.refl _) ((L.commShiftIso (1 : ℤ)).app P).symm ≪≫
      (L.mapBiprod P (P⟦(1 : ℤ)⟧)).symm
  obtain ⟨G, s, α, hG, hs, hα⟩ := exists_roof_of_locallySmall adj
    (fun _ : PUnit.{u + 1} ↦ K) (fun _ ↦ hKc) (fun _ ↦ hLK)
    (fun E hE ↦ hloc E fun n g ↦ hE PUnit.unit n g) hc (ec.hom ≫ e.hom)
  exact ⟨G, α, hG, by rw [hα]; infer_instance⟩

end Kernel

end DCAG.Duality

#print axioms DCAG.Duality.isIso_openAdj_counit
#print axioms DCAG.Duality.exists_isCompactObject_isZero_pull_forall_isIso_unit
#print axioms DCAG.Duality.exists_kill_open
